module

public import ShortGCD.Lucas.Band
public import ShortGCD.OptimalPaths

@[expose] public section

/-! # The minimum in each parallel round

The furthest index advances are 1, 2, 3, 6, 11, 22, 43, ...
The formula is sharp while at least one positive index remains.
-/

namespace ShortGCD.Lucas

open OptimalPaths (rounds rounds_succ)

variable {c g i j k m n r s t x y z : ℕ}

variable {d : ℕ}

def shift : ℕ → ℕ
  | 0 => 1
  | d+1 => farther (shift d)

lemma shift_pos (d : ℕ) : 0 < shift d := by
  induction d with
  | zero => decide
  | succ d ih => exact ih.trans (farther_range ih).1

lemma shift_lt (d : ℕ) : shift d < shift (d+1) := (farther_range (shift_pos d)).1

lemma shift_mono : StrictMono shift := strictMono_nat_of_lt_succ shift_lt

theorem shift_formula (d : ℕ) : shift d = (2^(d+1)+2)/3 := by
  suffices h : 3*shift d = 2^(d+1) + if Even (shift d) then 2 else 1 by
    split at h <;> omega
  induction d with
  | zero => decide
  | succ d ih =>
    have h := shift_pos d
    rw [pow_succ _ (d+1),shift]
    by_cases e : Even (shift d)
    · rw [ite_eq_left e] at ih
      rw [ite_eq_right (fun he => (farther_flip h).mp he e),farther,ite_eq_left e]
      omega
    rw [ite_eq_right e] at ih
    rw [ite_eq_left ((farther_flip h).mpr e),farther,ite_eq_right e]
    omega

lemma first_round (hc : 0 < c) (hn : 4 ≤ n)
    (hx : x ∈ rounds 1 {U c n,U c (n-1)}) : Band c n 2 x := by
  have ht := lt_next hc (show 2 ≤ 2 by decide)
  have ht' := two c
  have hb := strict hc (by omega : 3 ≤ n) (show n-1 < n by omega)
  have h₀ : Band c n 2 0 := by
    refine ⟨Nat.zero_le _,0,⟨0,0,by simp,by simp⟩,?_,?_,?_⟩ <;> omega
  have h₁ : Band c n 2 (U c n) := by
    refine ⟨le_rfl,0,⟨1,0,by simp,by simp⟩,?_,?_,?_⟩ <;> omega
  have h₂ : Band c n 2 (U c (n-1)) := by
    refine ⟨hb.le,-1,⟨0,1,by simp,by norm_num⟩,?_,?_,?_⟩ <;> omega
  have h₃ : Band c n 2 (U c n % U c (n-1)) := by
    have he := mod_step hc (show 2 ≤ n-2 by omega)
    have hh := step c (n-2)
    rw [Nat.sub_add_cancel (by omega),show n-2+1 = n-1 by omega] at he hh
    refine ⟨Nat.mod_le ..,c,⟨1,-c,?_,by norm_num⟩,?_,?_,?_⟩
    · rw [he,hh]
      push_cast
      ring
    all_goals omega
  rw [rounds_succ,rounds] at hx
  simp only [OptimalPaths.expand,Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with (rfl|rfl)|⟨u,hu,v,hv,_,rfl⟩
  · exact h₁
  · exact h₂
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · rwa [Nat.mod_self]
  · exact h₃
  · rwa [Nat.mod_eq_of_lt hb]
  · rwa [Nat.mod_self]

theorem round_band (hc : 0 < c) (hd : 0 < d) (hn : shift d+2 ≤ n)
    (hx : x ∈ rounds d {U c n,U c (n-1)}) : Band c n (shift d) x := by
  induction d,hd using Nat.le_induction generalizing x with
  | base => exact first_round hc hn hx
  | succ d hd ih =>
    have hi : 2 ≤ shift d := shift_mono.monotone hd
    have hm : 2*shift d+1 ≤ n := by
      rw [shift,farther] at hn
      split at hn <;> omega
    have hl : shift d+2 ≤ n := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show shift d ≤ n by omega)
    rw [rounds_succ] at hx
    rcases hx with hx|⟨u,hu,v,hv,_,rfl⟩
    · exact Band.step hc hi (by omega : shift d < m) (ih hl hx) (ih hl hx)
        (q:=0) (by simp)
    · exact Band.step hc hi (by omega : shift d < m) (ih hl hu) (ih hl hv)
        (q:=u/v) (by rw [mul_comm,Nat.mod_add_div])

theorem frontier_lower (hc : 0 < c) (hn : shift d < n)
    (hx : x ∈ rounds d {U c n,U c (n-1)}) (hp : 0 < x) :
    U c (n-shift d) ≤ x := by
  rcases d.eq_zero_or_pos with rfl|hd
  · simp only [rounds,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact mono hc (Nat.sub_le ..)
    · exact le_rfl
  by_cases he : n = shift d+1
  · rw [he,Nat.add_sub_cancel_left,one]
    exact hp
  have hb := round_band hc hd (by omega : shift d+2 ≤ n) hx
  have hu : 2 ≤ shift d := shift_mono.monotone hd
  refine Band.le hc hu (by omega : 0 < n-shift d) ?_ hp
  rw [Nat.add_sub_cancel' hn.le]
  exact hb

end ShortGCD.Lucas
