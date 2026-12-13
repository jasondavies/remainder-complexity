module

public import ShortGCD.Deterministic.Race

@[expose] public section

/-! # One finite register program at all rates

The time bound includes all instructions, even the terminating
instruction. It is uniform in the initial contents of every register
after the first two. An initial division removes any dependence on
the first partial quotient in the bound.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Register GreedyProbe
open TotalGuess (divisions divisions_step)
open FixedRegister (reduced)

variable {a b k n c p q M H : ℕ}

/-- Every instruction is defined and termination is forced within
`n` instructions. Only the first two register contents are prescribed. -/
def Computes (P : Program k) (a b n : ℕ) :=
  ∀ v : ℕ → ℕ, v 0 = a → v 1 = b →
    All P.line (Nat.gcd a b) n (0,fun i => v i.val)

/-- The least uniform time bound. It will be used only for total
programs, for which the set is nonempty. -/
def time (P : Program k) (a b : ℕ) := sInf {n | Computes P a b n}

variable {P : Program k}

theorem Computes.bound (h : Computes P a b n) : time P a b ≤ n :=
  Nat.sInf_le h

theorem Computes.least (h : Computes P a b n) : Computes P a b (time P a b) :=
  Nat.sInf_mem (show {n | Computes P a b n}.Nonempty from ⟨n,h⟩)

theorem Computes.standard (h : Computes P a b n) :
    All P.line (Nat.gcd a b) n (0,TailProgram.inputs k a b) :=
  h (fun i => if i = 1 then b else a) rfl rfl

/-- Number of ordinary divisions when the larger argument goes first. -/
def length (a b : ℕ) := divisions (max a b) (min a b)

theorem sorted_gcd (a b : ℕ) : Nat.gcd (max a b) (min a b) = Nat.gcd a b := by
  rcases le_total a b with he|he
  · rw [max_eq_right he,min_eq_left he,Nat.gcd_comm]
  · rw [max_eq_left he,min_eq_right he]

theorem start_gcd (a b : ℕ) :
    Nat.gcd (min a b) (max a b%min a b) = Nat.gcd a b := by
  rw [Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm,sorted_gcd]

theorem common_dvd_min (a b : ℕ) : Nat.gcd a b ∣ min a b := by
  rw [← sorted_gcd a b]
  exact Nat.gcd_dvd_right _ _

theorem reduced_eq (a b : ℕ) : reduced a b * Nat.gcd a b = min a b :=
  Nat.div_mul_cancel (common_dvd_min a b)

theorem reduced_pos (ha : 0 < a) (hb : 0 < b) : 0 < reduced a b :=
  Nat.div_pos (Nat.le_of_dvd (lt_min ha hb) (common_dvd_min a b))
    (Nat.gcd_pos_of_pos_left _ ha)

theorem firstIndex (Q : ℕ → Prop) (M : ℕ) (h : ∃ i, M ≤ i ∧ Q i) :
    ∃ i, M ≤ i ∧ Q i ∧ (i = M ∨ ∃ j, i = j+1 ∧ ¬Q j) := by
  classical
  let i := Nat.find h
  have h₀ : M ≤ i ∧ Q i := Nat.find_spec h
  refine ⟨i,h₀.1,h₀.2,?_⟩
  rcases h₀.1.eq_or_lt with he|hl
  · exact Or.inl he.symm
  · exact Or.inr ⟨i-1,by omega,fun hq =>
      Nat.find_min h (show i-1 < i by omega) ⟨by omega,hq⟩⟩

variable (s : Stages)

def Fits (a b n : ℕ) :=
  0 < min a b → min a b < max a b →
    Race.solves s (max a b,min a b) n (Nat.gcd a b)

theorem early (a b : ℕ) :
    ∃ n, Fits s a b n ∧ n+1 ≤ 2*(length a b+1) := by
  have h : ∃ j : ℕ, 0 ≤ j ∧ length a b ≤ 2^j :=
    ⟨_,Nat.zero_le _,Nat.lt_two_pow_self.le⟩
  obtain ⟨H,_,hl,hm⟩ := firstIndex (fun i => length a b ≤ 2^i) 0 h
  refine ⟨2^H,?_,?_⟩
  · intro hb _
    refine ⟨hb,sorted_gcd a b,H,le_rfl,?_⟩
    let w : Job := ⟨min a b,max a b%min a b,H⟩
    have ht : divisions w.a w.b ≤ 4*w.size := by
      unfold length at hl
      rw [divisions_step _ hb.ne'] at hl
      change divisions (min a b) (max a b%min a b) ≤ 4*2^H
      omega
    exact (s.short w ht).trans (start_gcd ..)
  · rcases hm with h₀ | ⟨j,hj,he⟩
    · rw [h₀,pow_zero]
      omega
    · rw [hj,pow_succ]
      omega

theorem late_at (hM : AtSpeed s.result p M) :
    ∀ a b H, M ≤ H → reduced a b ≤ factor p H → Fits s a b (2^H) := by
  intro a b H hm h hb _
  refine ⟨hb,sorted_gcd a b,H,le_rfl,?_⟩
  let w : Job := ⟨min a b,max a b%min a b,H⟩
  have hv : w.value = Nat.gcd a b := start_gcd a b
  have hw : w.a ≤ factor p H*w.value := by
    rw [hv]
    exact (reduced_eq a b).symm.le.trans (Nat.mul_le_mul_right _ h)
  exact (hM w hm (Nat.mod_lt _ hb) hw).trans hv

theorem late (hp : 0 < p) :
    ∃ M, ∀ a b H, M ≤ H → reduced a b ≤ factor p H → Fits s a b (2^H) := by
  obtain ⟨M,hM⟩ := s.rates p hp
  exact ⟨M,late_at s hM⟩

theorem cross (hq : 0 < q) (M u : ℕ) :
    ∃ H, M ≤ H ∧ u ≤ factor q H ∧
      (H = M ∨ ∃ j, H = j+1 ∧ factor q j < u) := by
  have hn : u ≤ q*2^(M+u) :=
    le_trans (Nat.le_add_left _ M)
      (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hq))
  have hex : ∃ j, M ≤ j ∧ u ≤ factor q j :=
    ⟨M+u,Nat.le_add_right _ _,hn.trans Nat.lt_two_pow_self.le⟩
  simpa only [not_le] using firstIndex (fun j => u ≤ factor q j) M hex

/-- The estimate at speed `q` compensates for the fixed overhead `D`
and the final doubling. Nothing from this choice enters the program. -/
theorem convert_bound {D u : ℕ} (hu : 0 < u)
    (h : H = M ∨ ∃ j, H = j+1 ∧ factor (2*D*p+1) j < u)
    (ht : n ≤ D*(2^H+1)) : 2^(p*(n-D*(2^M+1))) ≤ u := by
  rcases h with rfl|⟨j,rfl,hj⟩
  · rw [Nat.sub_eq_zero_of_le ht,Nat.mul_zero,pow_zero]
    exact hu
  · refine le_trans (b:=factor (2*D*p+1) j) ?_ hj.le
    apply Nat.pow_le_pow_right (by decide)
    have hk : n-D*(2^M+1) ≤ D*(2^j*2) := by
      rw [pow_succ,Nat.mul_add,Nat.mul_one] at ht
      rw [Nat.mul_add D (2^M),Nat.mul_one]
      omega
    apply le_trans (Nat.mul_le_mul_left p hk)
    nlinarith only [Nat.zero_le (2^j)]

structure Efficient (P : Program k) : Prop where
  total : ∀ a b, Computes P a b (time P a b)
  linear : ∃ L : ℕ, ∀ a b, time P a b ≤ L*(length a b+1)
  bound : ∀ p : ℕ, ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
    2^(p*(time P a b-C)) ≤ reduced a b

theorem program_exists :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧ Efficient P := by
  obtain ⟨s⟩ := exists_stages
  obtain ⟨k,hk,P,hP,D,hD⟩ := (Race.algorithm s).compile_from
  have compiled (a b n : ℕ) (h : Fits s a b n) : Computes P a b (D*(n+1)) :=
    hD a b n h
  refine ⟨k,hk,P,hP,?_,⟨D*2,?_⟩,?_⟩
  · intro a b
    obtain ⟨n,hn,_⟩ := early s a b
    exact (compiled a b n hn).least
  · intro a b
    obtain ⟨n,hn,hl⟩ := early s a b
    rw [Nat.mul_assoc]
    exact (compiled a b n hn).bound.trans (Nat.mul_le_mul_left _ hl)
  · intro p
    have hq : 0 < 2*D*p+1 := Nat.succ_pos _
    obtain ⟨M,hM⟩ := late s hq
    refine ⟨D*(2^M+1),?_⟩
    intro a b ha hb
    obtain ⟨H,hh,hg,hb'⟩ := cross hq M (reduced a b)
    exact convert_bound (reduced_pos ha hb) hb' (compiled a b _ (hM a b H hh hg)).bound

end ShortGCD.Deterministic
