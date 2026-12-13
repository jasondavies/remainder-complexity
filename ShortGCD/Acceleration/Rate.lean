module

public import ShortGCD.Acceleration.Local.Search
public import ShortGCD.Deterministic.Rate
public import ShortGCD.Deterministic.IteratedLog

@[expose] public section

/-! # One program with a single exponential additive cost

For each p the proof looks at a single level O(p+1) on the greedy
path. The level need not be supplied to the program. The scheduler
and all rejected computations are included in the bound.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Register GreedyProbe Deterministic
open FixedRegister (reduced)
open scoped Classical

variable {k : ℕ} {P : Program k}

theorem stages :
    ∃ (s : Stages) (A : ℕ), ∀ p, 0 < p → AtSpeed s.result p (A*(p+1)) := by
  obtain ⟨q⟩ := Local.schedule_exists
  obtain ⟨a,C,ht,hd⟩ := q.search
  obtain ⟨s,hs⟩ := stages_for a
  let R := q.divisor+6
  refine ⟨s,1+2*R+C*R,?_⟩
  intro p hp
  let k := q.divisor*p+5
  let b := 2*k+C*(k+1)
  have hk : 5 ≤ k := Nat.le_add_left ..
  have h (n : ℕ) (hn : b ≤ n) : ∃ r, Enough a p n r := by
    unfold b at hn
    refine ⟨k,hk,by omega,?_,?_⟩
    · rw [ht]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro e N i _ _ _
      rw [hd]
      exact q.score_ge (Nat.le_add_right ..)
  have h₁ : k+1 ≤ R*(p+1) := by
    unfold R k
    rw [add_mul,mul_add,mul_one, Nat.mul_succ 6]
    omega
  have h₂ : p+b ≤ (1+2*R+C*R)*(p+1) := by
    rw [add_mul,add_mul,one_mul,mul_assoc,mul_assoc,add_assoc (p+1)]
    unfold b
    exact Nat.add_le_add (Nat.le_succ p) (Nat.add_le_add
      (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans h₁)) (Nat.mul_le_mul_left _ h₁))
  exact fun w hw => hs p b hp (by unfold b; omega) h w (h₂.trans hw)

/-- The speed parameter quantifies over estimates for one fixed program. -/
def Rate (P : Program k) :=
  ∃ C : ℕ, ∀ p a b : ℕ, 0 < a → 0 < b →
    2^(p*(time P a b - 2^(C*(p+1)))) ≤ reduced a b

/-- The rate estimate is stable under any compilation that gives
a constant overhead per pass. -/
theorem certify {s : Stages} {A D : ℕ}
    (hs : ∀ p, 0 < p → AtSpeed s.result p (A*(p+1)))
    (compiled : ∀ a b n, Fits s a b n → Computes P a b (D*(n+1))) :
    Efficient P ∧ Rate P := by
  let M := fun p => A*(2*D*p+1+1)
  let F := fun p => D*(2^(M p)+1)
  have hm : Bound id (fun p => 2^(M p)) := by
    refine ⟨A*(2*D+2),fun p => Nat.pow_le_pow_right (by decide) ?_⟩
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [id_eq,add_mul,mul_add,mul_one]
    omega
  have hf : Bound id F := (Bound.const _ D).mul (hm.add (.const _ 1))
  have h₀ (p a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      2^(p*(time P a b-F p)) ≤ reduced a b := by
    obtain ⟨H,hh,hg,hb'⟩ := cross (q:=2*D*p+1) (Nat.succ_pos _) (M p) (reduced a b)
    exact convert_bound (reduced_pos ha hb) hb'
      (compiled a b _ (late_at s (hs _ (Nat.succ_pos _)) a b H hh hg)).bound
  refine ⟨⟨?_,⟨D*2,?_⟩,fun p => ⟨F p,h₀ p⟩⟩,?_⟩
  · intro a b
    obtain ⟨n,hn,_⟩ := early s a b
    exact (compiled a b n hn).least
  · intro a b
    obtain ⟨n,hn,hl⟩ := early s a b
    rw [Nat.mul_assoc]
    exact (compiled a b n hn).bound.trans (Nat.mul_le_mul_left _ hl)
  · obtain ⟨C,hC⟩ := hf
    refine ⟨C,fun p a b ha hb => le_trans ?_ (h₀ p a b ha hb)⟩
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hC p) _))

theorem program :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧ Efficient P ∧ Rate P := by
  obtain ⟨s,A,hs⟩ := stages
  obtain ⟨k,hk,P,hP,D,hD⟩ := (Race.algorithm s).compile_from
  have compiled (a b n : ℕ) (h : Fits s a b n) : Computes P a b (D*(n+1)) :=
    hD a b n h
  exact ⟨k,hk,P,hP,certify hs compiled⟩

/-- Choose p from the length of L only in the estimate. The factor on
the left is positive even for a one-bit input, with no exceptional
finite range. -/
theorem logarithmic {C t d u : ℕ}
    (h : ∀ p : ℕ, 2^(p*(t-2^(C*(p+1)))) ≤ d) (hd : d ≤ u) :
    bitLength (bitLength u)*t ≤ (C+1)*(2^(2*C)+1)*bitLength u := by
  let L := bitLength u
  let j := Nat.log 2 L / (C+1)
  have hq : (C+1)*j ≤ Nat.log 2 L := Nat.mul_div_le ..
  have hr : bitLength L ≤ (C+1)*(j+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos C)).mp (Nat.lt_succ_self _)
  have he : (j+1)*2^(C*(j+1+1)) ≤ 2^(2*C)*L := by
    have hf : j+1 ≤ 2^j := Nat.lt_two_pow_self
    apply (Nat.mul_le_mul_right _ hf).trans
    rw [← pow_add,show j+C*(j+1+1) = 2*C+(C+1)*j by ring,pow_add]
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (by decide) hq).trans (Nat.pow_log_le_self _ (bitLength_pos _).ne'))
  have ht : (j+1)*(t-2^(C*(j+1+1))) ≤ L := bitLength_bound (h (j+1)) hd
  rw [Nat.mul_sub] at ht
  apply (Nat.mul_le_mul_right t hr).trans
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  change (j+1)*t ≤ (2^(2*C)+1)*L
  rw [Nat.add_mul (2^(2*C)),one_mul]
  omega

theorem Rate.integer (h : Rate P) :
    ∃ B : ℕ, 0 < B ∧ ∀ a b u : ℕ, 0 < a → 0 < b → reduced a b ≤ u →
      bitLength (bitLength u) * time P a b ≤ B * bitLength u := by
  obtain ⟨C,h⟩ := h
  exact ⟨(C+1)*(2^(2*C)+1),by positivity,fun a b _ ha hb hu =>
    logarithmic (fun p => h p a b ha hb) hu⟩

end ShortGCD.Acceleration
