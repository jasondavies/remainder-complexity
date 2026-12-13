module

public import ShortGCD.Deterministic.Speed
public import ShortGCD.Deterministic.IteratedLog
public import ShortGCD.Deterministic.Tail

@[expose] public section

/-! # A quantitative deterministic counterexample

There is one program, including the initialization and the final
division checks, for all speeds. The additive cost for a speed of
`2^j` is bounded by a tower whose height is linear in `j+1`.
Consequently the speedup at bit length `L` is at least
`2^(logStar L / K)` up to a constant factor.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Register GreedyProbe
open FixedRegister (reduced)

theorem fast_stages :
    ∃ s : Stages, ∀ D, ∃ M, LinearHeight M ∧
      ∀ j, AtSpeed s.result (target D j) (M j) := by
  obtain ⟨m,T,he,hT⟩ := Level.elementary_search
  let s : Search := Search.basic m T hT
  obtain ⟨a,ha⟩ := stages_for s
  refine ⟨a,?_⟩
  intro D
  obtain ⟨R,hR,hr⟩ := speed_supply D
  let k (j : ℕ) := R j + 5
  have hk : LinearHeight k := hR.add (.const 5)
  let b (j : ℕ) := 2*k j + T (k j)
  have hb : LinearHeight b := ((LinearHeight.const 2).mul hk).add (hk.comp he)
  refine ⟨_,(target_height D).add hb,?_⟩
  intro j
  refine ha (target D j) (b j) (Nat.succ_pos _) (by unfold b k; omega) ?_
  intro h hh
  have h₀ : 5 ≤ k j := Nat.le_add_left ..
  unfold b at hh
  refine ⟨k j,h₀,by omega,?_,hr j _ (Nat.le_add_right ..)⟩
  exact (show T (k j) ≤ h-k j by omega).trans Nat.lt_two_pow_self.le

variable {k : ℕ} {P : Program k}

/-- All instructions are counted, with arbitrary initial contents
of the scratch registers, as specified in `Computes` and `time`. -/
def TowerRate (P : Program k) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ j a b : ℕ, 0 < a → 0 < b →
    2^(2^j * (time P a b - tower (C*(j+1)))) ≤ reduced a b

theorem TowerRate.integer (h : TowerRate P) :
    ∃ K B : ℕ, 0 < K ∧ 0 < B ∧ ∀ a b u : ℕ, 0 < a → 0 < b → reduced a b ≤ u →
      2^(logStar (bitLength u)/K) * time P a b ≤ B*bitLength u := by
  obtain ⟨C,hC,ht⟩ := h
  exact ⟨2*C+4,tower C+1,by omega,by omega,fun a b _ ha hb hu =>
    iterated_rate hC (fun j => ht j a b ha hb) hu⟩

theorem quantitative_program :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧ Efficient P ∧ TowerRate P := by
  obtain ⟨s,hs⟩ := fast_stages
  obtain ⟨k,hk,P,hP,D,hD⟩ := (Race.algorithm s).compile_from
  have compiled (a b n : ℕ) (h : Fits s a b n) : Computes P a b (D*(n+1)) :=
    hD a b n h
  obtain ⟨M,hM,hm⟩ := hs D
  let F (j : ℕ) := D*(2^(M j)+1)
  have hf : LinearHeight F :=
    (LinearHeight.const D).mul (((LinearHeight.const 2).pow hM).add (.const 1))
  have h₀ (j a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      2^(2^j * (time P a b - F j)) ≤ reduced a b := by
    obtain ⟨H,hh,hg,hb'⟩ := cross (q:=target D j) (Nat.succ_pos _) (M j) (reduced a b)
    exact convert_bound (reduced_pos ha hb) hb'
      (compiled a b _ (late_at s (hm j) a b H hh hg)).bound
  refine ⟨k,hk,P,hP,⟨?_,⟨D*2,?_⟩,?_⟩,?_⟩
  · intro a b
    obtain ⟨n,hn,_⟩ := early s a b
    exact (compiled a b n hn).least
  · intro a b
    obtain ⟨n,hn,hl⟩ := early s a b
    rw [Nat.mul_assoc]
    exact (compiled a b n hn).bound.trans (Nat.mul_le_mul_left _ hl)
  · intro p
    refine ⟨F p,fun a b ha hb => le_trans ?_ (h₀ p a b ha hb)⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  · obtain ⟨C,hC⟩ := hf
    refine ⟨C+1,by omega,fun j a b ha hb => le_trans ?_ (h₀ j a b ha hb)⟩
    have hl := (hC j).trans (tower.mono (Nat.mul_le_mul_right (j+1) (Nat.le_succ C)))
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hl _))

/-- The explicit rate holds for every positive input, and with the
bit length of any upper bound on `min a b / gcd a b`. -/
theorem quantitative_counterexample :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ a b (v : ℕ → ℕ), v 0 = a → v 1 = b →
        All P.line (Nat.gcd a b) (time P a b) (0,fun i => v i.val)) ∧
      (∀ a b, ∃ c, P.Returns (TailProgram.inputs k a b) c (Nat.gcd a b)) ∧
      (∀ a b c z, P.Returns (TailProgram.inputs k a b) c z →
        z = Nat.gcd a b ∧ c ≤ time P a b) ∧
      (∃ L : ℕ, ∀ a b, time P a b ≤ L*(TotalGuess.divisions (max a b) (min a b)+1)) ∧
      (∃ C : ℕ, 0 < C ∧ ∀ j a b : ℕ, 0 < a → 0 < b →
        2^(2^j * (time P a b - tower (C*(j+1)))) ≤ min a b / Nat.gcd a b) ∧
      (∃ K B : ℕ, 0 < K ∧ 0 < B ∧ ∀ a b u : ℕ, 0 < a → 0 < b → min a b / Nat.gcd a b ≤ u →
        2^(logStar (bitLength u)/K) * time P a b ≤ B*bitLength u) := by
  obtain ⟨k,hk,P,hP,h,ht⟩ := quantitative_program
  exact ⟨k,hk,P,hP,h.total,fun a b => (h.total a b).standard.exists,
    fun a b _ _ => (h.total a b).standard.correct,h.linear,ht,ht.integer⟩

namespace Tail

open Recursive

theorem quantitative_counterexample :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ f, ∃ e, body P f = {e}) ∧ IsTailRecursive (body P) (entry P) ∧
      (∀ a b c t, Machine.Steps (body P) (start P a b) c t →
        t.control.length+t.values.length ≤ 2*k+4) ∧
      (∀ a b, ∃ c, Machine.Steps (body P) (start P a b) c (halt P (Nat.gcd a b))) ∧
      (∀ a b c z, Machine.Steps (body P) (start P a b) c (halt P z) →
        z = Nat.gcd a b ∧ c ≤ time P a b) ∧
      (∃ K B : ℕ, 0 < K ∧ 0 < B ∧ ∀ a b u : ℕ, 0 < a → 0 < b → reduced a b ≤ u →
        2^(logStar (bitLength u)/K) * time P a b ≤ B*bitLength u) := by
  obtain ⟨k,hk,P,hP,h,ht⟩ := quantitative_program
  refine ⟨k,hk,P,hP,singleton P hP,compile_tailRecursive _ 0 pick,
    fun _ _ _ _ => bounded P,?_,correct P h,ht.integer⟩
  intro a b
  obtain ⟨c,hc⟩ := (h.total a b).standard.exists
  exact ⟨c,(run P ..).mpr hc⟩

end Tail
end ShortGCD.Deterministic
