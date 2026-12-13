module

public import ShortGCD.Deterministic.Supply
public import ShortGCD.Deterministic.Startup
public import ShortGCD.Deterministic.Magnitude

@[expose] public section

/-! # Quantitative supply of speeds

The compiler contributes a constant factor `D`. The target compensates
for this and for the last doubling. Its bit length is linear in `j`,
so the cost of reaching it has tower height linear in `j` as well.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe Words

def target (D j : ℕ) := 2*D*2^j+1

lemma target_height (D : ℕ) : LinearHeight (target D) :=
  ((LinearHeight.const (2*D)).mul ((LinearHeight.const 2).pow .identity)).add (.const 1)

lemma target_bits (D j : ℕ) : 2*(10*(target D j+1)+1) < 2^((40*D+42)*(j+1)) := by
  let v := 40*D+42
  have hp : 0 < 2^j := by positivity
  calc
    _ ≤ v * 2^j := by
      unfold target v
      rw [Nat.add_mul]
      rw [Nat.mul_assoc 40,Nat.mul_assoc 2]
      omega
    _ < 2^(v+j) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self hp
    _ ≤ _ := by
      apply Initialization.exp_le
      rw [Nat.mul_succ]
      unfold v
      have := Nat.le_mul_of_pos_left j (show 0 < 40*D+42 by omega)
      omega

theorem speed_supply (D : ℕ) :
    ∃ R, LinearHeight R ∧ ∀ j r, R j ≤ r →
      ∀ (e : ℕ → ℕ) (N t : ℕ), Segment e N →
        t+span r ≤ N → e t ≤ 4*factor (target D j) r*e (t+span r) →
          target D j ≤ (Level.atNode e t r).choice.d := by
  have ht := target_height D
  obtain ⟨s,hm,hv⟩ := Specs.choose_speed ht
  obtain ⟨K,hK,hs⟩ := Specs.opening_height hm
  have h₀ := Initialization.startLevel_height ht (hK.add (.const 2)) (40*D+42)
  have hh := ((((LinearHeight.const 4).add ht).add hK).add hm).add h₀
  refine ⟨_,hh,?_⟩
  intro j r hr e N t h ht' ha
  change 4+target D j+K j+(s j).magnitude+
    Initialization.startLevel (target D j) (K j+2) ((40*D+42)*(j+1)) ≤ r at hr
  obtain ⟨i,hi,hs'⟩ := Initialization.seeds_at (K:=K j+2) h ht' ha (target_bits D j) (by omega)
  apply Level.provides (hv j).1 (hv j).2 (hs j) _ h ht' ha hi hs'
  unfold Specs.magnitude at hr
  omega

end ShortGCD.Deterministic
