module

public import ShortGCD.WordMachine

@[expose] public section

/-! # One integer with a safe residue at every clock index

Each admissible interval at a given scale contains several periods of
the next one. The construction on integers includes the rounding loss
at the endpoints.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Clock

def index (n : ℕ) := 1+64*n
def frequency (n : ℕ) := Nat.fib (index n+1+512)
def previous (n : ℕ) := Nat.fib (index n+512)

variable {b n m i δ B : ℕ}

theorem index_pos (n : ℕ) : 0 < index n := by unfold index; omega
@[simp] theorem index_succ (n : ℕ) : index (n+1) = index n + 64 := by unfold index; omega

lemma frequency_mono (hle : n ≤ m) : frequency n ≤ frequency m :=
  Nat.fib_mono (by unfold index; omega)

lemma frequency_large (n : ℕ) : 1024 ≤ frequency n := by
  exact le_trans (by norm_num : 1024 ≤ Nat.fib 512) (Nat.fib_mono (by omega))

lemma frequency_gap (n : ℕ) : 1024*frequency n ≤ frequency (n+1) := by
  unfold frequency
  rw [index_succ,show index n+64+1+512 = index n+1+512+63+1 by omega,
    Nat.fib_add (index n+1+512) 63]
  rw [mul_comm 1024]
  exact le_trans (Nat.mul_le_mul_left _ (by norm_num : 1024 ≤ Nat.fib 63))
    (Nat.le_add_right ..)

def Aligned (δ n : ℕ) :=
  ∃ q : ℕ, 8*(q*(4*frequency n))+17*frequency n ≤ 8*δ ∧
    8*δ ≤ 8*(q*(4*frequency n))+18*frequency n

lemma good_interval (b n : ℕ) :
    ∃ a, b ≤ a ∧ a + frequency n / 16 ≤ b+8*frequency n ∧
      ∀ δ, a ≤ δ → δ ≤ a + frequency n / 16 → Aligned δ n := by
  let f := frequency n
  have hf : 1024 ≤ f := frequency_large _
  let q := b/(4*f)+1
  have hq : b ≤ q*(4*f) := by
    unfold q
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ _ (by omega)).le
  have hq' : q*(4*f) ≤ b+4*f := by
    unfold q
    rw [Nat.succ_mul,mul_comm (b/(4*f))]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  refine ⟨q*(4*f)+17*f/8+1,by omega,by change _ + f/16 ≤ b+8*f; omega,?_⟩
  intro δ h₁ h₂
  exact ⟨q,by unfold f at *; omega,by unfold f at *; omega⟩

lemma nested_intervals (b n : ℕ) :
    ∃ δ, b ≤ δ ∧ δ ≤ b+8*frequency n ∧ ∀ m ≤ n, Aligned δ m := by
  induction n generalizing b with
  | zero =>
    obtain ⟨a,hl,hu,h⟩ := good_interval b 0
    refine ⟨a,hl,by omega,fun m hm => ?_⟩
    exact (Nat.eq_zero_of_le_zero hm).symm ▸ h a le_rfl (by omega)
  | succ n ih =>
    obtain ⟨a,hl,hu,h⟩ := good_interval b (n+1)
    obtain ⟨δ,h₁,h₂,hr⟩ := ih a
    have hm : δ ≤ a + frequency (n+1) / 16 := by
      have := frequency_gap n
      omega
    refine ⟨δ,hl.trans h₁,hm.trans hu,?_⟩
    intro m hmn
    rcases Nat.eq_or_lt_of_le hmn with rfl|hlt
    · exact h δ h₁ hm
    · exact hr m (Nat.le_of_lt_succ hlt)

theorem common_phase (h : 8*frequency n ≤ B) :
    ∃ δ, B ≤ δ ∧ δ ≤ 2*B ∧ ∀ m ≤ n, Aligned δ m := by
  obtain ⟨δ,hl,hu,h⟩ := nested_intervals B n
  exact ⟨δ,hl,by omega,h⟩

variable {E Z z : ℝ} {S : Finset ℝ} {F : Finset ℕ}

lemma Aligned.margin (h : Aligned δ n) (hz : 0 < Z) :
    ∃ q : ℕ,
      let A := base (level Z (index n+1))
      let R := δ*Z - q*(4*A)
      17*A ≤ 8*R ∧ 8*R ≤ 18*A := by
  obtain ⟨q,hl,hu⟩ := h
  refine ⟨q,?_⟩
  dsimp only
  rw [base_level]
  have hl' : 8*((q:ℝ)*(4*frequency n))+17*frequency n ≤ 8*δ := by exact_mod_cast hl
  have hu' : (8:ℝ)*δ ≤ 8*(q*(4*(frequency n:ℝ)))+18*frequency n := by exact_mod_cast hu
  unfold frequency at hl' hu'
  constructor <;> linarith [mul_le_mul_of_nonneg_right hl' hz.le,
    mul_le_mul_of_nonneg_right hu' hz.le]

/-- A stored displacement can be placed at the moving base in five calls. -/
lemma read_static {D : ℝ} {q : ℕ} (H : Clean S E F) (hd : D ∈ S) (hy : D+z ∈ S)
    (hs : |z| ≤ E) (hl : 17*base E ≤ 8*(D-q*(4*base E)))
    (hu : 8*(D-q*(4*base E)) ≤ 18*base E) :
    Calc S 5 (base E+z) := by
  have h₁ : Calc S 0 (4*base E) := by
    convert H.plain 67108864 (by decide) (by decide) using 1
    norm_num [base,mark]
    ring
  have h₂ : Calc S 0 (3*base E) := by
    convert H.plain 50331648 (by decide) (by decide) using 1
    norm_num [base,mark]
    ring
  let A := base E
  let R := D-q*(4*A)
  have he : 16777216*E = A := by norm_num [A,base,mark]
  have ep := H.pos
  have hr : 17*A ≤ 8*R := hl
  have hr' : 8*R ≤ 18*A := hu
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have h₃ : Calc S 1 R := (Calc.get hd).rem h₁ q rfl (by linarith) (by change R < 4*A; linarith)
  have h₄ : Calc S 1 (R+z) := (Calc.get hy).rem h₁ q
    (by unfold R A; ring) (by linarith) (by change R+z < 4*A; linarith)
  have h₅ : Calc S 2 (4*A-R) := h₁.diff h₃ rfl (by linarith) (by linarith)
  have h₆ : Calc S 3 (R-A) := h₂.diff h₅ (by unfold A; ring) (by linarith) (by linarith)
  change Calc S 5 (A+z)
  exact h₄.diff h₆ (by ring) (by linarith) (by linarith)

end ShortGCD.Packed
