module

public import ShortGCD.Residues.CRT

@[expose] public section

/-! # Prescribing divisibility in a diagram with one exact divisor

If all strict exact divisions use `y` as divisor, we can prescribe
the residues of larger labels at `y` by colors. This is possible
even with repeated outputs and sharing of intermediate results.
-/

namespace ShortGCD.Residues
variable {F : Finset RemFact} {n x v y z N : ℕ} {c π t : ℕ → ℕ}

/-- Ignore trivial exact divisions, such as `x % x`. -/
def Anchor (F : Finset RemFact) (y : ℕ) : Prop :=
  ∀ x v, (x,v,0) ∈ F → v < x → v = y

/-- The extra color `y` stands for residue one. Smaller colors stand
for the corresponding label, so that zero is distinguished. -/
structure Coloring (F : Finset RemFact) (y : ℕ) (c : ℕ → ℕ) : Prop where
  small : ∀ x, x < y → c x = x
  root : c y = 0
  bound : ∀ x, c x ≤ y
  rule : ∀ x v z, (x,v,z) ∈ F → v < x → c v = 0 → c x = c z

/-- First realize the interval through `y` with pairwise coprime
labels. No strict exact division occurs in this interval. -/
lemma initial (hs : SoundRems F) (ha : Anchor F y) :
    ∃ π, Stage F 1 (fun _ => 0) y π π ∧ ∀ i, 0 < i → i ≤ y → 1 < π i := by
  have hb : Stage F 1 (fun _ => 0) 0 (fun _ => 0) (fun _ => 0) := by
    constructor <;> intros <;> first | rfl | omega
  obtain ⟨P,T,h,-,ht⟩ := hb.grow hs Nat.one_pos (fun _ _ => by simp)
    (fun _ _ _ _ _ _ => rfl) (Nat.zero_le y)
    (fun x v f d l => by have := ha x v f d; omega)
  have e : ∀ i, 0 < i → i ≤ y → P i = T i :=
    fun i hi hl => by simpa using h.split hi hl
  exact ⟨P,⟨h.zero,h.inc,fun hi hl => by rw [e _ hi hl]; exact h.pos hi hl,
    fun _ _ => by simp,
    fun hi hl hj hj' hn => by rw [e _ hi hl,e _ hj hj']; exact h.pair hi hl hj hj' hn,
    fun _ _ => by simp,h.residue,h.rem⟩,fun i hi hl => by rw [e _ hi hl]; exact ht i hi hl⟩

/-- Interpret the colors after choosing the labels through `y`. -/
def row (y : ℕ) (c π : ℕ → ℕ) (x : ℕ) := if c x = y then 1 else π (c x)

lemma row_zero (hy : 0 < y) (hc : Coloring F y c)
    (h : Stage F 1 (fun _ => 0) y π π) (x : ℕ) :
    row y c π x = 0 ↔ c x = 0 := by
  have he : π (c x) = 0 ↔ c x = 0 := by
    refine ⟨fun hz => ?_,fun hz => by rw [hz,h.zero]⟩
    by_contra hn
    have := h.inc (Nat.pos_of_ne_zero hn) (hc.bound x)
    omega
  unfold row
  split
  next hxy => simp [hxy,hy.ne']
  next => exact he

lemma change_anchor (hy : 0 < y) (hc : Coloring F y c)
    (h : Stage F 1 (fun _ => 0) y π π) :
    Stage F (π y) (row y c π) y π (Function.update π y 1) := by
  have r0 : row y c π y = 0 := (row_zero hy hc h _).mpr hc.root
  have r {i} (hi : i < y) : row y c π i = π i := by simp [row,hc.small _ hi,hi.ne]
  refine ⟨h.zero,h.inc,?_,?_,?_,?_,?_,h.rem⟩
  · intro i hi hl
    rcases hl.eq_or_lt with rfl|l
    · simp
    · simpa [l.ne] using h.pos hi hl
  · intro i hi hl
    rcases hl.eq_or_lt with rfl|l
    · simp
    · simpa [l.ne] using h.pair hy le_rfl hi hl l.ne'
  · intro i j hi hl hj hl' hn
    by_cases e : i = y
    · simp [e]
    by_cases e' : j = y
    · simp [e']
    simpa [e,e'] using h.pair hi hl hj hl' hn
  · intro i hi hl
    rcases hl.eq_or_lt with rfl|l
    · simp [r0]
    · have hn := (h.pos hi hl).ne'
      simp [r l,hn,l.ne]
  · intro i hl
    rcases hl.eq_or_lt with rfl|l
    · rw [r0]; exact Nat.modulus_modEq_zero
    · rw [r l]


structure Realizes (F : Finset RemFact) (y N : ℕ) (c π : ℕ → ℕ) : Prop where
  zero : π 0 = 0
  inc : ∀ {i j}, i < j → j ≤ N → π i < π j
  rem : ∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1
  dvd : ∀ i, i ≤ N → (π y ∣ π i ↔ c i = 0)
  isolated : ∀ i j, 0 < i → i ≤ N → 0 < j → j ≤ N → i ≠ j → i ≠ y → ¬ π i ∣ π j

theorem realize (hs : SoundRems F) (ha : Anchor F y) (hy : 0 < y) (hc : Coloring F y c)
    (hn : y ≤ N) (hb : ∀ f ∈ F, f.1 ≤ N ∧ f.2.1 ≤ N) :
    ∃ π, Realizes F y N c π := by
  obtain ⟨P,h,hp⟩ := initial hs ha
  have hk := hp y hy le_rfl
  have hu : ∀ i, row y c P i ≠ 0 → Nat.Coprime (row y c P i) (P y) := by
    intro i hi
    have hn' := mt (row_zero hy hc h i).mpr hi
    unfold row
    split
    · simp
    next e => exact h.pair (Nat.pos_of_ne_zero hn') (hc.bound i) hy le_rfl e
  have hr : ∀ i j z, (i,j,z) ∈ F → j < i → row y c P j = 0 → row y c P i = row y c P z := by
    intro i j z f d hj
    simp only [row,hc.rule i j z f d ((row_zero hy hc h j).mp hj)]
  obtain ⟨π,t,H,E,B⟩ := (change_anchor hy hc h).grow hs (by omega) hu hr hn
    (fun x v e d _ => by rw [ha x v e d]; simp)
  have e := (E y le_rfl).1
  refine ⟨π,H.zero,H.inc,?_,?_,?_⟩
  · rintro ⟨i,j,z⟩ hf
    obtain ⟨hj,hz⟩ := hs _ hf
    obtain ⟨hi',hj'⟩ := hb _ hf
    dsimp only at hj hz hi' hj' ⊢
    refine ⟨H.zero ▸ (H.inc (Nat.pos_of_ne_zero hj) hj').ne',?_⟩
    rcases lt_trichotomy i j with d|rfl|d
    · rw [hz,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt (H.inc d hj')]
    · rw [hz,Nat.mod_self,Nat.mod_self,H.zero]
    · exact (H.rem hf d hi').symm
  · intro i hi
    rw [e,← Nat.modEq_zero_iff_dvd,← row_zero hy hc h i]
    constructor
    · intro hd
      by_contra hne
      have he := Nat.modEq_zero_iff_dvd.mp ((H.residue hi).symm.trans hd)
      have := (hu i hne).symm.eq_one_of_dvd he
      omega
    · intro he
      exact (H.residue hi).trans (by rw [he])
  · intro i j hi hi' hj hj' hn' hiy hd
    have hc' := H.private_coprime hj hj' hi hi' hn'.symm
    have hd' : t i ∣ π i := by rw [H.split hi hi']; exact dvd_mul_left _ _
    have ht := hc'.symm.eq_one_of_dvd (hd'.trans hd)
    rcases lt_or_gt_of_ne hiy with l|l
    · rw [(E i l.le).2,Function.update_of_ne hiy] at ht
      exact (hp i hi l.le).ne' ht
    · exact (B i l hi').ne' ht

end ShortGCD.Residues
