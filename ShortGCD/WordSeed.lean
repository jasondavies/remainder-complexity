module

public import ShortGCD.WordMachine

@[expose] public section

/-! # The finite list of coefficients behind a fresh clock

The representation of all constant words uses the same two unit
coefficients. This allows one to prepare the *next* copy of every
constant word from the current copy, without listing the digits of
the encodings of the digits themselves.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Clock

namespace Seed

def center (k i : ℕ) := Nat.fib (i+1+512)*k

def quantum (B k i : ℕ) := Nat.fib (i+512)*(k/(256*B^24))

def carrier (k i : ℕ) :=
  (2*Nat.fib (i+512)-16777216*Nat.fib (i+448))*(k/16777216)

def plain (A : Archive) (k i a : ℕ) :=
  a*Nat.fib (i+512)*(k/(16777216*A.den))

def coefficients (A : Archive) (B k i : ℕ) :=
  insert (carrier k i) ((labels A B).image (plain A k i))

def list (A : Archive) (B k i : ℕ) :=
  insert (center k i) (insert (quantum B k i) (insert (quantum B k (i+1))
    (coefficients A B k i ∪ coefficients A B k (i+1))))

variable {M : Device} {A : Archive} {B k i j a : ℕ} {x : ℝ}

theorem count : #(list A B k i) ≤ 2^60 := by
  have hc (j : ℕ) : #(coefficients A B k j) ≤ 2^56+1 :=
    cons_card (card_image_le.trans labels_card)
  have h := (card_union_le ..).trans (Nat.add_le_add (hc i) (hc (i+1)))
  exact (cons_card (cons_card (cons_card h))).trans (by decide)

theorem center_eq (k i : ℕ) (x : ℝ) :
    base (level (k*x) (i+1)) = center k i*x := by
  rw [base_level]
  unfold center
  rw [Nat.cast_mul,mul_assoc]

theorem quantum_eq (h : 256*B^24 ∣ k) (hb : 0 < B) (i : ℕ) (x : ℝ) :
    unit B (level (k*x) i) = quantum B k i*x := by
  have ht : ((k/(256*B^24):ℕ):ℝ)*(256*(B:ℝ)^24) = k := by
    exact_mod_cast Nat.div_mul_cancel h
  unfold unit level strand mark quantum
  rw [Nat.cast_mul]
  generalize (Nat.fib (i+512):ℝ) = f
  norm_num
  field_simp
  linear_combination -65536*f*x*ht

theorem plain_eq (h : 16777216*A.den ∣ k) (hd : 0 < A.den) (i a : ℕ) (x : ℝ) :
    line (k*x) A.den a i = plain A k i a*x := by
  have ht : ((k/(16777216*A.den):ℕ):ℝ)*(16777216*(A.den:ℝ)) = k := by
    exact_mod_cast Nat.div_mul_cancel h
  unfold line level strand mark plain
  simp only [Nat.cast_mul]
  generalize (Nat.fib (i+512):ℝ) = f
  field_simp
  linear_combination -(a:ℝ)*f*x*ht

theorem scaled_fib (i : ℕ) : 16777216*Nat.fib (i+448) < 2*Nat.fib (i+512) := by
  have h := blend_pos (Z:=1) (by norm_num) i
  unfold blend base mark level strand at h
  exact_mod_cast (show 16777216*(Nat.fib (i+448):ℝ) < 2*Nat.fib (i+512) by
    generalize (Nat.fib (i+512):ℝ) = f at h ⊢
    generalize (Nat.fib (i+448):ℝ) = g at h ⊢
    norm_num at h
    linarith)

theorem carrier_eq (h : 16777216 ∣ k) (i : ℕ) (x : ℝ) :
    blend (k*x) i = carrier k i*x := by
  have ht : ((k/16777216:ℕ):ℝ)*16777216 = k := by exact_mod_cast Nat.div_mul_cancel h
  unfold blend base mark level strand carrier
  rw [Nat.cast_mul,Nat.cast_sub (scaled_fib i).le]
  push_cast
  linear_combination -(2*(Nat.fib (i+512):ℝ)-16777216*Nat.fib (i+448))*x/16777216*ht



structure Well (A : Archive) (B k i : ℕ) : Prop where
  pos : 0 < k
  head : k ≤ B^128
  pulse : 256*B^24 ∣ k
  grid : 16777216*A.den ∣ k
  length : Nat.fib (i+1+512) ≤ B

namespace Well
variable (H : Well A B k i)
include H

theorem scale : 16777216 ∣ k := dvd_trans (dvd_mul_right _ A.den) H.grid

theorem short (hj : j ≤ i) : Well A B k j where
  pos := H.pos
  head := H.head
  pulse := H.pulse
  grid := H.grid
  length := (Nat.fib_mono (by omega)).trans H.length

theorem fits (D : Config M A) (he : B = M.B) (ha : a ∈ list A B k i) :
    0 < a ∧ a ≤ B^156 := by
  subst B
  have hb := D.sized.pos
  have hd := D.stores.den_pos
  have hp := H.pos
  have ht := H.head
  have hf {j : ℕ} (hj : j ≤ i+1) : Nat.fib (j+512) ≤ M.B :=
    (Nat.fib_mono (by omega)).trans H.length
  have hbound (j : ℕ) (hj : j ≤ i+1) : Nat.fib (j+512)*k ≤ M.B^129 := by
    rw [show M.B^129 = M.B*M.B^128 by ring]
    exact Nat.mul_le_mul (hf hj) ht
  have hu : M.B^129 ≤ M.B^156 := Nat.pow_le_pow_right hb (by decide)
  have hu' (j : ℕ) (hj : j ≤ i+1) :
      0 < quantum M.B k j ∧ quantum M.B k j ≤ M.B^156 := by
    have hq := Nat.div_pos (Nat.le_of_dvd hp H.pulse) (by positivity)
    have hfj := Nat.fib_pos.mpr (show 0 < j+512 by omega)
    exact ⟨Nat.mul_pos hfj hq,
      (Nat.mul_le_mul_left _ (Nat.div_le_self ..)).trans ((hbound j hj).trans hu)⟩
  have hv (j : ℕ) (hj : j ≤ i+1) (a : ℕ) (ha : a ∈ coefficients A M.B k j) :
      0 < a ∧ a ≤ M.B^156 := by
    rcases mem_insert.mp ha with rfl|ha
    · have hc := Nat.sub_pos_of_lt (scaled_fib j)
      have hq := Nat.div_pos (Nat.le_of_dvd hp H.scale) (by decide)
      refine ⟨Nat.mul_pos hc hq,?_⟩
      have hle := Nat.sub_le (2*Nat.fib (j+512)) (16777216*Nat.fib (j+448))
      calc
        _ ≤ 2*Nat.fib (j+512)*k := Nat.mul_le_mul hle (Nat.div_le_self ..)
        _ ≤ M.B*(M.B^129) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul (le_trans (by decide) D.large) (hbound j hj)
        _ = M.B^130 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hb (by decide)
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
      obtain ⟨hm₁,hm₂⟩ := D.label_size hm
      have hfj := Nat.fib_pos.mpr (show 0 < j+512 by omega)
      have hq := Nat.div_pos (Nat.le_of_dvd hp H.grid) (by positivity)
      refine ⟨Nat.mul_pos (Nat.mul_pos hm₁ hfj) hq,?_⟩
      calc
        _ ≤ M.B^27*M.B*M.B^128 :=
          Nat.mul_le_mul (Nat.mul_le_mul hm₂ (hf hj)) ((Nat.div_le_self ..).trans ht)
        _ = _ := by ring
  simp only [list,mem_insert,mem_union] at ha
  rcases ha with rfl|rfl|rfl|ha|ha
  · exact ⟨Nat.mul_pos (Nat.fib_pos.mpr (by omega)) hp,(hbound _ le_rfl).trans hu⟩
  · exact hu' _ (by omega)
  · exact hu' _ le_rfl
  · exact hv _ (by omega) _ ha
  · exact hv _ le_rfl _ ha


theorem of_bank (hd : 0 < A.den) (hb : B = M.B) (hz : M.Z = k*x)
    {z : ℝ} (hz' : z ∈ bank M A i) :
    ∃ a ∈ list A B k i, z = a*x := by
  subst B
  have hc (j a : ℕ) (hj : j = i ∨ j = i+1) (ha : a ∈ coefficients A M.B k j) :
      a ∈ list A M.B k i := by
    rcases hj with rfl|rfl <;> simp [list,ha]
  rcases mem_union.mp hz' with h|h
  · have hs (j : ℕ) (hj : j = i ∨ j = i+1) (he : z = blend M.Z j) :
        ∃ a ∈ list A M.B k i, z = a*x :=
      ⟨_,hc _ _ hj (mem_insert_self ..),by rw [he,hz,carrier_eq H.scale]⟩
    rcases mem_insert.mp h with h|h
    · exact hs _ (.inr rfl) h
    · exact hs _ (.inl rfl) (mem_singleton.mp h)
  · obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
    have hs (j : ℕ) (hj : j = i ∨ j = i+1) (he : z = line M.Z A.den a j) :
        ∃ a ∈ list A M.B k i, z = a*x := by
      have hmem : plain A k j a ∈ coefficients A M.B k j :=
        mem_insert_of_mem (mem_image_of_mem _ ha)
      exact ⟨_,hc _ _ hj hmem,by rw [he,hz,plain_eq H.grid hd]⟩
    rcases mem_insert.mp h with h|h
    · exact hs _ (.inr rfl) h
    · exact hs _ (.inl rfl) (mem_singleton.mp h)

theorem of_shelf (D : Config M A) (hb : B = M.B) (hz : M.Z = k*x)
    {z : ℝ} (hz' : z ∈ shelf M A i) :
    (∃ a ∈ list A B k i, z = a*x) ∨
    ∃ a ∈ list A B k i, ∃ e ∈ M.consts, z = center k i*x+a*(e*x) := by
  subst B
  rcases mem_union.mp hz' with h|h
  · exact .inl (H.of_bank D.stores.den_pos rfl hz h)
  obtain ⟨n,hn,h⟩ := mem_biUnion.mp h
  right
  simp only [wire,code,mem_insert,mem_singleton,hz,center_eq,quantum_eq H.pulse D.sized.pos] at h
  rcases h with rfl|rfl
  · exact ⟨quantum M.B k (i+1),by simp [list],n,hn,by ring⟩
  · exact ⟨quantum M.B k i,by simp [list],n,hn,by ring⟩

end Well

end Seed

end ShortGCD.FixedRegister.Pulses
