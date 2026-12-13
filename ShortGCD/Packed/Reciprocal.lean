module

public import ShortGCD.WordMachine

@[expose] public section

/-! # Choosing a reciprocal quotient with a wide remainder

Even when B²/y is an integer we can arrange a large enough
remainder for both probes. The answer only needs a possible decrement.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {B q : ℕ} {y D A : ℝ}

def divisor (B : ℕ) (y : ℝ) := 65536*y/B

structure Reciprocal (B : ℕ) (y : ℝ) (q : ℕ) : Prop where
  low : (B:ℝ) ≤ y
  high : y ≤ 5*B
  margin : ∃ a : ℕ, (a = 1 ∨ a = 2049) ∧
    q*divisor B y + 512 ≤ B*65536+(a:ℝ) ∧
    B*65536+(a:ℝ)+256 ≤ q*divisor B y + divisor B y

lemma shift (hd : 65536 ≤ D) (ha : 0 ≤ A) :
    ∃ q a : ℕ, (a = 1 ∨ a = 2049) ∧
      q*D+512 ≤ A+a ∧ A+a+256 ≤ q*D + D := by
  have hd' : 0 < D := by linarith
  let q := ⌊(A+1)/D⌋₊
  have h₁ : (q:ℝ)*D ≤ A+1 := (le_div_iff₀ hd').mp (Nat.floor_le (by positivity))
  have h₂ : A+1 < ((q:ℝ)+1)*D := (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one _)
  by_cases hl : (q:ℝ)*D+512 ≤ A+1
  · by_cases hu : A+1+256 ≤ (q:ℝ)*D + D
    · exact ⟨q,1,.inl rfl,by simpa,by simpa⟩
    · exact ⟨q+1,2049,.inr rfl,by push_cast; linarith,by push_cast; linarith⟩
  · exact ⟨q,2049,.inr rfl,by push_cast; linarith,by push_cast; linarith⟩

lemma divisor_range (hb : 0 < B) (hl : (B:ℝ) ≤ y) (hu : y ≤ 5*B) :
    65536 ≤ divisor B y ∧ divisor B y ≤ 327680 := by
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  rw [divisor, le_div_iff₀ hb',div_le_iff₀ hb']
  constructor <;> linarith

theorem reciprocal (hb : 0 < B) (hl : (B:ℝ) ≤ y) (hu : y ≤ 5*B) :
    ∃ q, Reciprocal B y q := by
  obtain ⟨q,a,h⟩ := shift (A:=(B:ℝ)*65536) (divisor_range hb hl hu).1 (by positivity)
  exact ⟨q,hl,hu,a,h⟩

theorem Reciprocal.round (h : Reciprocal B y q) (hb : 0 < B) :
    q ≤ B ∧ ⌊(B:ℝ)^2/y⌋₊ ≤ q ∧ q ≤ ⌊(B:ℝ)^2/y⌋₊+1 := by
  obtain ⟨a,ha,hl,hu⟩ := h.margin
  have ha' : (a:ℝ) ≤ 2049 := by rcases ha with rfl|rfl <;> norm_num
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hy := hb'.trans_le h.low
  have hd := (divisor_range hb h.low h.high).1
  have hd' : 0 < divisor B y := by linarith
  have he : (B:ℝ)^2/y * divisor B y = B*65536 := by
    unfold divisor
    field_simp
  have hq : (B:ℝ)^2/y < q+1 := by
    apply lt_of_mul_lt_mul_right _ hd'.le
    rw [he]
    linarith
  have hq' : (q:ℝ) < (B:ℝ)^2/y+1 := by
    apply lt_of_mul_lt_mul_right _ hd'.le
    rw [add_mul,he]
    linarith
  have hl' : (B:ℝ)^2/y ≤ B := by
    rw [div_le_iff₀ hy,sq]
    exact mul_le_mul_of_nonneg_left h.low hb'.le
  constructor
  · have : (q:ℝ) < B+1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  constructor
  · exact Nat.le_of_lt_succ (Nat.floor_lt (by positivity) |>.mpr (by push_cast; linarith))
  · have : (q:ℝ) < (⌊(B:ℝ)^2/y⌋₊:ℝ)+1+1 := by
      linarith [Nat.lt_floor_add_one ((B:ℝ)^2/y)]
    exact Nat.le_of_lt_succ (by exact_mod_cast this)

variable {M : Device} {S : Finset ℝ} {E J K : ℝ} {F : Finset ℕ}

lemma div_size (H : Frame M S E J F) (h : Reciprocal M.B y q) :
    |y| ≤ (M.B:ℝ)^2 := by
  have h₁ := H.large
  have h₂ := h.low
  rw [abs_of_pos (H.pos.trans_le h₂)]
  nlinarith [h.high]

/-- Two amplifications use the existing constant factors B¹⁵ and B⁸.
The second is arranged to leave room for the larger displacement. -/
theorem make_divisor (H : Frame M S E J F) (h : Reciprocal M.B y q)
    (hy : code M.B E J (word y) ⊆ S) :
    Calc S 3 (mark E 524288 + divisor M.B y * E) := by
  let z := y * unit M.B E
  let u := ((M.B^15:ℕ):ℝ)*z
  have hs : |z| ≤ E := H.word_size (.inl rfl) (div_size H h)
  have ht : |u| ≤ E := by
    unfold u
    rw [abs_mul,Nat.abs_cast,Nat.cast_pow]
    exact H.amp_size (.inl rfl) (div_size H h) (pow_le_pow_right₀ H.one_le (by decide))
  have hv := code_word.mp hy E (.inl rfl)
  have hm : M.B^15 ∈ F := H.reg (by simp [regular])
  have hn : M.B^8 ∈ F := H.reg (by simp [regular])
  have hh := H.clean.amplify (b:=1048576) hm (by decide) (by decide)
    (H.clean.move (.get hv) hs le_rfl (by decide) (by decide)) hs ht
  have hg := H.clean.scale hn (2*524288) 524288 (by decide) (by decide) (by decide)
  have he : ((M.B^8:ℕ):ℝ)*u = divisor M.B y*E := by
    unfold divisor u z unit mark
    push_cast
    have hp := H.pos
    field_simp
  rw [Nat.cast_pow] at he
  obtain ⟨hl,hu⟩ := divisor_range H.nat_pos h.low h.high
  have ep := H.clean.pos
  have h₁ := mul_le_mul_of_nonneg_right hl ep.le
  have h₂ := mul_le_mul_of_nonneg_right hu ep.le
  have h₃ := abs_le.mp ht
  change Calc S 2 (mark E 1048576 + -u) at hh
  refine hg.rem hh (M.B^8) ?_ ?_ ?_ <;> norm_num [mark] <;> linarith

theorem prepare_reciprocal (H : Frame M S E J F) (h : Reciprocal M.B y q)
    (hy : code M.B E J (word y) ⊆ S) : Prepared S M.B E J (word q) := by
  intro K hK
  have hg := make_divisor H h hy
  have ⟨hz,ht⟩ := H.unit_size hK
  have hz' := H.unit_mem hK
  have h₁ := abs_le.mp hz
  have h₂ := H.clean.flip (b:=524288) (.get hz') hz le_rfl (by decide) (by decide)
  have ep := H.clean.pos
  obtain ⟨hl,hu⟩ := divisor_range H.nat_pos h.low h.high
  have hs := mul_le_mul_of_nonneg_right hl ep.le
  have ht' := mul_le_mul_of_nonneg_right hu ep.le
  have hd : Calc S 4 (divisor M.B y * E) := by
    refine hg.diff (H.clean.plain 524288 (by decide) (by decide)) ?_ ?_ ?_ <;>
      norm_num [mark] <;> linarith
  have hd' : Calc S 5 (divisor M.B y * E + unit M.B K) := by
    refine hg.diff h₂ ?_ ?_ ?_ <;> norm_num [mark] <;> linarith
  obtain ⟨a,ha,hh,hk⟩ := h.margin
  let A := mark E (M.B*65536+a)
  have hb : M.B ∈ F := H.reg (by simp [regular])
  have hA : A ∈ S := H.clean.mem _ hb _ _ (by decide) (by omega) (by omega)
  have hA' : A + mark E 64 ∈ S := by
    have hh := H.clean.mem _ hb 65536 (a+64) (by decide) (by omega) (by omega)
    unfold A mark
    unfold mark at hh
    rwa [← Nat.add_assoc,Nat.cast_add,add_mul] at hh
  have hq := (h.round H.nat_pos).1
  have hq' : (q:ℝ) ≤ 2*(M.B:ℝ)^16 := by
    have hb' : (M.B:ℝ) ≤ (M.B:ℝ)^16 := by
      simpa using pow_le_pow_right₀ H.one_le (by decide : 1 ≤ 16)
    linarith [show (q:ℝ) ≤ M.B by exact_mod_cast hq]
  have hs' : |(q:ℝ)*unit M.B K| ≤ E := by
    rw [abs_mul,Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hq' (abs_nonneg _)).trans ht
  have htA : A = ((M.B:ℝ)*65536+a)*E := by unfold A mark; push_cast; rfl
  refine (probe H.clean H.clean.zero (p:=q) (by omega) hA hA' hd hd' rfl ?_ ?_
    hz' hz hs').cost (by decide)
  · rw [htA]
    linarith [mul_le_mul_of_nonneg_right hh ep.le]
  · rw [htA]
    linarith [mul_le_mul_of_nonneg_right hk ep.le]

end ShortGCD.Packed
