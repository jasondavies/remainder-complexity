module

public import ShortGCD.WordPulse

@[expose] public section

/-! # A table of arbitrarily many integers in a bounded number of registers

The moduli are in an arithmetic progression with a large common offset.
The data specifying the table are chosen before the word radix B. The
table is held by two scaled multiples of the grid spacing. The word
address is used directly.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item

structure Archive where
  r : ℕ
  P : ℕ
  c : ℕ
  T : ℕ

namespace Archive

def den (A : Archive) : ℕ := 16*A.r

def modulus (A : Archive) (j : ℕ) : ℕ := A.den+A.c+A.P*j

structure Stores (A : Archive) (cap : ℕ) (f : ℕ → ℕ) : Prop where
  pos : 0 < A.r
  dyadic : ∃ k : ℕ, A.den = 2^k
  stride : A.P ≤ A.den
  offset : A.c ≤ A.den
  dividend : 0 < A.T
  address : ∀ j < cap, 64*(A.c+A.P*j) ≤ A.den
  small : ∀ j < cap, 16*(f j+2)^2 ≤ A.r
  tiny : ∀ j < cap, 65536*f j ≤ A.den
  crt : ∀ j < cap, A.T % A.modulus j = 8*A.r+f j

structure Sized (A : Archive) (B : ℕ) : Prop where
  pos : 0 < B
  dvd : A.den ∣ B
  value : A.T ≤ B

variable {A : Archive} {cap B j : ℕ} {f : ℕ → ℕ}

theorem Sized.den_le (h : A.Sized B) : A.den ≤ B := Nat.le_of_dvd h.pos h.dvd
theorem Stores.den_pos (h : A.Stores cap f) : 0 < A.den := Nat.mul_pos (by decide) h.pos

private theorem pair_coprime {b P i j : ℕ} (hc : b.Coprime P)
    (h : i < j) (hd : j-i ∣ P) : (b+P*i).Coprime (b+P*j) := by
  have h₁ : (b+P*i).Coprime P := (Nat.coprime_add_mul_left_left ..).mpr hc
  have h₂ := h₁.mul_right (h₁.of_dvd_right hd)
  rw [show b+P*j = b+P*i+P*(j-i) by
    rw [add_assoc,← mul_add,Nat.add_sub_of_le h.le]]
  exact (Nat.coprime_self_add_right ..).mpr h₂


/-- A common modulus scale for all tables with the given dimensions. -/
def bits (cap V : ℕ) : ℕ :=
  let P := cap.factorial
  4 + (64*(P+1+P*cap)+(16*(V+2)^2+65536*V))

theorem bounded_stores (cap : ℕ) (hp : 0 < cap) (f : ℕ → ℕ) (V : ℕ)
    (hf : ∀ j < cap, f j ≤ V) :
    ∃ A : Archive, A.Stores cap f ∧ A.den = 2^bits cap V ∧ A.T ≤ (2*A.den)^cap := by
  let P := cap.factorial
  have hp' : 0 < P := Nat.factorial_pos _
  let e := 64*(P+1+P*cap)+(16*(V+2)^2+65536*V)
  let r := 2^e
  let d := 16*r
  have hr : e < r := Nat.lt_two_pow_self
  have hd : 0 < r := by omega
  have hbound : 64*(P+1+P*cap)+(16*(V+2)^2+65536*V) < r := hr
  let c := P+1-d%P
  have hc : c ≤ P+1 := Nat.sub_le _ _
  have hcop : (d+c).Coprime P := by
    have he : d+c = 1+P*(d/P+1) := by
      unfold c
      rw [mul_add,mul_one]
      have := Nat.div_add_mod d P
      have := Nat.mod_lt d hp'
      omega
    rw [he,Nat.coprime_add_mul_left_left]
    simp
  let m (j : ℕ) := d+c+P*j
  have hm (j : ℕ) (_ : j ∈ range cap) : m j ≠ 0 := by
    unfold m d
    positivity
  have hpp : Set.Pairwise (↑(range cap) : Set ℕ) (fun i j => (m i).Coprime (m j)) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_or_gt_of_ne hij with h|h
    · exact pair_coprime hcop h (Nat.dvd_factorial (by omega) (by omega))
    · exact (pair_coprime hcop h (Nat.dvd_factorial (by omega) (by omega))).symm
  let a (j : ℕ) := 8*r+f j
  let z := Nat.chineseRemainderOfFinset a m (range cap) hm hpp
  let T := z.val
  have hT := z.property
  have hsize : T ≤ (2*d)^cap := by
    refine (Nat.chineseRemainderOfFinset_lt_prod a m hm hpp).le.trans ?_
    calc
      _ ≤ ∏ _j ∈ range cap, 2*d := by
        apply Finset.prod_le_prod
        intro j hj
        have := Nat.mul_le_mul_left P (mem_range.mp hj).le
        unfold m d
        omega
      _ = _ := by simp
  have hg (j : ℕ) (hj : j < cap) : 16*(f j+2)^2 + 65536*f j < r := by
    have := hf j hj
    exact lt_of_le_of_lt (show _ ≤ 16*(V+2)^2+65536*V by gcongr) (by omega)
  have hv (j : ℕ) (hj : j < cap) : T % m j = 8*r+f j := by
    have eq : T % m j = a j % m j := hT j (mem_range.mpr hj)
    rw [eq,Nat.mod_eq_of_lt]
    unfold a m d
    have := hg j hj
    omega
  have heq : d = 2^(4+e) := by simp [d,r,pow_add]
  refine ⟨⟨r,P,c,T⟩,⟨hd,⟨4+e,heq⟩,?_,?_,?_,?_,?_,?_,hv⟩,heq,hsize⟩
  · simp only [den]; omega
  · simp only [den]; omega
  · have := hv 0 hp
    change 0 < T
    by_contra! he
    rw [show T = 0 by omega,Nat.zero_mod] at this
    omega
  · intro j hj
    simp only [den]
    have := Nat.mul_le_mul_left P hj.le
    omega
  · intro j hj
    have := hg j hj
    change _ ≤ r
    omega
  · intro j hj
    have := hg j hj
    simp only [den]
    omega


/-- Only the number of coefficients enters the width bound. -/
theorem exists_stores (cap : ℕ) (hp : 0 < cap) (f : ℕ → ℕ) :
    ∃ A : Archive, A.Stores cap f := by
  obtain ⟨A,hA,_,_⟩ := bounded_stores cap hp f ((range cap).sup f)
    (fun _ hj => le_sup (mem_range.mpr hj))
  exact ⟨A,hA⟩

def factor (A : Archive) (B : ℕ) : ℕ := B^24/A.den*A.P

def seed (A : Archive) (B : ℕ) : ℕ := (2*A.factor B+1)*A.den+A.c

def spacing (A : Archive) (E : ℝ) : ℝ := mark E 65536 / A.den

theorem Sized.factor_eq (h : A.Sized B) :
    A.factor B * A.den = B^24*A.P := by
  unfold factor
  rw [mul_right_comm,Nat.div_mul_cancel (h.dvd.trans (dvd_pow_self _ (by decide)))]

theorem Stores.factor_bound (h : A.Stores cap f) (hb : A.Sized B) :
    A.factor B ≤ B^24 := by
  apply Nat.le_of_mul_le_mul_right _ h.den_pos
  rw [hb.factor_eq]
  exact Nat.mul_le_mul_left _ h.stride

theorem Stores.seed_bound (h : A.Stores cap f) (hb : A.Sized B) (hlarge : 4 ≤ B) :
    A.seed B ≤ B^26 := by
  have h₁ := h.factor_bound hb
  have h₂ := h.offset.trans hb.den_le
  have h₃ := hb.den_le
  have h₄ : 1 ≤ B^24 := Nat.one_le_pow _ _ hb.pos
  calc
    _ ≤ (2*B^24+1)*B+B := by unfold seed; gcongr
    _ ≤ 4*(B^24*B) := by nlinarith
    _ ≤ B*(B^24*B) := by gcongr
    _ = _ := by ring

theorem Stores.spacing_eq (h : A.Stores cap f) (E : ℝ) :
    (A.den:ℝ)*A.spacing E = mark E 65536 := by
  have hd := h.den_pos
  unfold spacing
  field_simp

theorem Stores.spacing_pos (h : A.Stores cap f) {E : ℝ} (he : 0 < E) :
    0 < A.spacing E := by
  have hd := h.den_pos
  unfold spacing mark
  positivity

theorem Stores.factor_unit (h : A.Stores cap f) (hb : A.Sized B) (E : ℝ) :
    (A.factor B:ℝ)*unit B E = A.P*A.spacing E := by
  have hd := h.den_pos
  have hp := hb.pos
  have ht : (A.factor B:ℝ)*A.den = (B:ℝ)^24*A.P := by exact_mod_cast hb.factor_eq
  unfold spacing unit
  field_simp
  linear_combination mark E 65536 * ht

end Archive


structure Deck (M : Device) (A : Archive) (S : Finset ℝ) (E J : ℝ) (F : Finset ℕ)
    : Prop extends Frame M S E J F where
  stores : A.Stores M.cap M.table
  sized : A.Sized M.B
  low : A.r ∈ F
  high : A.r+1 ∈ F
  address : (A.seed M.B:ℝ)*A.spacing E ∈ S
  table : (A.T:ℝ)*A.spacing E ∈ S

namespace Deck

variable {M : Device} {A : Archive} {S : Finset ℝ} {E J K : ℝ} {F : Finset ℕ}
  {j : ℕ} (H : Deck M A S E J F)

include H


theorem modulus (hj : j < M.cap) (hw : |(j:ℝ)| ≤ (M.B:ℝ)^2)
    (hx : code M.B E J (word j) ⊆ S) :
    Calc S 2 ((A.modulus j:ℝ)*A.spacing E) := by
  have he := H.clean.pos
  have hp := H.stores.spacing_pos he
  have hden := H.stores.spacing_eq E
  have hh : 64*((A.c:ℝ)+A.P*j) ≤ A.den := by exact_mod_cast H.stores.address j hj
  have hsmall := H.word_size (.inl rfl) hw
  have hdiv := H.clean.flip (b:=131072) (.get (code_word.mp hx E (.inl rfl)))
    hsmall le_rfl (by decide) (by decide)
  refine (Calc.get H.address).rem hdiv (A.factor M.B) ?_ (by positivity) ?_
  · have hf := H.stores.factor_unit H.sized E
    unfold Archive.modulus Archive.seed
    push_cast
    have h₂ : mark E 131072 = 2*mark E 65536 := by norm_num [mark]; ring
    rw [h₂,← hden]
    linear_combination -(j:ℝ)*hf
  · have hle := mul_le_mul_of_nonneg_right hh hp.le
    have hs := (abs_le.mp hsmall).2
    unfold Archive.modulus
    push_cast
    norm_num [mark] at hden ⊢
    linarith

theorem residue (hj : j < M.cap) (hw : |(j:ℝ)| ≤ (M.B:ℝ)^2)
    (hx : code M.B E J (word j) ⊆ S) :
    Calc S 3 (mark E 32768+(M.table j:ℝ)*A.spacing E) := by
  have he := H.clean.pos
  have hp := H.stores.spacing_pos he
  have hden := H.stores.spacing_eq E
  have heq : mark E 32768+(M.table j:ℝ)*A.spacing E =
      ((8*A.r+M.table j:ℕ):ℝ)*A.spacing E := by
    norm_num [mark,Archive.den] at hden ⊢
    linarith
  rw [heq,← H.stores.crt j hj]
  refine (Calc.get H.table).rem (H.modulus hj hw hx) (A.T/A.modulus j) ?_ (by positivity) ?_
  · have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.mod_add_div A.T (A.modulus j))
    push_cast at h
    linear_combination A.spacing E * h
  · gcongr
    exact Nat.mod_lt _ (by unfold Archive.modulus; have := H.stores.den_pos; omega)

theorem div_shift (hj : j < M.cap) :
    |(M.table j:ℝ)*A.spacing E| ≤ E := by
  have he := H.clean.pos
  have hp := H.stores.spacing_pos he
  have hden := H.stores.spacing_eq E
  rw [abs_of_nonneg (by positivity)]
  have ht : 65536*(M.table j:ℝ) ≤ A.den := by exact_mod_cast H.stores.tiny j hj
  norm_num [mark] at hden
  linarith [mul_le_mul_of_nonneg_right ht hp.le]

theorem lookup (hj : j < M.cap) (hw : |(j:ℝ)| ≤ (M.B:ℝ)^2)
    (hout : |(M.table j:ℝ)| ≤ (M.B:ℝ)^2) (hx : code M.B E J (word j) ⊆ S)
    (hK : K = E ∨ K = J) :
    Calc S 16 (mark E 32+(M.table j:ℝ)*unit M.B K) := by
  have he := H.clean.pos
  have hδ := H.div_shift hj
  have h := H.residue hj hw hx
  have h₁ := H.clean.flip (b:=4096) h hδ (by decide) (by decide) (by decide)
  have h₂ := H.clean.flip (b:=10240) h hδ (by decide) (by decide) (by decide)
  have hz := H.unit_mem hK
  have ⟨hz',ht⟩ := H.unit_size hK
  have h₃ := H.clean.flip (b:=6144) (.get hz) hz' le_rfl (by decide) (by decide)
  have h₄ : Calc S 6 (mark E 4096-(M.table j:ℝ)*A.spacing E+unit M.B K) := by
    have hl := abs_le.mp hδ
    have hu := abs_le.mp hz'
    refine h₂.diff h₃ ?_ ?_ ?_ <;> norm_num [mark] <;> linarith
  have hl : (A.r:ℝ) ≤ (M.B:ℝ)^16 := by
    have hh := H.sized.den_le
    unfold Archive.den at hh
    apply le_trans (b:=(M.B:ℝ)) (by exact_mod_cast (show A.r ≤ M.B by omega))
    simpa using H.scale_down 1 (by decide)
  have hm : 16*((M.table j:ℝ)+2)^2 ≤ (A.r:ℝ)*↑(1:ℕ) := by
    rw [Nat.cast_one,mul_one]
    exact_mod_cast H.stores.small j hj
  have hd : (A.r:ℝ)*↑(1:ℕ)*((M.table j:ℝ)*A.spacing E) = (M.table j:ℝ)*mark E 4096 := by
    have hden := H.stores.spacing_eq E
    norm_num [mark,Archive.den] at hden ⊢
    linear_combination (M.table j:ℝ)/16 * hden
  simpa using measured H.clean (j:=1024) (by decide) (by decide) H.low H.high
    (s:=1) (by decide) (by positivity) hm hd h₁ h₄ hz hz'
    (H.probe_bound hl (abs_le.mp hout).2 ht)

end Deck

end ShortGCD.FixedRegister.Pulses
