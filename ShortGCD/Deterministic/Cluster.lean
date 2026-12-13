module

public import ShortGCD.Deterministic.Determinant

@[expose] public section

/-! # The finite cluster

Ordering the three residues gives two strictly positive shifts.
Both are tiny relative to the center, and even the smaller one
has a quantitative lower bound.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {e : ℕ → ℕ} {k h N i j l a b c u v x y z T : ℕ}

lemma order_three (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ x y z, x < y ∧ y < z ∧
      ∀ t, (t = x ∨ t = y ∨ t = z) ↔ (t = a ∨ t = b ∨ t = c) := by
  rcases lt_or_gt_of_ne hab with h|h
  · by_cases h₁ : b < c
    · exact ⟨a,b,c,h,h₁,fun _ => Iff.rfl⟩
    by_cases h₂ : a < c
    · exact ⟨a,c,b,h₂,by omega,fun _ => by tauto⟩
    exact ⟨c,a,b,by omega,h,fun _ => by tauto⟩
  · by_cases h₁ : a < c
    · exact ⟨b,a,c,h,h₁,fun _ => by tauto⟩
    by_cases h₂ : b < c
    · exact ⟨b,c,a,h₂,by omega,fun _ => by tauto⟩
    exact ⟨c,b,a,by omega,h,fun _ => by tauto⟩

lemma ordered_shifts (hu : 0 < u)
    (hab : Apart u (T*a) (T*b)) (hbc : Apart u (T*b) (T*c))
    (hac : Apart u (T*a) (T*c)) :
    ∃ C x y, y < x ∧ u ≤ T*y ∧
      ∀ t, (t = C ∨ t = C+y ∨ t = C+x) ↔ (t = a ∨ t = b ∨ t = c) := by
  unfold Apart at *
  obtain ⟨C,Y,X,h₁,h₂,hp⟩ := order_three
    (show a ≠ b by rintro rfl; omega) (show b ≠ c by rintro rfl; omega)
    (show a ≠ c by rintro rfl; omega)
  have hs : T*C+u ≤ T*Y := by
    have hl := Nat.mul_le_mul_left T h₁.le
    have hC := (hp C).mp (.inl rfl)
    have hY := (hp Y).mp (.inr (.inl rfl))
    rcases hC with rfl|rfl|rfl <;> rcases hY with rfl|rfl|rfl <;> omega
  have he : C + (Y-C) = Y := Nat.add_sub_of_le h₁.le
  have he' : C + (X-C) = X := Nat.add_sub_of_le (by omega)
  refine ⟨C,X-C,Y-C,by omega,?_,fun t => by rw [he,he']; exact hp t⟩
  have ht := congrArg (T * ·) he
  rw [mul_add] at ht
  omega

lemma gcd_shifts {C : ℕ} (hp : ∀ t,
    (t = C ∨ t = C+y ∨ t = C+x) ↔ (t = a ∨ t = b ∨ t = c)) :
    ((Nat.gcd x y:ℕ):ℤ) ∣ (b:ℤ)-a ∧ ((Nat.gcd x y:ℕ):ℤ) ∣ (c:ℤ)-a := by
  have hd (t : ℕ) (ht : t = a ∨ t = b ∨ t = c) : ((Nat.gcd x y:ℕ):ℤ) ∣ (t:ℤ)-C := by
    rcases (hp t).mpr ht with rfl|rfl|rfl
    · simp
    · rw [Nat.cast_add,add_sub_cancel_left]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)
    · rw [Nat.cast_add,add_sub_cancel_left]
      exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)
  have ha := hd a (.inl rfl)
  constructor
  · simpa using dvd_sub (hd b (.inr (.inl rfl))) ha
  · simpa using dvd_sub (hd c (.inr (.inr rfl))) ha

/-- The available values are `C`, `C+x` and `C+y`, each one a single
reduction of a Euclidean value by the same divisor. -/
structure Cluster (e : ℕ → ℕ) (k h C x y : ℕ) : Prop where
  center : ∃ i ≤ width k, residue e h i = C
  plusX : ∃ i ≤ width k, residue e h i = C+x
  plusY : ∃ i ≤ width k, residue e h i = C+y
  ordered : y < x
  high : front e h 2 ≤ 2^(4*k)*C
  tiny : boxes k * x < front e h 2
  lower : front e h 2 ≤ 2^width k * y
  bound : Nat.gcd x y ≤ 2^(1+k*(width k+1)) * Nat.gcd (e 0) (e 1)

local notation "V" => front e h 1
local notation "U" => front e h 2
local notation "r" => residue e h

namespace Slice

variable (s : Slice e N k h)
include s

lemma far_coeff (hf : Far k i j) (hj : Within k j)
    (ha : Basis e h i a) (hb : Basis e h j b) :
    2*2^precision k i * a < b := by
  have ht := s.basis_jump ha hb (hj.le s.large) (n:=precision k i+2) hf
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ?_ ha.pos) ht
  rw [← pow_succ']
  exact exp_lt (Nat.lt_succ_self _)

lemma far_space (hf : Far k i j) (hj : Within k j)
    (ha : Basis e h i a) (hb : Basis e h j b) :
    a < b ∧ Apart U (2^precision k j * r i) (2^precision k j * r j) ∧
      Apart U (2^width k * r i) (2^width k * r j) := by
  have hl : a < b := (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt
    (s.far_coeff hf hj ha hb)
  have ht := s.residue_separation hj (s.b_bound hb (hj.le s.large)) hl
  rw [← ha.eq,← hb.eq] at ht
  refine ⟨hl,ht,?_⟩
  have hd := ht.absolute
  have he := hd.trans (Nat.mul_le_mul_right _ (exp_le ((precision_le k j).trans hj)))
  have heq : (2^width k * r j:ℕ) - ((2^width k*r i:ℕ):ℤ) =
      ((2^width k:ℕ):ℤ)*((r j:ℤ)-r i) := by push_cast; ring
  have hn := congrArg Int.natAbs heq
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hn
  unfold Apart
  omega

lemma cluster : ∃ C x y, Cluster e k h C x y := by
  obtain ⟨i,j,l,hij,hjl,hl,h₁,h₂,h₃,h₄,h₅⟩ := s.three
  have hil : Far k i l := le_trans hij hjl.lt.le
  have hi := (hl.mono hil.lt.le).le s.large
  have hj := (hl.mono hjl.lt.le).le s.large
  obtain ⟨a,ha⟩ := s.basis hi
  obtain ⟨b,hb⟩ := s.basis hj
  obtain ⟨c,hc⟩ := s.basis (hl.le s.large)
  obtain ⟨hab,ht,h₆⟩ := s.far_space hij (hl.mono hjl.lt.le) ha hb
  have h₇ := (s.far_space hjl hl hb hc).2.2
  have h₈ := (s.far_space hil hl ha hc).2.2
  obtain ⟨C,x,y,hxy,hy,hp⟩ := ordered_shifts s.upos h₆ h₇ h₈
  have hh (t : ℕ) (ht' : t = C ∨ t = C+y ∨ t = C+x) :
      (∃ u ≤ width k, r u = t) ∧ U ≤ 2^(4*k)*t ∧
      bucket (boxes k) U t = bucket (boxes k) U (r j) := by
    rcases (hp t).mp ht' with rfl|rfl|rfl
    · exact ⟨⟨i,hi,rfl⟩,h₁,h₄⟩
    · exact ⟨⟨j,hj,rfl⟩,h₂,rfl⟩
    · exact ⟨⟨l,hl.le s.large,rfl⟩,h₃,h₅.symm⟩
  obtain ⟨hC,hC',hB⟩ := hh _ (.inl rfl)
  obtain ⟨hX,_,hB'⟩ := hh _ (.inr (.inr rfl))
  refine ⟨C,x,y,hC,hX,(hh _ (.inr (.inl rfl))).1,hxy,hC',?_,hy,?_⟩
  · have hg := bucket_close s.upos (hB'.trans hB.symm)
    rw [mul_add] at hg
    omega
  · obtain ⟨hda,hdb⟩ := gcd_shifts hp
    have hdet := gcd_residues s.upos hab (s.far_coeff hjl hl hb hc).le
      (by positivity) ha.eq hb.eq hc.eq ht hda hdb
    have hge : Nat.gcd V U = Nat.gcd (e 0) (e 1) :=
      s.seg.gcd (h+1) (by have := s.after; omega)
    rw [hge] at hdet
    refine hdet.trans (Nat.mul_le_mul_right _ ?_)
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ ((s.b_bound hc (hl.le s.large)).trans
      (exp_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hl.le s.large)))))

end Slice

end ShortGCD.Deterministic.Initialization
