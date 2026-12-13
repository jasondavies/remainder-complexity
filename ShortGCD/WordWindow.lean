module

public import ShortGCD.WordDivision

@[expose] public section

/-! # Reading the radix digits of a real remainder

A half-shift moves a fractional part away from both endpoints. As B
is even, the shift in the first digit does not disturb subsequent
fractional parts. The extra shifts used to read those parts require
only corrections by B/2.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses.Reader

open Finset Item

def frac (x : ℝ) := x-⌊x⌋₊

def window (x : ℝ) : ℝ :=
  if frac x < 1/4 then frac x+1/2 else
  if 3/4 < frac x then frac x-1/2 else frac x

def place (B : ℕ) (t : ℝ) (j : ℕ) := (B:ℝ)^j*t

def sample (B : ℕ) (t : ℝ) (j : ℕ) := ⌊(B:ℝ)/window (place B t j)⌋₊

def part (B : ℕ) (t : ℝ) (j : ℕ) := ⌊place B (window t) j⌋₊

def digit (B : ℕ) (t : ℝ) (j : ℕ) := ⌊(B:ℝ)*frac (place B (window t) j)⌋₊

variable {B j m n : ℕ} {x y t : ℝ}

theorem frac_bounds (hx : 0 ≤ x) : 0 ≤ frac x ∧ frac x < 1 := by
  unfold frac
  exact ⟨sub_nonneg.mpr (Nat.floor_le hx),by linarith [Nat.lt_floor_add_one x]⟩

theorem inner (hx : 0 ≤ x) : 1/4 ≤ window x ∧ window x ≤ 3/4 := by
  have := frac_bounds hx
  unfold window
  split_ifs <;> constructor <;> linarith

theorem window_pos (hx : 0 ≤ x) : 0 < window x := by linarith [inner hx]

theorem choose_shift (x : ℝ) :
    ∃ c q : ℕ, c ≤ 1 ∧ x+c/2 = (q:ℝ)+window x := by
  unfold window
  split_ifs
  · exact ⟨1,⌊x⌋₊,by decide,by unfold frac; push_cast; ring⟩
  · exact ⟨1,⌊x⌋₊+1,by decide,by unfold frac; push_cast; ring⟩
  · exact ⟨0,⌊x⌋₊,by decide,by unfold frac; push_cast; ring⟩

theorem shifted (hx : 0 ≤ x) (n : ℕ) : frac (x+n) = frac x := by
  simp only [frac,Nat.floor_add_natCast hx,Nat.cast_add]
  ring

theorem place_nonneg (B : ℕ) (ht : 0 ≤ t) (j : ℕ) : 0 ≤ place B t j := by
  unfold place
  positivity

theorem no_carry (he : 2 ∣ B) (ht : 0 ≤ t) (hj : 0 < j) :
    frac (place B (window t) j) = frac (place B t j) := by
  obtain ⟨c,q,_,hc⟩ := choose_shift t
  have h₂ : 2 ∣ B^j := he.trans (dvd_pow_self _ hj.ne')
  have hm : (2:ℝ)*↑(B^j/2:ℕ) = (B:ℝ)^j := by exact_mod_cast Nat.mul_div_cancel' h₂
  have heq : place B (window t) j + ↑(B^j*q) = place B t j + ↑(B^j/2*c) := by
    unfold place
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
    linear_combination -(B:ℝ)^j*hc - (c:ℝ)/2*hm
  rw [← shifted (place_nonneg B (window_pos ht).le j) (B^j*q),heq,
    shifted (place_nonneg B ht j)]

theorem part_zero (B : ℕ) (ht : 0 ≤ t) : part B t 0 = 0 := by
  simp only [part,place,pow_zero,one_mul]
  exact Nat.floor_eq_zero.mpr (by linarith [inner ht])

theorem recurrence (B : ℕ) (ht : 0 ≤ t) (j : ℕ) :
    part B t (j+1) = B*part B t j + digit B t j := by
  have he : place B (window t) (j+1) =
      (B:ℝ)*frac (place B (window t) j) + ↑(B*part B t j) := by
    unfold part frac place
    push_cast
    ring
  have hg := (frac_bounds (place_nonneg B (window_pos ht).le j)).1
  unfold part digit
  rw [he,Nat.floor_add_natCast (by positivity),Nat.add_comm]
  rfl


theorem part_le (B : ℕ) (ht : 0 ≤ t) (j : ℕ) : part B t j ≤ B^j := by
  have hx := window_pos ht
  have hl : window t ≤ 1 := by linarith [inner ht]
  unfold part
  apply Nat.floor_le_of_le
  simp only [place,Nat.cast_pow]
  exact mul_le_of_le_one_right (by positivity) hl

theorem digit_le (B : ℕ) (ht : 0 ≤ t) (j : ℕ) : digit B t j ≤ B :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity)
    (frac_bounds (place_nonneg B (window_pos ht).le j)).2.le)

theorem half_shift (he : 2 ∣ B) (ht : 0 ≤ t) (j : ℕ) :
    let a := ⌊(B:ℝ)*window (place B t j)⌋₊
    let b := digit B t j
    a = b ∨ a = b+B/2 ∨ b = a+B/2 := by
  have hB : (↑(B/2:ℕ):ℝ) = (B:ℝ)/2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast Nat.div_mul_cancel he
  have hw := window_pos ht
  have hn := (frac_bounds (place_nonneg B ht j)).1
  by_cases hj : j = 0
  · subst j
    left
    unfold digit frac place
    rw [pow_zero,one_mul,one_mul,Nat.floor_eq_zero.mpr
      (show window t < 1 by linarith [inner ht])]
    simp
  · simp only [digit,no_carry he ht (Nat.pos_of_ne_zero hj)]
    have hv := window_pos (place_nonneg B ht j)
    have h (x y : ℝ) (hy : 0 ≤ y) (hx : x = y+1/2) :
        ⌊(B:ℝ)*x⌋₊ = ⌊(B:ℝ)*y⌋₊ + B/2 := by
      rw [show (B:ℝ)*x = (B:ℝ)*y+↑(B/2:ℕ) by rw [hx,hB]; ring,
        Nat.floor_add_natCast (by positivity)]
    unfold window at hv ⊢
    split_ifs at hv ⊢
    · exact .inr (.inl (h _ _ hn rfl))
    · exact .inr (.inr (h _ _ hv.le (by ring)))
    · exact .inl rfl

/-- The floor of the reciprocal of an interior point. -/
theorem sample_bounds (B : ℕ) (ht : 0 ≤ t) (j : ℕ) :
    B ≤ sample B t j ∧ sample B t j ≤ 5*B := by
  have hw := inner (place_nonneg B ht j)
  have hw' := window_pos (place_nonneg B ht j)
  constructor
  · apply Nat.le_floor
    exact (le_div_iff₀ hw').mpr (mul_le_of_le_one_right (by positivity) (by linarith))
  · apply Nat.floor_le_of_le
    rw [div_le_iff₀ hw']
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]


theorem reciprocal_bounds (hb : 0 < B) (ht : 0 ≤ t) (j : ℕ) :
    let a := ⌊(B:ℝ)*window (place B t j)⌋₊
    let b := ⌊(B:ℝ)^2/sample B t j⌋₊
    a ≤ b ∧ b ≤ a+1 ∧ a ≤ B := by
  let y := window (place B t j)
  let q := sample B t j
  have hy : 0 < y := window_pos (place_nonneg B ht j)
  have hy' : y ≤ 1 := by unfold y; linarith [inner (place_nonneg B ht j)]
  have hq : (B:ℝ) ≤ q := by exact_mod_cast (sample_bounds B ht j).1
  have hB : (0:ℝ) < B := by positivity
  have hp : (0:ℝ) < q := hB.trans_le hq
  have hl : (q:ℝ)*y ≤ B :=
    (le_div_iff₀ hy).mp (Nat.floor_le (by positivity : 0 ≤ (B:ℝ)/y))
  have hu : (B:ℝ) < (q+1:ℝ)*y := (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one _)
  have hs := mul_le_of_le_one_right hB.le hy'
  have h₁ : (B:ℝ)*y ≤ (B:ℝ)^2/q := by
    rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hl hB.le]
  have h₂ : (B:ℝ)^2/q < B*y+1 := by
    rw [div_lt_iff₀ hp]
    linarith [mul_lt_mul_of_pos_left hu hB]
  exact ⟨Nat.floor_mono h₁,(Nat.floor_mono h₂.le).trans (by
    rw [Nat.floor_add_one (by positivity)]),Nat.floor_le_of_le hs⟩


variable {M : Device} {D : ℕ} {U : Finset Item} {w h : ℝ}

theorem recover (F : Fast M D) (he : 2 ∣ M.B) (ht : 0 ≤ t) (j : ℕ)
    (h : M.Reach U 0 (word ⌊(M.B:ℝ)^2/sample M.B t j⌋₊)) :
    M.Reach U 2 (word (digit M.B t j)) := by
  obtain ⟨h₁,h₂,h₃⟩ := reciprocal_bounds F.B_pos ht j
  let a := ⌊(M.B:ℝ)*window (place M.B t j)⌋₊
  let b := ⌊(M.B:ℝ)^2/sample M.B t j⌋₊
  have ha : M.Reach U 1 (word a) := by
    rcases (show a ≤ b from h₁).eq_or_lt with hab|hab
    · rw [hab]
      exact h.depth (by decide)
    have hle : b ≤ a+1 := h₂
    rw [show a = b-1 by omega]
    exact h.subN (F.load (by simp [constants])) (by omega)
      ((by omega : b-1 ≤ a).trans (h₃.trans F.room_sq))
  have hd := (digit_le M.B ht j).trans F.room_sq
  have hhalf : M.Reach U 1 (word (M.B/2:ℕ)) := F.load (by simp [constants])
  rcases half_shift he ht j with heq|heq|heq
  · rw [← heq]
    exact ha.depth (by decide)
  · have eq : a-M.B/2 = digit M.B t j ∧ M.B/2 ≤ a := by
      change a = _ at heq
      omega
    exact eq.1 ▸ ha.subN hhalf eq.2 (eq.1.symm ▸ hd)
  · rw [heq] at hd ⊢
    exact ha.addN hhalf hd

def digit_cost (n : ℕ) := 12*(n+1)+2

theorem read_digit (F : Fast M D) (hb : D^n = M.B) (he : 2 ∣ M.B)
    (ht : 0 ≤ t) (j : ℕ) :
    M.Flow 16384 {word (sample M.B t j)} (digit_cost n) {word (digit M.B t j)} := by
  obtain ⟨hl,hu⟩ := sample_bounds M.B ht j
  refine (reciprocal F hb hl hu).trans (Device.bulk ?_ ?_)
  · simp
  · intro z hz
    rw [mem_singleton.mp hz]
    exact recover F he ht j (.mem (by simp))

def samples (B : ℕ) (t : ℝ) : Finset Item :=
  (range 128).image fun j => word (sample B t j)

def decoded (B : ℕ) (t : ℝ) : Finset Item :=
  (range 128).image fun j => word (digit B t j)

theorem decode (F : Fast M D) (hb : D^n = M.B) (he : 2 ∣ M.B)
    (ht : 0 ≤ t) :
    M.Flow (16384+128+128) (samples M.B t) (128*digit_cost n) (decoded M.B t) := by
  have hs : #(samples M.B t) ≤ 128 := card_image_le.trans (by simp)
  have hd : #(decoded M.B t) ≤ 128 := card_image_le.trans (by simp)
  refine (Device.collect hs hd ?_).pad (by omega) (Nat.mul_le_mul_right _ hd)
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact (read_digit F hb he ht j).start (singleton_subset_iff.mpr (mem_image_of_mem _ hj))


def input (B : ℕ) (t w h : ℝ) := samples B t ∪ {raw w, raw h}

def time (n : ℕ) := 128*digit_cost n+258

structure Tape (M : Device) (t w h : ℝ) : Prop where
  pos : 0 < w
  frac : 0 ≤ t
  center : 0 ≤ h
  room : h ≤ M.Z
  scale : M.Z = (M.B:ℝ)^128*w

namespace Tape
variable (H : Tape M t w h) (F : Fast M D)
include H F

theorem capacity {j : ℕ} (hj : j ≤ 128) :
    (part M.B t j:ℝ)*w ≤ M.Z := by
  have hp := H.pos
  rw [H.scale]
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact_mod_cast (part_le M.B H.frac j).trans (Nat.pow_le_pow_right F.B_pos hj)

theorem tiny : 2*(M.B:ℝ)^16*|w| ≤ M.Z := by
  have hp := H.pos
  rw [abs_of_pos hp,H.scale]
  have h₁ : (2:ℝ) ≤ M.B := by
    exact_mod_cast (le_trans (by decide : 2 ≤ 16) (F.large.trans
      (by simpa using F.power (j:=1) (by decide))))
  exact mul_le_mul_of_nonneg_right (by
    calc
      _ ≤ (M.B:ℝ)*M.B^16 := by gcongr
      _ = (M.B:ℝ)^17 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)) hp.le

theorem valid : M.Valid (input M.B t w h) := by
  have hp := H.pos
  have hlarge : 5 ≤ M.B := le_trans (by decide : 5 ≤ 16) (F.large.trans
    (by simpa using F.power (j:=1) (by decide)))
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    simp only [Device.Fits,Nat.abs_cast]
    exact_mod_cast (sample_bounds M.B H.frac j).2.trans
      ((Nat.mul_le_mul_right M.B hlarge).trans (sq _).symm.le)
  · simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp only [Device.Fits,abs_of_pos hp,H.scale]
      exact le_mul_of_one_le_left hp.le (one_le_pow₀ (by exact_mod_cast F.B_pos))
    · simp only [Device.Fits,abs_of_nonneg H.center,H.room]

theorem accumulate {j : ℕ} (hj : j ≤ 128) :
    M.Reach (decoded M.B t ∪ {raw w,raw h}) (1+2*j) (raw (part M.B t j*w)) := by
  have hw : M.Reach (decoded M.B t ∪ {raw w,raw h}) 0 (raw w) := .mem (by simp)
  have hp := H.pos
  have hz : 0 ≤ M.Z := H.center.trans H.room
  induction j with
  | zero =>
    rw [part_zero _ H.frac,Nat.cast_zero,zero_mul]
    simpa using hw.subR hw (by simpa using hz)
  | succ j ih =>
    have hc := H.capacity F hj
    rw [recurrence _ H.frac,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc] at hc ⊢
    have h₁ : 0 ≤ (M.B:ℝ)*(part M.B t j*w) := by positivity
    have h₂ : 0 ≤ (digit M.B t j:ℝ)*w := by positivity
    have h₃ := (ih (by omega)).timesB (by rw [abs_of_nonneg h₁]; linarith)
    have h₄ : M.Reach (decoded M.B t ∪ {raw w,raw h}) 0 (word (digit M.B t j)) :=
      .mem (mem_union_left _ (mem_image_of_mem (fun j => word (digit M.B t j))
        (mem_range.mpr (by omega))))
    have h₅ := h₄.mulR hw (H.tiny F) (by rw [abs_of_nonneg h₂]; linarith)
    rw [show 1+2*(j+1) = 1+2*j+1+1 by omega]
    exact h₃.addR (h₅.depth (by omega)) (by rwa [abs_of_nonneg (by positivity)])

set_option exponentiation.threshold 512 in
theorem read (hb : D^n = M.B) (he : 2 ∣ M.B) :
    M.Flow (2^450) (input M.B t w h) (time n) {raw (part M.B t 128*w-h)} := by
  have hpair : #({raw w,raw h} : Finset Item) ≤ 2 := by simpa using card_insert_le (raw w) {raw h}
  have h₁ := (decode F hb he H.frac).retain {raw w,raw h}
  refine (h₁.width (v:=2^450) (by omega)).trans (Device.bulk (by
    rw [card_singleton,one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)) ?_)
  intro z hz
  rw [mem_singleton.mp hz]
  apply (H.accumulate F (j:=128) le_rfl).subR (.mem (by simp))
  have hw := H.pos
  have hh : 0 ≤ (part M.B t 128:ℝ)*w := by positivity
  exact abs_sub_le_iff.mpr ⟨by linarith [H.center,H.capacity F (j:=128) le_rfl],
    by linarith [H.room]⟩

end Tape

end ShortGCD.FixedRegister.Pulses.Reader
