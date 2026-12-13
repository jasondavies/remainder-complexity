module

public import ShortGCD.Deterministic.Computed
public import ShortGCD.Deterministic.Digit

@[expose] public section

/-! # Fixed arrays of synchronized signals -/

noncomputable section

namespace ShortGCD.Deterministic.Words

variable {X Y : Type} {A : Encoding X} {p : X → Stage} {d i j : ℕ} {f : X → ℝ}

theorem Raw.advanced (h : R A p i f) : R A (fun x => (p x).advance i) 0 f := h
theorem Word.advanced (h : W A p i f) : W A (fun x => (p x).advance i) 0 f := h

theorem Shelf.change {q : X → Stage} (h : Shelf A p i) (he : ∀ x, (p x).advance i = q x) :
    Shelf A q 0 := funext he ▸ h.advanced

theorem Raw.change {q : X → Stage} (h : R A p i f) (he : ∀ x, (p x).advance i = q x) :
    R A q 0 f := funext he ▸ h.advanced

theorem Word.change {q : X → Stage} (h : W A p i f) (he : ∀ x, (p x).advance i = q x) :
    W A q 0 f := funext he ▸ h.advanced

theorem Word.sized (h : W A p i f) (x : X) : |f x| ≤ ((p x).P.B:ℝ)^2 := h.fits x

theorem Raw.sized (h : R A p i f) (x : X) : |f x| ≤ (p x).Z := h.fits x

theorem Word.zero (H : Power A p d) (i : ℕ) (hi : i ≤ d) : W A p i (fun _ => 0) :=
  (H.digit i hi 0 (by decide)).congr fun _ => Nat.cast_zero

theorem Word.one (H : Power A p d) (i : ℕ) (hi : i ≤ d) : W A p i (fun _ => 1) :=
  (H.digit i hi 1 (by decide)).congr fun _ => Nat.cast_one

theorem Word.asNat {n : X → ℕ} (h : W A p i f) (he : ∀ x, f x = n x) : N A p i n :=
  h.congr he

theorem Raw.asNat {n : X → ℕ} (h : R A p i f) (he : ∀ x, f x = n x) : Data A p i n :=
  h.congr he

theorem Package.word_limit (P : Package) : (P.B:ℝ) ≤ (P.B:ℝ)^2 := by exact_mod_cast P.square
theorem Package.word_radix (P : Package) : (P.D:ℝ) ≤ (P.B:ℝ)^2 := by
  exact_mod_cast P.dle.trans P.square
theorem Package.word_one (P : Package) : 1 ≤ (P.B:ℝ)^2 := P.realB.trans P.word_limit
theorem Package.realD (P : Package) : 1 < (P.D:ℝ) := lt_of_lt_of_le (by norm_num) P.real_large
theorem Package.word_raw (P : Package) : 1 ≤ 2*(P.B:ℝ)^16 :=
  (one_le_pow₀ P.realB (n:=16)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem raw_fits {s : Stage} {x : ℝ} (h : 2*(s.P.B:ℝ)^16*|x| ≤ s.Z) : |x| ≤ s.Z :=
  (le_mul_of_one_le_left (abs_nonneg _) s.P.word_raw).trans h

variable {I J : Type} [Finite I] [Finite J]

def tray (p : X → Stage) (r : I → X → ℝ) (w : J → X → ℝ) : Encoding X :=
  (shelf p 0).pair ((Encoding.vector (fun i => rawStore (sites p 0) (r i))).pair
    (Encoding.vector (fun j => wordStore (sites p 0) (w j))))

variable {s : Y → Stage} {r : I → Y → ℝ} {w : J → Y → ℝ} {q : X → Y}

theorem tray_maps (h : Shelf A (fun x => s (q x)) 0)
    (hr : ∀ i, R A (fun x => s (q x)) 0 (fun x => r i (q x)))
    (hw : ∀ j, W A (fun x => s (q x)) 0 (fun x => w j (q x))) :
    Maps A (tray s r w) q :=
  Maps.both h.maps (.both (.vector (fun i => Raw.maps (hr i)))
    (.vector (fun j => Word.maps (hw j))))

theorem tray_shelf (h : Maps A (tray s r w) q) : Shelf A (fun x => s (q x)) 0 :=
  (Shelf.input s 0).comp ((Maps.left _ _).comp h)

theorem tray_raw (h : Maps A (tray s r w) q) (i : I)
    (hi : ∀ x, |r i (q x)| ≤ (s (q x)).Z) :
    R A (fun x => s (q x)) 0 (fun x => r i (q x)) := by
  refine ⟨hi,?_⟩
  have hm := ((Maps.component (fun i => rawStore (sites s 0) (r i)) i).comp
    (.left _ _)).comp ((Maps.right _ _).comp h)
  exact hm .data ()

theorem tray_word (h : Maps A (tray s r w) q) (j : J)
    (hj : ∀ x, |w j (q x)| ≤ ((s (q x)).P.B:ℝ)^2) :
    W A (fun x => s (q x)) 0 (fun x => w j (q x)) := by
  refine ⟨hj,fun b => ?_⟩
  have hm := ((Maps.component (fun j => wordStore (sites s 0) (w j)) j).comp
    (.right _ _)).comp ((Maps.right _ _).comp h)
  exact hm .data b

theorem tray_power (h : Maps A (tray s r w) q) (d : ℕ) (ht : ∀ x, d ≤ (s (q x)).ticks) :
    Power A (fun x => s (q x)) d := ⟨tray_shelf h,ht⟩

end ShortGCD.Deterministic.Words
