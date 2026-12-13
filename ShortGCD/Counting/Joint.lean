module

public import ShortGCD.Counting.Cut
public import ShortGCD.Counting.Records

@[expose] public section

/-! # Combining forward histories with backward divisor ranks

Recover the affine rows and numerical values of an arbitrary chosen set
of vertices. One reference history suffices for the forward part.
-/

open Finset
open scoped Classical
open ShortGCD.Modulus.Transfer

namespace ShortGCD.Counting

structure Flags (k : ℕ) where
  root : Vertex k
  anchor : Vertex k
  cut : Finset (Vertex k)
  target : Fin 2
  guide : Guide k

abbrev Metadata (k : ℕ) := Flags k × (Vertex k → Fin 2)

def Flags.equiv (k : ℕ) :
    Flags k ≃ Vertex k × Vertex k × Finset (Vertex k) × Fin 2 × Guide k :=
  ⟨fun a => (a.root, a.anchor, a.cut, a.target, a.guide),
   fun ⟨r, u, S, t, g⟩ => ⟨r, u, S, t, g⟩, fun _ => rfl, fun _ => rfl⟩

noncomputable instance (k : ℕ) : Fintype (Flags k) := Fintype.ofEquiv _ (Flags.equiv k).symm

def flags (k : ℕ) := 2 * (k+2)^2 * 2^(3*(k+2)) * 4^k
abbrev slots (k : ℕ) := k + (k+2+(k+k))
def limit (k Y : ℕ) := 2 * 8^k * Y

lemma slots_eq (k : ℕ) : slots k = 4*k+2 := by unfold slots; omega

lemma card_flags (k : ℕ) : Fintype.card (Metadata k) = flags k := by
  rw [Fintype.card_prod, Fintype.card_congr (Flags.equiv k)]
  simp only [Vertex, Guide, flags, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_finset, Fintype.card_fun]
  rw [mul_comm 3, pow_mul]
  ring

noncomputable def records (k Y : ℕ) :=
  (univ : Finset (Metadata k)) ×ˢ smallTuples (slots k) (limit k Y)

noncomputable def count (k Y : ℕ) :=
  flags k * (smallTuples (slots k) (limit k Y)).card

lemma card_records (k Y : ℕ) : (records k Y).card = count k Y := by
  rw [records, card_product, card_univ, card_flags]; rfl

namespace Graph

variable {k X Y : ℕ} {G : Finset Point}

noncomputable def cost (g : Graph k) (G : Finset Point) (x : Point) (a : Flags k) :=
  (g.term a.anchor).price G x * g.price a.guide x

/-- All flags, including the root, reference and selected set,
can depend on the input. The small gcd condition is automatic
if the output can be computed from the selected set alone. -/
structure Valid (g : Graph k) (G : Finset Point) (Y : ℕ) (x : Point) (a : Flags k) : Prop where
  strict : g.Strict x
  hit : g.val x a.root = a.target.val + 1
  active : a.cut.Nonempty
  small : g.Anchor G x a.anchor a.cut
  recover : ∀ v ∈ a.cut, g.Known a.guide a.root v
  gcd : a.cut.gcd (g.val x) ≤ 2
  cheap : g.cost G x a ≤ Y

noncomputable def cheap (g : Graph k) (G : Finset Point) (Y : ℕ) :=
  G.filter fun x => ∃ a, g.Valid G Y x a

lemma mem_cheap {x : Point} {g : Graph k} :
    x ∈ g.cheap G Y ↔ x ∈ G ∧ ∃ a, g.Valid G Y x a :=
  mem_filter

theorem encoding (g : Graph k) (hG : ∀ x ∈ G, Box X x) (Y : ℕ) :
    Nonempty (Recording (g.cheap G Y) (records k Y)) := by
  have hflags : ∀ x ∈ g.cheap G Y, ∃ a, g.Valid G Y x a := fun x h => (mem_cheap.1 h).2
  choose f hf using hflags
  let a : Point → Flags k := fun x =>
    if h : x ∈ g.cheap G Y then f x h else ⟨0, 0, ∅, 0, ∅, fun _ => 0⟩
  have hv : ∀ x ∈ g.cheap G Y, g.Valid G Y x (a x) := by
    intro x hx
    simpa only [a, hx, ↓reduceDIte] using hf x hx
  have hh := fun v => Expr.encode hG (g.term v) (g.depth v)
  choose enc henc hwt using hh
  let num (x : Point) (t : Flags k) : Labels (slots k) :=
    Fin.append (enc t.anchor x) (g.data t.guide x)
  let code (x : Point) := ((a x, g.bits G (a x).anchor x), num x (a x))
  have hxG : ∀ x ∈ g.cheap G Y, x ∈ G := fun _ hx => (mem_cheap.1 hx).1
  refine ⟨⟨code, fun x => g.condense (a x).cut x, ?_, ?_, ?_⟩⟩
  · intro x hx
    have h := hv x hx
    refine mem_product.2 ⟨mem_univ _, mem_smallTuples_iff.2 ?_⟩
    change weight (num x (a x)) ≤ limit k Y
    dsimp only [num]
    rw [weight_append]
    have hw := hwt (a x).anchor x (hxG x hx) (h.strict _)
    refine (Nat.mul_le_mul_right _ hw).trans ?_
    rw [mul_assoc]
    rw [limit, mul_assoc]
    exact (Nat.mul_le_mul_left (8^k) h.cheap).trans (Nat.le_mul_of_pos_left _ (by decide))
  · intro x hx
    have h := hv x hx
    exact condense_holds h.active (hG _ (hxG _ hx)) h.strict h.gcd
  · intro x hx y hy he
    simp only [code, Prod.mk.injEq] at he
    obtain ⟨⟨h1,hb⟩,h2⟩ := he
    have hx' := hv x hx
    have hy' := hv y hy
    rw [← h1] at hb h2 hy' ⊢
    obtain ⟨hc, hd⟩ := append_inj h2
    have hs := hx'.strict
    have ht := hy'.strict
    have hxG' := hxG x hx
    have hyG' := hxG y hy
    have hu := henc (a x).anchor x hxG' y hyG' (hs _) (ht _) hc
    have hr := hx'.hit.trans hy'.hit.symm
    refine condense_eq (decode_cut hG hxG' hyG' hs ht hx'.small hy'.small hu hb) ?_
    exact fun v h => recover (hG _ hxG') (hG _ hyG') hs ht hr hd (hx'.recover v h)

end Graph
end ShortGCD.Counting
