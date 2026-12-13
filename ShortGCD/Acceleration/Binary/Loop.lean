module

public import ShortGCD.Acceleration.Binary.Values

@[expose] public section

/-! # Iteration on a fixed family of registers

The number of iterations and the uniform per-iteration cost have
singly exponential bounds, so their product does as well.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open scoped Classical

variable {X Y : Type} {F : Domain X} {G : Domain Y} {u : Y → X}
  {f g n : X → ℕ} {p q : X → Prop}

abbrev Active (n : X → ℕ) := {z : X × ℕ // z.2 < n z.1}

theorem Fast.loop (A : Encoding (X × ℕ)) (hn : Bound F.level n)
    (hv : Read A (fun z => F.level z.1))
    (ht : Test A (fun z => n z.1 ≤ z.2))
    (hi : Fast F (A.pull fun x => (x,0)))
    (hs : Fast (X:=Active n)
      ⟨A.pull Subtype.val,fun z => F.level z.val.1,hv.pull Subtype.val⟩
      (A.pull fun z => (z.val.1,z.val.2+1))) :
    Fast F (A.pull fun x => (x,n x)) := by
  obtain ⟨m,t,et,hm⟩ := hi
  obtain ⟨b,l,⟨C,hC⟩,hb⟩ := hs
  obtain ⟨q,hq,hq'⟩ := ht.realize
  let L (x : X) := 2^(C*(F.level x+1))
  refine ⟨m.seq (b.loop q hq),_,et.add (hn.mul ((Bound.scale _ C).add (.const _ 1))),
    fun x => (hm x).seq ?_⟩
  have aux (j i : ℕ) (he : n x = i+j) :
      (b.loop q hq).Runs (A.store (x,i)) (j*(L x+1)) (A.store (x,n x)) := by
    induction j generalizing i with
    | zero =>
      have hh : n x = i := he
      exact .stop ((hq' _).mpr hh.le) (by rw [hh]; rfl)
    | succ j ih =>
      have hl : i < n x := by omega
      let z : Active n := ⟨(x,i),hl⟩
      have hstep : b.Runs (A.store (x,i)) (L x) (A.store (x,i+1)) :=
        (hb z).mono (hC z)
      rw [Nat.succ_mul,add_comm]
      exact Routine.Done.loop hq hstep (mt (hq' _).mp (not_le.mpr hl)) (ih (i+1) (by omega))
  exact aux (n x) 0 (by omega)

/-- The loop index and the entire initial input are available to each
iteration. Only the values covered by the induction hypothesis must
be passed from one iteration to the next. -/
theorem Calc.iterate {I : Type} [Finite I] (hn : Short F n) (a : I → X → ℕ → ℕ)
    (hi : ∀ j, Calc F (fun x => a j x 0))
    (hs : ∀ {Y : Type} {G : Domain Y} {u : Y → X} {i : Y → ℕ},
      Refines G F u → Short G i → (∀ y, i y < n (u y)) →
      (∀ j, Calc G (fun y => a j (u y) (i y))) →
        ∀ j, Calc G (fun y => a j (u y) (i y+1))) (j : I) :
    Calc F (fun x => a j x (n x)) := by
  let B := F.input.pair (.num n)
  let A := ((B.pull (Prod.fst : X × ℕ → X)).pair (.num Prod.snd)).pair
    (.tuple fun j (z : X × ℕ) => a j z.1 z.2)
  have hb : Maps A B Prod.fst :=
    (Maps.pull B _).comp ((Maps.left _ _).comp (.left _ _))
  have hc : Read A Prod.snd :=
    (Read.input _).comp ((Maps.right _ _).comp (.left _ _))
  have hx := (Maps.left _ _).comp hb
  have hv : Read A (fun z => F.level z.1) := F.visible.comp hx
  have hl : Read A (fun z => n z.1) := (Read.input _).comp ((Maps.right _ _).comp hb)
  have h := Fast.loop A hn.bound hv (hl.le hc)
  have h₀ : Fast F (A.pull fun x => (x,0)) :=
    (((Fast.self F).pair hn.runs).pair (Calc.const F 0)).pair (Fast.tuple hi)
  let G : Domain (Active n) := ⟨A.pull Subtype.val,fun z => F.level z.val.1,hv.pull _⟩
  let u : Active n → X := fun z => z.val.1
  let i : Active n → ℕ := fun z => z.val.2
  have hu : Refines G F u := ⟨hx.comp (.pull A _),fun _ => rfl⟩
  have h' : Maps G.input B u := hb.comp (.pull A _)
  have hI : Short G i := ⟨.get (hc.pull _),(hn.pull hu).bound.of_le fun z => z.property.le⟩
  have ha (k : I) : Calc G (fun z => a k (u z) (i z)) :=
    .get (((Maps.right _ _).comp (Maps.pull A Subtype.val)) k)
  have hstep := hs hu hI (fun z => z.property) ha
  have ht : Fast G (A.pull fun z => (u z,i z+1)) :=
    ((Fast.of_maps (A:=B.pull u) h').pair (hI.plus 1).runs).pair (Fast.tuple hstep)
  have hout := h h₀ ht
  exact hout.after (.num (((Maps.right _ _).comp (Maps.pull A _)) j))

theorem Calc.fold (hn : Short F n) (a : X → ℕ → ℕ)
    (hi : Calc F (fun x => a x 0))
    (hs : ∀ {Y : Type} {G : Domain Y} {u : Y → X} {i : Y → ℕ},
      Refines G F u → Short G i → (∀ y, i y < n (u y)) →
      Calc G (fun y => a (u y) (i y)) → Calc G (fun y => a (u y) (i y+1))) :
    Calc F (fun x => a x (n x)) :=
  iterate hn (fun _ : Unit => a) (fun _ => hi) (fun h i l a _ => hs h i l (a ())) ()

theorem Calc.shift (h : Calc F f) (k : Short F n) : Calc F (fun x => 2^n x*f x) := by
  apply fold k (fun x i => 2^i*f x) (by simpa using h)
  intro Y G u i _ _ _ ha
  exact (ha.add ha).congr fun y => by rw [pow_succ]; ring

theorem Short.scale (F : Domain X) (C : ℕ) : Short F (fun x => 2^(C*(F.level x+1))) := by
  have h := (Calc.const F 1).shift (((level F).plus 1).times C)
  exact ⟨h.congr fun _ => Nat.mul_one _,.scale _ C⟩

end ShortGCD.Acceleration.Binary
