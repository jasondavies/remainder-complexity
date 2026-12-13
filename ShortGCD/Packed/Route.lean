module

public import ShortGCD.WordMachine

@[expose] public section

/-! # Discarding the width bound on physical remainder paths

A path still has to justify every quotient and every sign. Previous
entries may be retained at no cost, independently of the number of
indices already available.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

def Route (S : Finset ℝ) (n : ℕ) (T : Finset ℝ) := ∃ w, FixedRegister.Path w S n T

variable {S T U V : Finset ℝ} {w n m : ℕ} {x : ℝ}

theorem route (h : FixedRegister.Path w S n T) : Route S n T := ⟨_,h⟩

namespace Route

theorem drop (h : T ⊆ S) : Route S 0 T := ⟨0,.drop h⟩

theorem refl (S : Finset ℝ) : Route S 0 S := drop (Subset.refl _)

theorem trans (h : Route S n T) (k : Route T m U) : Route S (n+m) U := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨max a b,(ha.width (le_max_left ..)).trans (hb.width (le_max_right ..))⟩

theorem cost (h : Route S n T) (hle : n ≤ m) : Route S m T := by
  obtain ⟨w,h⟩ := h
  exact route (h.cost hle)

theorem keep (h : Route S n T) (U : Finset ℝ) : Route (S ∪ U) n (T ∪ U) := by
  obtain ⟨_,h⟩ := h
  exact route (h.retain _)

theorem start (h : Route T n U) (hs : T ⊆ S) : Route S n U := by
  obtain ⟨_,h⟩ := h
  exact route (h.start hs)

theorem finish (h : Route S n T) (hu : U ⊆ T) : Route S n U := by
  obtain ⟨_,h⟩ := h
  exact route (h.finish hu)

theorem retain (h : Route S n T) (hs : U ⊆ S) : Route S n (T ∪ U) :=
  (h.keep U).start (union_subset (Subset.refl _) hs)

theorem retain_all (h : Route S n T) : Route S n (T ∪ S) := h.retain (Subset.refl _)

theorem pair (h : Route S n T) (k : Route S m U) : Route S (n+m) (T ∪ U) :=
  h.retain_all.trans (by simpa only [union_comm _ T] using k.keep T)

theorem emit (h : Calc S n x) : Route S n (insert x S) :=
  route (h.emit (w:=#S+n+2) le_rfl)

theorem get (h : Calc S n x) : Route S n {x} :=
  (emit h).finish (by simp)

theorem collect {α : Type} {s : Finset α} {f : α → Finset ℝ}
    (h : ∀ a ∈ s, Route S n (f a)) :
    Route S (#s*n) (s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact drop (empty_subset _)
  | @insert a s ha ih =>
    rw [biUnion_insert,card_insert_of_notMem ha,Nat.succ_mul,add_comm]
    exact (h a (mem_insert_self ..)).pair (ih fun b hb => h _ (mem_insert_of_mem hb))

theorem gather (h : ∀ x ∈ T, Route S n {x}) : Route S (#T*n) T := by
  simpa using collect (f:=fun x => {x}) h

theorem cast_rem {a b : ℕ} (ha : (a:ℝ) ∈ S) (hb : (b:ℝ) ∈ S) (hp : 0 < b) :
    Route S 1 (insert (↑(a%b)) S) :=
  route (FixedRegister.Path.cast_rem (Nat.lt_succ_self _) ha hb hp)

end Route

end ShortGCD.Packed
