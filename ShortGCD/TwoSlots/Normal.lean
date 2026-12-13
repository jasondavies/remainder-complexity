module

public import ShortGCD.Hierarchy.Trace

@[expose] public section

/-! # Exact two-register paths for arbitrary targets

Any subset of the two inputs may be reloaded for free. Deletions,
zero outputs and steps keeping just the result are all allowed.
-/

namespace ShortGCD.TwoSlots

open Hierarchy Finset

inductive Route (a b : ℕ) (F : Finset ℕ) : ℕ → ℕ → ℕ → Prop
  | start {k} : Route a b F k a b
  | next {k x y u} : Route a b F k x y → 0 < x%y →
      u ∈ insert x (insert y F) → Route a b F (k+1) u (x%y)

variable {a b i k u x y z : ℕ} {P Q F : Finset ℕ}

lemma Route.mono (h : Route a b F i x y) (hi : i ≤ k) : Route a b F k x y := by
  induction h generalizing k with
  | start => exact .start
  | next _ he hu ih =>
    cases k with
    | zero => omega
    | succ k => exact .next (ih (by omega)) he hu

lemma Route.order (h : Route a b F i x y) (ha : b < a) (hb : 0 < b)
    (hf : F ⊆ {a,b}) : 0 < y ∧ y ≤ b ∧ y < x ∧ x ≤ a := by
  induction h with
  | start => exact ⟨hb,le_rfl,ha,le_rfl⟩
  | @next k x y u _ he hu ih =>
    have ht := Nat.mod_lt x ih.1
    rcases mem_insert.mp hu with rfl|hu
    · omega
    rcases mem_insert.mp hu with rfl|hu
    · omega
    have hu' := hf hu
    simp only [mem_insert,mem_singleton] at hu'
    omega

private lemma pair (x y : ℕ) : #({x,y} : Finset ℕ) ≤ 2 :=
  (card_insert_le ..).trans (by simp)

/-- A free read after the call suffices if the partner is a protected input. -/
theorem Route.realize (h : Route a b F k x y) (ha : b < a) (hb : 0 < b)
    (hf : F ⊆ {a,b}) : ∃ i ≤ k, Trace remGate F 2 {a,b} i {x,y} := by
  induction h with
  | start => exact ⟨0,Nat.zero_le _,.start _ (pair ..)⟩
  | @next k x y u h he hu ih =>
    obtain ⟨i,hi,ht⟩ := ih
    have hg : remGate x y (x%y) := ⟨(h.order ha hb hf).1,rfl⟩
    refine ⟨i+1,Nat.succ_le_succ hi,?_⟩
    by_cases huv : u = x ∨ u = y
    · exact ht.step (by simp) (by simp) hg (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz ⊢
        rcases hz with rfl|rfl
        · exact Or.inr huv
        · exact Or.inl rfl) (pair ..)
    · have hs : Trace remGate F 2 {a,b} (i+1) {x%y} :=
        ht.step (by simp) (by simp) hg (by simp) (by simp)
      have hmem : u ∈ F := by simp only [mem_insert] at hu; tauto
      exact hs.read hmem Subset.rfl (pair ..)

private def Ready (a b : ℕ) (F : Finset ℕ) (k : ℕ) (P : Finset ℕ) :=
  (∀ z ∈ P, 0 < z → z < b → ∃ u, Route a b F k u z) ∧
  ∀ x ∈ P, ∀ y ∈ P, 0 < y → y < x → Route a b F k x y

private lemma Ready.weaken (h : Ready a b F i P) (hi : i ≤ k)
    (hs : ∀ u ∈ Q, 0 < u → u ∈ P) : Ready a b F k Q := by
  constructor
  · intro z hz hl hu
    obtain ⟨u,hr⟩ := h.1 _ (hs _ hz hl) hl hu
    exact ⟨u,hr.mono hi⟩
  · intro x hx y hy hp ho
    exact (h.2 x (hs _ hx (by omega)) y (hs _ hy hp) hp ho).mono hi

private lemma Ready.step (ha : b < a) (hb : 0 < b) (hf : F ⊆ {a,b})
    (h : Ready a b F k (P ∪ F)) (hp : #P ≤ 2)
    (hx : x ∈ P) (hy : y ∈ P) (hpos : 0 < y) :
    Ready a b F (k+1) (insert (x%y) (P ∪ F)) := by
  by_cases hxy : x > y
  · have hr := h.2 x (by simp [hx]) y (by simp [hy]) hpos hxy
    have hh := hr.order ha hb hf
    have hlt := Nat.mod_lt x hpos
    have eq : ({x,y} : Finset ℕ) = P := by
      apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      simpa [hxy.ne'] using hp
    subst P
    have hlo : ∀ u ∈ ({x,y} : Finset ℕ) ∪ F, x%y < u := by
      intro u hu
      rcases mem_union.mp hu with hu|hu
      · simp only [mem_insert,mem_singleton] at hu; omega
      have := hf hu
      simp only [mem_insert,mem_singleton] at this
      omega
    constructor
    · intro z hz hl hu
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨x,hr.next hl (by simp)⟩
      obtain ⟨u,hr⟩ := h.1 _ hz hl hu
      exact ⟨u,hr.mono (by omega)⟩
    · intro u hu v hv hl ho
      have hu' : u ∈ ({x,y} : Finset ℕ) ∪ F := by
        rcases mem_insert.mp hu with rfl|hu
        · rcases mem_insert.mp hv with rfl|hv
          · omega
          exact ((hlo v hv).not_ge ho.le).elim
        exact hu
      rcases mem_insert.mp hv with rfl|hv
      · exact hr.next hl (by simpa [or_assoc] using hu')
      exact (h.2 _ hu' _ hv hl ho).mono (by omega)
  · apply h.weaken (by omega)
    intro u hu hpos'
    rcases mem_insert.mp hu with rfl|hu
    · have hlt : x < y := by
        by_contra he
        rw [show x = y by omega,Nat.mod_self] at hpos'
        omega
      simp [Nat.mod_eq_of_lt hlt,hx]
    exact hu

private lemma ready (ha : b < a) (hb : 0 < b) (hf : F ⊆ {a,b})
    (h : Trace remGate F 2 {a,b} k P) : Ready a b F k (P ∪ F) := by
  induction h with
  | start =>
    rw [union_eq_left.mpr hf]
    constructor
    · intro z hz _ _
      simp only [mem_insert,mem_singleton] at hz
      omega
    · intro x hx y hy _ _
      simp only [mem_insert,mem_singleton] at hx hy
      rw [show x = a by omega,show y = b by omega]
      exact .start
  | drop _ hs ih =>
    exact ih.weaken le_rfl (fun _ hm _ => (union_subset_union hs Subset.rfl) hm)
  | read _ he hs _ ih =>
    apply ih.weaken le_rfl
    intro v hv _
    rcases mem_union.mp hv with hv|hv
    · rcases mem_insert.mp (hs hv) with rfl|hv
      · exact mem_union_right _ he
      · exact mem_union_left _ hv
    exact mem_union_right _ hv
  | step h hx hy he hs _ ih =>
    obtain ⟨hpos,rfl⟩ := he
    apply (ih.step ha hb hf h.bound hx hy hpos).weaken le_rfl
    intro u hu _
    rw [←insert_union]
    exact union_subset_union hs Subset.rfl hu

/-- The exact optimum for any smaller positive target is the minimum length
of an ordered path. This includes both input policies and one protected input. -/
theorem route_iff (ha : b < a) (hb : 0 < b) (hf : F ⊆ {a,b}) (hz : 0 < z)
    (hz' : z < b) :
    Hierarchy.Reach remGate {a,b} F 2 k z ↔ ∃ u, Route a b F k u z := by
  constructor
  · rintro ⟨i,hi,P,ht,hm⟩
    obtain ⟨u,hu⟩ := (ready ha hb hf ht).1 z (mem_union_left _ hm) hz hz'
    exact ⟨u,hu.mono hi⟩
  · rintro ⟨u,hu⟩
    obtain ⟨i,hi,ht⟩ := hu.realize ha hb hf
    exact ⟨i,hi,_,ht,by simp⟩

end ShortGCD.TwoSlots
