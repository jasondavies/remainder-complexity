module

public import ShortGCD.Hierarchy.Safety

@[expose] public section

/-! # The two-register normal form with free input reloads

In any useful step on an ordered pair `x > y` the next small operand is
`x % y`. Its partner can be either operand or either original. In a trace
the two live slots may also be cleared, duplicated, or lost to a zero.
The invariant below allows arbitrary deletions and spurious steps.
-/

namespace ShortGCD.TwoSlots

open Finset

open Hierarchy

variable {a b i k x y z u v : ℕ} {P Q : Finset ℕ}

/-- The last pair of a decreasing computation, with a call budget. -/
inductive Trail (a b : ℕ) : ℕ → ℕ → ℕ → Prop
  | start {k : ℕ} : Trail a b k a b
  | step {k x y u : ℕ} : Trail a b k x y → 0 < x%y →
      u ∈ ({a,b,x,y} : Finset ℕ) → Trail a b (k+1) u (x%y)

lemma Trail.mono (h : Trail a b i x y) (hi : i ≤ k) : Trail a b k x y := by
  induction h generalizing k with
  | start => exact .start
  | step _ he hu ih =>
    cases k with
    | zero => omega
    | succ k => exact .step (ih (by omega)) he hu

lemma Trail.order (h : Trail a b i x y) (ha : b < a) (hb : 0 < b) :
    0 < y ∧ y ≤ b ∧ y < x ∧ x ≤ a := by
  induction h with
  | start => exact ⟨hb,le_rfl,ha,le_rfl⟩
  | @step k x y u _ he hu ih =>
    have ht := Nat.mod_lt x ih.1
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> omega

/-- Every ordered pair of positive live values has a path. The two original
values may be included at no cost when checking this invariant. -/
def Covered (a b k : ℕ) (P : Finset ℕ) :=
  (∀ x ∈ P, x = a ∨ x ≤ b) ∧
    ∀ x ∈ insert a (insert b P), ∀ y ∈ insert a (insert b P),
      0 < y → y < x → Trail a b k x y

lemma Covered.weaken (h : Covered a b i P) (hi : i ≤ k) (hQ : Q ⊆ insert a (insert b P)) :
    Covered a b k Q := by
  have hs : insert a (insert b Q) ⊆ insert a (insert b P) :=
    insert_subset (mem_insert_self ..) (insert_subset (by simp) hQ)
  constructor
  · intro x hx
    rcases mem_insert.mp (hQ hx) with rfl|hx
    · exact .inl rfl
    rcases mem_insert.mp hx with rfl|hx
    · exact .inr le_rfl
    exact h.1 _ hx
  · exact fun x hx y hy hpos hlt => (h.2 x (hs hx) y (hs hy) hpos hlt).mono hi

lemma Covered.step (ha : b < a) (hb : 0 < b) (h : Covered a b k P) (hp : #P ≤ 2)
    (hx : x ∈ P) (hy : y ∈ P) (hpos : 0 < y) :
    Covered a b (k+1) (insert (x%y) P) := by
  by_cases hxy : y < x
  · have ht := h.2 x (by simp [hx]) y (by simp [hy]) hpos hxy
    have hlt := Nat.mod_lt x hpos
    have hsmall := (ht.order ha hb).2.1
    have he : P = {x,y} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      simpa [hxy.ne'] using hp
    subst P
    constructor
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact .inr (hlt.le.trans hsmall)
      exact h.1 _ hz
    · intro u hu v hv hv₀ huv
      obtain ⟨_,_,_,hbig⟩ := ht.order ha hb
      simp only [mem_insert,mem_singleton] at hu hv
      have hu' : u ∈ insert a (insert b ({x,y} : Finset ℕ)) := by
        simp only [mem_insert,mem_singleton]
        omega
      by_cases e : v = x%y
      · subst v
        exact .step ht hv₀ hu'
      exact (h.2 u hu' v (by simp only [mem_insert,mem_singleton]; omega) hv₀ huv).mono
        (Nat.le_succ k)
  · by_cases he : x = y
    · rw [he,Nat.mod_self]
      constructor
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact .inr (Nat.zero_le _)
        exact h.1 _ hz
      · intro u hu v hv hv₀ huv
        simp only [mem_insert] at hu hv
        have hu' : u ≠ 0 := by omega
        have hv' : v ≠ 0 := by omega
        simp only [hu',hv',false_or] at hu hv
        exact (h.2 u (by simpa only [mem_insert] using hu) v
          (by simpa only [mem_insert] using hv) hv₀ huv).mono (Nat.le_succ _)
    · rw [Nat.mod_eq_of_lt (by omega : x < y),insert_eq_of_mem hx]
      exact h.weaken (Nat.le_succ _) (by intro z hz; simp [hz])

theorem covered (ha : b < a) (hb : 0 < b) {F : Finset ℕ} (hF : F ⊆ {a,b})
    (h : Trace remGate F 2 {a,b} k P) : Covered a b k P := by
  induction h with
  | start =>
    constructor
    · simp
    · intro u hu v hv _ huv
      simp only [mem_insert,mem_singleton] at hu hv
      rw [show u = a by omega,show v = b by omega]
      exact .start
  | drop _ hs ih =>
    exact ih.weaken le_rfl (by intro z hz; simp [hs hz])
  | read _ hf hs _ ih =>
    apply ih.weaken le_rfl
    intro z hz
    rcases mem_insert.mp (hs hz) with rfl|hz'
    · have he := hF hf
      simp only [mem_insert,mem_singleton] at he
      simp only [mem_insert]
      tauto
    · simp [hz']
  | step ht hx hy he hs _ ih =>
    obtain ⟨hpos,rfl⟩ := he
    exact (ih.step ha hb ht.bound hx hy hpos).weaken le_rfl (by intro z hz; simp [hs hz])

/-- A positive value at most `R` can be reached in at most `k` calls
from a current ordered pair. The two reloads are always available. -/
inductive Small (a b : ℕ) (R : ℝ) : ℕ → ℕ → ℕ → Prop
  | stop {k x y : ℕ} : (y : ℝ) ≤ R → Small a b R k x y
  | step {k x y u : ℕ} : 0 < x%y → u ∈ ({a,b,x,y} : Finset ℕ) →
      Small a b R k u (x%y) → Small a b R (k+1) x y

variable {R : ℝ}

lemma Small.add (e : Small a b R i x y) (k : ℕ) : Small a b R (k+i) x y := by
  induction e with
  | stop he => exact .stop he
  | step hp hu _ ih => exact .step hp hu ih

lemma Trail.prepend (h : Trail a b k x y) (e : Small a b R i x y) :
    Small a b R (k+i) a b := by
  induction h generalizing i with
  | start => exact e.add _
  | step _ hp hu ih =>
    rw [Nat.succ_add]
    exact ih (.step hp hu e)

/-- A small positive value in either register implies a short path,
even allowing free deletion and reloading both original inputs. -/
theorem of_reach (ha : b < a) (hb : 0 < b) {allow : Bool}
    (h : Hierarchy.Reach remGate {a,b} (reload allow a b) 2 k z)
    (hz : 0 < z) (hR : (z : ℝ) ≤ R) : Small a b R k a b := by
  by_cases hzb : z < b
  · obtain ⟨i,hi,P,hp,hz'⟩ := h
    have hh := covered ha hb (reload_sub ..) hp
    have ht := hh.2 a (by simp) z (by simp [hz']) hz (hzb.trans ha)
    exact (ht.mono hi).prepend (i:=0) (.stop hR)
  · exact .stop ((Nat.cast_le.2 (by omega : b ≤ z)).trans hR)

end ShortGCD.TwoSlots
