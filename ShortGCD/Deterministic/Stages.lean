module

public import ShortGCD.Deterministic.Select

@[expose] public section

/-! # One deterministic stage

The ordinary Euclidean run covers all short inputs. Otherwise it
supplies the length hypothesis for the outer interval search. The
same finite routine implements every stage and every target speed.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe

namespace Job

variable (w : Job)

def warm := Euclidean.walk w.a w.b (4*w.size)
def pick (f : Job → ℕ) := if w.warm.2 = 0 then w.warm.1 else f w

theorem done (h : w.warm.2 = 0) : w.warm.1 = w.value :=
  Euclidean.complete_value (n:=4*w.size) h

theorem compute_warm : Computed view size (Euclidean.pair.pull warm) := by
  apply (width.times 4).join
  let B := Encoding.unary (fun w => 4*size w)
  have h := Maps.right B view
  have ht : Count (B.pair view) (fun w => 4*w.size) :=
    (Count.unary (fun w => 4*size w)).comp (.left B view)
  exact (Euclidean.computes (left.comp h) (right.comp h) ht).scale 4 (fun _ => le_rfl)

theorem combine {f : Job → ℕ} (h : Computed view size (.natural f)) :
    Computed view size (.natural (fun w => w.pick f)) := by
  let A := Euclidean.pair.pull warm
  let B := Encoding.natural f
  have ht := Natural.eq_zero ((Euclidean.second.pull warm).comp (.left A B))
  have hv := (Euclidean.first.pull warm).comp (.left A B)
  have hu := (Natural.input f).comp (.right A B)
  apply (compute_warm.pair h).natural
  refine (ht.choose hv hu).congr ?_
  intro w
  change (if w.warm.2 = 0 then (w.warm.1:ℝ) else (f w:ℝ)) = (w.pick f:ℝ)
  unfold pick
  split <;> rfl

theorem long (h : w.b < w.a) (hn : w.warm.2 ≠ 0) :
    Segment (remainder w.a w.b) (4*w.size+1) := by
  apply segment_of_input h
  intro i hi
  exact Euclidean.positive (a:=w.a) (b:=w.b) (n:=4*w.size) hn i (by omega)

end Job

def AtSpeed (f : Job → ℕ) (p M : ℕ) : Prop :=
  ∀ w : Job, M ≤ w.h → w.b < w.a → w.a ≤ factor p w.h*w.value → f w = w.value

structure Stages where
  result : Job → ℕ
  computed : Computed Job.view Job.size (.natural result)
  valid : ∀ w, result w = 0 ∨ result w = w.value
  short : ∀ w : Job, TotalGuess.divisions w.a w.b ≤ 4*w.size → result w = w.value
  rates : ∀ p, 0 < p → ∃ M, AtSpeed result p M

theorem stages_for (s : Search) : ∃ a : Stages, ∀ (p b : ℕ), 0 < p → 4 ≤ b →
    (∀ h ≥ b, ∃ k, Enough s p h k) → AtSpeed a.result p (p+b) := by
  obtain ⟨m⟩ := TryPath.exists_for s
  obtain ⟨f,hf,h⟩ := Sweep.run m
  have rate (p b : ℕ) (hp : 0 < p) (hb : 4 ≤ b) (he : ∀ t ≥ b, ∃ k, Enough s p t k) :
      AtSpeed (fun w => w.pick f) p (p+b) := by
    have hm := Job.productive_from hp hb he
    intro w hw hb ha
    dsimp only [Job.pick]
    split
    · exact w.done (by assumption)
    rename_i hn
    apply (h w).2
    have hl : 2^(w.h+1)+2*2^w.h+1 ≤ 4*w.size+1 := by
      rw [pow_succ,Job.size]
      omega
    exact hm w.h hw _ _ (w.long hb hn) hl ha
  refine ⟨⟨fun w => w.pick f,Job.combine hf,?_,?_,?_⟩,rate⟩
  · intro w
    unfold Job.pick
    split
    · exact Or.inr (w.done (by assumption))
    · exact (h w).1
  · intro w hw
    have h₀ : w.warm.2 = 0 := Euclidean.complete_iff.mpr hw
    rw [Job.pick,ite_eq_left h₀,w.done h₀]
  · intro p hp
    obtain ⟨b,hb,he⟩ := enough_eventually s p
    exact ⟨p+b,rate p b hp hb he⟩

theorem exists_stages : Nonempty Stages := by
  obtain ⟨s⟩ := Search.exists_search
  obtain ⟨a,_⟩ := stages_for s
  exact ⟨a⟩

end ShortGCD.Deterministic
