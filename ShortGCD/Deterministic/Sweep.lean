module

public import ShortGCD.Deterministic.Guard

@[expose] public section

/-! # Searching the successive outer intervals

Try each path once. On a failure, skip a number of Euclidean
divisions equal to the current power of two, then halve that
counter and decrement the height.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe

namespace Job

variable (w : Job)

def skip := Euclidean.walk w.a w.b w.size
def next : Job := ⟨w.skip.1,w.skip.2,w.h-1⟩

theorem same : w.next.value = w.value := Euclidean.gcd_walk ..
theorem height_next : w.next.h = w.h-1 := rfl

theorem twice (h : 0 < w.h) : w.size = 2*w.next.size := by
  unfold size
  rw [height_next,← pow_succ',Nat.sub_add_cancel h]

theorem advance : Computed view size (view.pull next) := by
  have h : Computed view size (.unary (fun w => w.next.size)) := by
    have hh := width.half
    have h' := hh.retain
    apply h'.unary
    have ht := height.eq_zero.comp (Maps.right (Encoding.unary (fun x : Job => x.size/2)) _)
    refine (ht.choose (Count.const _ 1) ((Count.unary _).comp (.left _ _))).congr ?_
    intro w
    change (if w.h = 0 then 1 else w.size/2) = w.next.size
    by_cases h₀ : w.h = 0
    · rw [ite_eq_left h₀,size,height_next,h₀]; rfl
    · rw [ite_eq_right h₀,w.twice (Nat.pos_of_ne_zero h₀)]
      omega
  have hp := Euclidean.computes left right width
  apply ((hp.pair h).retain).yields
  let P := Euclidean.pair.pull skip
  let Q := Encoding.unary (fun w : Job => w.next.size)
  have a : Maps ((P.pair Q).pair view) Euclidean.pair skip :=
    (Maps.pull _ skip).comp ((Maps.left P Q).comp (Maps.left _ view))
  have b : Count ((P.pair Q).pair view) (fun w => w.h-1) :=
    height.dec.comp (Maps.right _ view)
  have c : Count ((P.pair Q).pair view) (fun w => w.next.size) :=
    (Count.unary (fun w : Job => w.next.size)).comp ((Maps.right P Q).comp (Maps.left _ view))
  exact supply (u:=next) (a.congr (fun w => rfl)) b c

/-- A ready path is reached before exhaustion. -/
inductive Good (s : Search) : Job → Prop
  | hit {w : Job} (high : 0 < w.h) (h : w.ready s) : Good s w
  | more {w : Job} (high : 0 < w.h) (h : Good s w.next) : Good s w

end Job

structure Sweep where
  w : Job
  out : ℕ

namespace Sweep

variable {s : Search} (m : TryPath s) (z : Sweep)

def view := (Job.view.pull w).pair (.natural out)
def cost := z.w.size
def stop := z.w.h = 0 ∨ z.out ≠ 0
def step : Sweep := ⟨z.w.next,m.result z.w⟩
def action (z : Sweep) (n : ℕ) (y : Sweep) := n = z.cost ∧ z.step m = y

theorem entry : Maps view Job.view w := (Maps.pull _ _).comp (.left _ _)

theorem exit_value : Natural view out := (Natural.input _).comp (.right _ _)

theorem stop_test : Test view stop :=
  (Job.height.eq_zero.comp entry).or (Natural.eq_zero exit_value).not

theorem move : Computed view cost (view.pull (fun z => z.step m)) := by
  have h := (Job.advance.pull w).before (A:=view) (Maps.left _ _)
  have g := (m.computed.pull w).before (A:=view) (Maps.left _ _)
  let B := (Job.view.pull Job.next).pull w
  let C := (Encoding.natural m.result).pull w
  have hu : Maps B Job.view (fun z : Sweep => z.w.next) := Maps.pull _ _
  have hv : Natural C (fun z : Sweep => m.result z.w) := (Natural.input m.result).pull w
  exact (h.pair g).yields (Maps.both (Maps.unpull (hu.comp (.left B C)))
    (.natural (hv.comp (.right B C))))

theorem loop : Implements view view (Until stop (action m)) := by
  have h : Implements view view (action m) :=
    Implements.after (move m) (Maps.pull _ _) (fun x _ _ e => ⟨x,⟨e.1.ge,rfl⟩,e.2⟩)
  exact h.loop stop_test


def initial (w : Job) : Sweep := ⟨w,0⟩

theorem setup : Maps Job.view view initial :=
  Maps.both (Maps.unpull (Maps.id _)) (.natural (.zero _))

def success (s : Search) (w : Job) (q : ℕ) :=
  (q = 0 ∨ q = w.value) ∧ (w.Good s → q = w.value)

theorem terminates (w : Job) :
    ∃ n y, Until stop (action m) (initial w) n y ∧ n ≤ 4*w.size ∧ success s w y.out := by
  by_cases hz : w.h = 0
  · refine ⟨0,initial w,.stop (Or.inl hz),Nat.zero_le _,Or.inl rfl,?_⟩
    intro h
    cases h with
    | hit h _ | more h _ => exact (h.ne' hz).elim
  have h : ¬(initial w).stop := not_or.mpr ⟨hz,not_not.mpr rfl⟩
  have hp : 0 < w.h := Nat.pos_of_ne_zero hz
  have ht : 0 < w.size := pow_pos (by decide) _
  by_cases hq : m.result w = 0
  · have hd : (initial w).step m = initial w.next := by simp [initial,step,hq]
    obtain ⟨n,y,hu,hn,hgood⟩ := terminates w.next
    have hg := w.twice hp
    refine ⟨w.size+1+n,y,.more h ⟨rfl,hd⟩ hu,by omega,?_,?_⟩
    · rw [← w.same]
      exact hgood.1
    · intro hw
      cases hw with
      | hit _ hready =>
        have he := hq.symm.trans (m.complete w hready)
        rcases hgood.1 with hy|hy
        · exact hy.trans he
        · exact hy.trans w.same
      | more _ hn => exact (hgood.2 hn).trans w.same
  · have he := (m.valid w).resolve_left hq
    exact ⟨w.size+1+0,(initial w).step m,.more h ⟨rfl,rfl⟩ (.stop (Or.inr hq)),
      by omega,Or.inr he,fun _ => he⟩
termination_by w.h
decreasing_by rw [Job.height_next]; omega

include m in
theorem run : ∃ f : Job → ℕ, Computed Job.view Job.size (.natural f) ∧
    ∀ w, success s w (f w) := by
  choose n y h hn hy using terminates m
  obtain ⟨p,K,hK,hp⟩ := loop m
  have hh : Computed (view.pull initial) Job.size (view.pull y) := by
    apply Computed.of_run (A:=view.pull initial) (B:=view.pull y) p (K*4) (by positivity)
    intro w
    rw [Nat.mul_assoc]
    exact (hp (h w)).mono (Nat.mul_le_mul_left _ (hn w))
  refine ⟨fun w => (y w).out,?_,hy⟩
  exact (hh.before setup).natural (exit_value.pull _)

end Sweep
end ShortGCD.Deterministic
