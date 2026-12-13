module

public import ShortGCD.Deterministic.Job

@[expose] public section

/-! # A safe timeout on an arbitrary path

All data written by any routine are multiples of the input gcd.
This property needs no preconditions on the control logic. It lets
us validate a tentative answer by just two remainders and zero tests.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Kind

def Multiple (g : ℕ) (r : ℝ) := ∃ n : ℕ, g ∣ n ∧ r = n

def GoodValue (g : ℕ) : (k : Kind) → Val k → Prop
  | data, v => Multiple g v
  | count, _ => True

variable {S T : Shape} {g : ℕ} {u : Env S}

def Multiples (g : ℕ) (u : Env S) := ∀ i, Multiple g (u data i)

theorem Expr.preserves {k : Kind} (e : Expr S k) (h : Multiples g u) :
    GoodValue g k (e.eval u) := by
  induction e with
  | @get k i =>
    cases k
    · exact h i
    · trivial
  | zero => exact ⟨0,dvd_zero _,by simp [Expr.eval]⟩
  | rem a b ha hb =>
    obtain ⟨x,hx,ex⟩ := ha
    obtain ⟨y,hy,ey⟩ := hb
    exact ⟨x%y,(Nat.dvd_mod_iff hy).mpr hx,by rw [eval,ex,ey,residue_nat]⟩
  | mux t a b _ ha hb => rw [eval]; split <;> assumption
  | le | num | inc | dec => trivial

theorem Maps.preserves {X Y : Type} {A : Encoding X} {B : Encoding Y} {f : X → Y}
    (m : Maps A B f) {x : X} (h : Multiples g (A.store x)) :
    Multiples g (B.store (f x)) := by
  intro i
  obtain ⟨e,he⟩ := m data i
  specialize he x
  dsimp only at he
  rw [← he]
  exact e.preserves h

theorem Routine.atTime_preserves (m : Routine S T) (h : Multiples g u) (n : ℕ) :
    Multiples g (m.read (m.atTime u n)) := by
  apply m.out.preserves
  unfold Routine.atTime
  induction n with
  | zero => exact m.init.preserves (x:=u) h
  | succ n ih => rw [Function.iterate_succ_apply']; exact m.maps_tick.preserves ih


namespace Job

open scoped Classical

variable (w : Job) (m : Routine view.shape Euclidean.data.shape) (K : ℕ)

theorem multiples : Multiples w.value (view.store w) := by
  intro i
  rcases i with ((i|i)|i)|i
  · exact ⟨w.a,Nat.gcd_dvd_left _ _,rfl⟩
  · exact ⟨w.b,Nat.gcd_dvd_right _ _,rfl⟩
  · exact Empty.elim i
  · exact Empty.elim i

def final := m.atTime (view.store w) (K*w.size)
def raw : ℝ := m.read (w.final m K) data ()
def guess := ⌊w.raw m K⌋₊

theorem raw_eq : w.value ∣ w.guess m K ∧ w.raw m K = w.guess m K := by
  have h : Multiple w.value (w.raw m K) :=
    m.atTime_preserves w.multiples _ ()
  obtain ⟨n,hn,he⟩ := h
  simp [guess,he,hn]

def check (j : ℕ) := w.a%j = 0 ∧ w.b%j = 0
def attempt := if w.check (w.guess m K) then w.guess m K else 0

theorem valid : w.attempt m K = 0 ∨ w.attempt m K = w.value := by
  unfold attempt
  split
  · rename_i h
    exact Or.inr (Nat.dvd_antisymm
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2))
      (w.raw_eq m K).1)
  · exact Or.inl rfl

theorem correct (h : m.Runs (view.store w) (K*w.size) (Euclidean.data.store w.value)) :
    w.attempt m K = w.value := by
  have he : w.raw m K = w.value :=
    congrFun (congrFun (h.success le_rfl).2 data) ()
  have hh : w.check w.value :=
    ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..),Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)⟩
  simp [attempt,guess,he,hh]

theorem bounded : Computed view size (.natural (fun w => w.attempt m K)) := by
  have hc := width.times K
  have hu : Computed view size (m.frame.pull (fun w : Job => w.final m K)) := by
    apply hc.join
    exact (m.capture (Maps.right _ _).store ((Count.unary _).comp (.left _ _))).scale K
      (fun _ => le_rfl)
  let f := fun w : Job => w.guess m K
  have hraw : Datum (m.frame.pull (fun w : Job => w.final m K)) (fun w => w.raw m K) :=
    ((Read.get (.plain Euclidean.data.shape) (k:=data) ()).comp m.out).pull _
  have h : Natural (m.frame.pull (fun w : Job => w.final m K)) f :=
    hraw.congr (fun w => (w.raw_eq m K).2)
  apply hu.retain.natural
  have h' := h.comp (Maps.left _ view)
  have hp := Natural.eq_zero (Natural.mod (left.comp (.right _ _)) h')
  have hq := Natural.eq_zero (Natural.mod (right.comp (.right _ _)) h')
  have ht : Test _ (fun w : Job => w.check (f w)) := hp.and hq
  refine (ht.choose h' (Natural.zero _)).congr ?_
  intro w
  change (if w.check (f w) then (f w:ℝ) else (0:ℕ)) = (w.attempt m K:ℝ)
  unfold attempt
  by_cases h₀ : w.check (f w)
  · rw [ite_eq_left h₀,ite_eq_left h₀]
  · rw [ite_eq_right h₀,ite_eq_right h₀]

end Job

structure TryPath (s : Search) where
  result : Job → ℕ
  computed : Computed Job.view Job.size (.natural result)
  valid : ∀ w, result w = 0 ∨ result w = w.value
  complete : ∀ w, w.ready s → result w = w.value

theorem TryPath.exists_for (s : Search) : Nonempty (TryPath s) := by
  obtain ⟨m,K,_,hm⟩ := Job.fast s
  exact ⟨fun w => w.attempt m K,Job.bounded m K,fun w => w.valid m K,
    fun w h => w.correct m K (hm ⟨h,le_rfl,rfl⟩)⟩

end ShortGCD.Deterministic
