module

public import ShortGCD.Residues.Execute
public import ShortGCD.TwoRegisterOptimal
public import ShortGCD.RecursiveCertificate
public import ShortGCD.Deterministic.Tail

@[expose] public section

/-! # Intrinsic and program costs agree pointwise

Partial correctness on the strict input domain suffices for the
lower bound. The matching program is deterministic, is correct on
all pairs and can be chosen separately for each pair.
-/

namespace ShortGCD.Residues

open Register TotalGuess Recursive

variable {a b k n c z : ℕ} {P : Program k}
variable {σ : Type} {ar : σ → ℕ} {B : (f : σ) → Set (Expr ar (ar f))} {t : Expr ar 2}

/-- A partial algorithm only needs to be correct when `x > y > 0`.
The relabelings chosen for the lower bound maintain that promise. -/
theorem of_eval (hc : ∀ x y i w, y < x → 0 < y → Eval B ![x,y] t i w → w = Nat.gcd x y)
    (hab : b < a) (hb : 0 < b) (h : Eval B ![a,b] t c z) :
    ∃ F, Checks F a b ∧ F.card ≤ c := by
  obtain rfl := hc a b c z hab hb h
  obtain ⟨U,hs,hg,h1,hc',hr,hπ⟩ := Evaluation.diagram h
  refine ⟨U.rems,⟨hs.1,hg.1,hr,?_⟩,hc'⟩
  intro π hz hi he
  obtain ⟨_,_,h'⟩ := hπ π (respects hs hg h1 hab.le hz hi he)
  exact hc _ _ _ _ (hi hab.le (show a ≤ a from le_rfl) hab)
    (hz ▸ hi (Nat.zero_le _) hab.le hb) h'

theorem lower (hc : ∀ x y i w, y < x → 0 < y → Evaluation.Returns B t x y i w →
      w = Nat.gcd x y)
    (hab : b < a) (hb : 0 < b) (h : Evaluation.Returns B t a b c z) :
    Book.callsGcd a b ≤ c :=
  (comparison_cost hab hb c).mp (of_eval
    (fun x y i w hx hy h' => hc x y i w hx hy (Machine.eval_iff_steps.mp h'))
    hab hb (Machine.eval_iff_steps.mpr h))

theorem register_lower (hc : ∀ x y i w, y < x → 0 < y →
      P.Returns (TailProgram.inputs k x y) i w → w = Nat.gcd x y)
    (hab : b < a) (hb : 0 < b) (h : P.Returns (TailProgram.inputs k a b) c z) :
    Book.callsGcd a b ≤ c :=
  (comparison_cost hab hb c).mp (of_eval
    (fun x y i w hx hy h' => hc x y i w hx hy ((Evaluation.translate P ..).mp h'))
    hab hb ((Evaluation.translate P ..).mpr h))

def Total (P : Program k) :=
  ∀ x y, ∃ n, All P.line (Nat.gcd x y) n (0,TailProgram.inputs k x y)

def Attains (P : Program k) (a b n : ℕ) :=
  P.Deterministic ∧ Total P ∧
    All P.line (Nat.gcd a b) (2*n+2) (0,TailProgram.inputs k a b) ∧
    ∀ c z, P.Returns (TailProgram.inputs k a b) c z → c = n ∧ z = Nat.gcd a b

theorem Total.correct (h : Total P) (x y i w : ℕ)
    (hr : P.Returns (TailProgram.inputs k x y) i w) : w = Nat.gcd x y :=
  ((h x y).choose_spec.correct hr).1

lemma attain (ht : Total P) (hd : P.Deterministic) (hab : b < a) (hb : 0 < b)
    (hn : n = Book.callsGcd a b)
    (h : All P.line (Nat.gcd a b) (2*n+2) (0,TailProgram.inputs k a b))
    (hu : ∀ c z, P.Returns (TailProgram.inputs k a b) c z → c ≤ n) :
    Attains P a b n := by
  refine ⟨hd,ht,h,fun c z hr => ⟨le_antisymm (hu c z hr) ?_,ht.correct _ _ _ _ hr⟩⟩
  rw [hn]
  exact register_lower (fun x y i w _ _ => ht.correct x y i w) hab hb hr

open TwoRegisters in
lemma euclid_count {s : TwoRegisters.Label × (Fin 2 → ℕ)} {d : ℕ}
    (h : Run line s n c d z) :
    n = 2*c + (match s.1 with | .test .. => 1 | _ => 0) := by
  induction h with
  | @halt l u t z hl hv =>
    cases l <;> simp [line] at hl
    subst t
    rfl
  | @assign l u cs i t l' v n c d z hl hc hv hr ih =>
    cases l <;> simp [line] at hl <;> subst cs <;> simp at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    simp only [Term.calls] at ih ⊢
    omega
  | @branch l u cs t l' l'' n c d z hl hc hr ih =>
    cases l <;> simp [line] at hl <;> subst cs <;> simp at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    simp only at ih ⊢
    rename_i i j
    cases h : (Test.eq0 j).value u <;> simp [h] at ih <;> omega

open TwoRegisters in
lemma euclidean (hab : b < a) (hb : 0 < b) (he : divisions a b = Book.callsGcd a b) :
    ∃ P : Program 2, Attains P a b (divisions a b) := by
  let P : Program 2 := ofLabels line (.test 0 1)
  have ht (x y : ℕ) :=
    (loop.run (m:=1) (z:=Nat.gcd x y) (TailProgram.inputs 2 x y) 0 1 (by decide)
      (fun _ _ _ e _ => All.halt rfl e)).1
  have hd : P.Deterministic := by
    apply deterministic_labels
    intro l
    cases l <;> simp [line,Single]
  refine ⟨P,attain (fun x y => ⟨_,(ht x y).number⟩) hd hab hb he (ht a b).number ?_⟩
  intro c z hr
  obtain ⟨m,d,h⟩ := ((ofLabels_returns line (.test 0 1) ..).mp hr).run
  have hu := h.instructions (ht a b)
  change m+1 ≤ 2*divisions a b+2 at hu
  have hn : m = 2*c+1 := euclid_count h
  omega

lemma shortcut (hab : b < a) (hb : 0 < b) (hd : 3 ≤ divisions a b)
    (hk : G a b ≤ k+2) (he : G a b + 2 = Book.callsGcd a b) :
    ∃ P : Program (k+3), Attains P a b (G a b+2) := by
  obtain ⟨P,hp,ht,hr⟩ := Plan.realizes hab hb hd hk
  have ht' : Total P := fun x y => ht (TailProgram.inputs (k+3) x y)
  obtain ⟨h,h'⟩ := hr (TailProgram.inputs (k+3) a b) rfl rfl
  exact ⟨P,attain ht' hp hab hb he h h'⟩

/-- **Pointwise exactness.** The program can depend on the selected
pair. It is correct on every pair, including zeros and reversed inputs. -/
theorem pointwise (hab : b < a) (hb : 0 < b) :
    ∃ k ≥ 2, k ≤ max 2 (Book.callsGcd a b - 1) ∧
      ∃ P : Program k, Attains P a b (Book.callsGcd a b) := by
  have he := Book.callsGcd_exact hab hb
  by_cases h : divisions a b ≤ G a b + 2
  · rw [min_eq_left h] at he
    exact ⟨2,le_rfl,le_max_left ..,he.symm ▸ euclidean hab hb he.symm⟩
  · rw [min_eq_right (by omega : G a b + 2 ≤ divisions a b)] at he
    have hd : 3 ≤ divisions a b := by omega
    have := cost_two hab hb hd
    refine ⟨G a b-2+3,by omega,by omega,?_⟩
    rw [he]
    exact shortcut hab hb hd (by omega) he.symm


open Deterministic.Tail

theorem recursive (hab : b < a) (hb : 0 < b) :
    ∃ k ≥ 2, k ≤ max 2 (Book.callsGcd a b - 1) ∧
      ∃ P : Program k, P.Deterministic ∧
      (∀ f, ∃ e, body P f = {e}) ∧ IsTailRecursive (body P) (entry P) ∧
      (∀ x y, ∃ c, Evaluation.Returns (body P) (entry P) x y c (Nat.gcd x y)) ∧
      (∀ x y c z, Evaluation.Returns (body P) (entry P) x y c z → z = Nat.gcd x y) ∧
      Evaluation.Returns (body P) (entry P) a b (Book.callsGcd a b) (Nat.gcd a b) := by
  obtain ⟨k,hk,hk',P,hd,ht,_,hc⟩ := pointwise hab hb
  refine ⟨k,hk,hk',P,hd,singleton P hd,compile_tailRecursive _ 0 pick,?_,?_,?_⟩
  · intro x y
    obtain ⟨c,h⟩ := (ht x y).choose_spec.exists
    exact ⟨c,(run P ..).mpr h⟩
  · intro x y c z h
    exact ht.correct x y c z ((run P ..).mp h)
  · obtain ⟨c,h⟩ := (ht a b).choose_spec.exists
    rw [← (hc _ _ h).1]
    exact (run P ..).mpr h

/-- The minimum over arbitrary recursive programs, even with partial
correctness only on the ordered domain, is attained by a deterministic
total program. The quantifiers put the chosen pair first. -/
theorem program_cost (hab : b < a) (hb : 0 < b) (n : ℕ) :
    (∃ (σ : Type) (ar : σ → ℕ) (B : (f : σ) → Set (Expr ar (ar f))) (t : Expr ar 2),
      Finite σ ∧ (∀ f, (B f).Finite) ∧
      (∀ x y i w, y < x → 0 < y → Evaluation.Returns B t x y i w → w = Nat.gcd x y) ∧
      ∃ c ≤ n, ∃ z, Evaluation.Returns B t a b c z) ↔
      min (divisions a b) (G a b + 2) ≤ n := by
  rw [← Book.callsGcd_exact hab hb]
  constructor
  · rintro ⟨_,_,_,_,_,_,hc,c,hc',_,hr⟩
    exact (lower hc hab hb hr).trans hc'
  · intro hn
    obtain ⟨k,_,_,P,_,_,_,_,hc,hr⟩ := recursive hab hb
    exact ⟨Sym P,arity k (Sym P),body P,entry P,inferInstance,compile_finite P.line,
      fun x y i w _ _ => hc x y i w,_,hn,_,hr⟩

end ShortGCD.Residues
