module

public import ShortGCD.TransitionCount

@[expose] public section

/-! # Transporting recursive machine executions

Only operand values are relabeled. The control terms, including every
recursive call and return, are unchanged. These lemmas apply to
arbitrary bodies and arities.
-/

namespace ShortGCD.Search.Transport

open Recursive Recursive.Machine
variable {F : Type} {ar : F → ℕ} {B : (f : F) → Set (Expr ar (ar f))}
variable {s t : State ar} {P Q : ℕ → Prop} {φ : ℕ → ℕ}

def closed (P : ℕ → Prop) : Closure ar → Prop
  | .mk r _ => ∀ i, P (r i)

def ctrl (P : ℕ → Prop) : Instr ar → Prop
  | .eval c | .test c => closed P c
  | .branch a b => closed P a ∧ closed P b
  | _ => True

def data (P : ℕ → Prop) : Value → Prop
  | .nat x => P x
  | _ => True

def Within (P : ℕ → Prop) (s : State ar) : Prop :=
  (∀ i ∈ s.control, ctrl P i) ∧ (∀ v ∈ s.values, data P v)

def relabel (φ : ℕ → ℕ) : Closure ar → Closure ar
  | .mk r e => .mk (φ ∘ r) e

def instr (φ : ℕ → ℕ) : Instr ar → Instr ar
  | .eval a => .eval (relabel φ a)
  | .test a => .test (relabel φ a)
  | .branch a b => .branch (relabel φ a) (relabel φ b)
  | .rem => .rem
  | .eq0 => .eq0
  | .call f => .call f

def value (φ : ℕ → ℕ) : Value → Value
  | .nat n => .nat (φ n)
  | .bool b => .bool b

def map (φ : ℕ → ℕ) (s : State ar) : State ar :=
  ⟨s.control.map (instr φ),s.values.map (value φ)⟩

lemma closed_mono (h : ∀ x, P x → Q x) (a : Closure ar) (ha : closed P a) : closed Q a := by
  cases a
  exact fun _ => h _ (ha _)

lemma Within.mono (w : Within P s) (h : ∀ x, P x → Q x) : Within Q s := by
  refine ⟨fun i hi => ?_,fun v hv => ?_⟩
  · have he := w.1 _ hi
    cases i with
    | eval | test => exact closed_mono h _ he
    | branch => exact ⟨closed_mono h _ he.1,closed_mono h _ he.2⟩
    | _ => trivial
  · have he := w.2 _ hv
    cases v with
    | nat => exact h _ he
    | bool => trivial

lemma ctrl_args {n k} (r : Fin n → ℕ) (args : Fin k → Expr ar n) (hr : ∀ i, P (r i)) :
    ∀ i ∈ arguments r args, ctrl P i := by
  induction k with
  | zero => simp [arguments]
  | succ k ih =>
    simp only [arguments,List.forall_mem_cons]
    exact ⟨hr,ih _⟩

lemma map_args {n k} (φ : ℕ → ℕ) (r : Fin n → ℕ) (args : Fin k → Expr ar n) :
    (arguments r args).map (instr φ) = arguments (φ ∘ r) args := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [arguments,List.map_cons,instr,relabel,ih]

lemma data_args {n} (r : Fin n → ℕ) :
    (∀ v ∈ List.ofFn (fun i => Value.nat (r i)), data P v) ↔ ∀ i, P (r i) := by
  simp [List.mem_ofFn,data]

lemma zero (he : Step B s 0 t) (hw : Within P s) : Within P t := by
  cases he <;> simp only [Within,List.forall_mem_cons,List.forall_mem_append,ctrl,closed,
    data] at hw ⊢
  · exact ⟨hw.1.2,hw.1.1 _,hw.2⟩
  · exact ⟨⟨hw.1.1,hw.1.1,trivial,hw.1.2⟩,hw.2⟩
  · exact ⟨⟨hw.1.1,⟨hw.1.1,hw.1.1⟩,hw.1.2⟩,hw.2⟩
  · exact ⟨⟨hw.1.1,trivial,hw.1.2⟩,hw.2⟩
  · exact ⟨⟨ctrl_args _ _ hw.1.1,trivial,hw.1.2⟩,hw.2⟩
  · exact ⟨hw.1.2,trivial,hw.2.2⟩
  · exact ⟨⟨hw.1.1.1,hw.1.2⟩,hw.2.2⟩
  · exact ⟨⟨hw.1.1.2,hw.1.2⟩,hw.2.2⟩
  · exact ⟨⟨(data_args _).mp hw.2.1,hw.1.2⟩,hw.2.2⟩

lemma transport (he : Step B s 0 t) (hw : Within P s)
    (hz : ∀ x, P x → (φ x = 0 ↔ x = 0)) :
    Step B (map φ s) 0 (map φ t) := by
  cases he with
  | var r i cs vs => exact .var (φ ∘ r) i _ _
  | compRem r a b cs vs => exact .compRem (φ ∘ r) a b _ _
  | compZero r a b c cs vs => exact .compZero (φ ∘ r) a b c _ _
  | compTest a cs vs => exact .compTest (relabel φ a) _ _
  | compCall r f args cs vs =>
    simp only [map,List.map_cons,List.map_append,map_args,instr,relabel]
    exact .compCall (φ ∘ r) f args _ _
  | eq0 x cs vs =>
    have hx : P x := hw.2 (.nat x) (by simp)
    simp only [map,List.map_cons,instr,value,← hz _ hx]
    exact .eq0 (φ x) _ _
  | branchTrue a b cs vs => exact .branchTrue _ _ _ _
  | branchFalse a b cs vs => exact .branchFalse _ _ _ _
  | call f r body hb cs vs =>
    simp only [map,List.map_cons,List.map_append,List.map_ofFn,instr,relabel]
    exact .call f (φ ∘ r) body hb _ _

lemma consume {c k z : ℕ} (hb : ∀ f, ∃ e, B f = {e}) (he : Step B s c t)
    (hr : Steps B s k ⟨[],[.nat z]⟩) :
    ∃ l, k = c+l ∧ Steps B t l ⟨[],[.nat z]⟩ := by
  cases hr with
  | refl => exact (he.control_ne_nil rfl).elim
  | cons h h' =>
    obtain ⟨rfl,rfl⟩ := he.unique hb h
    exact ⟨_,rfl,h'⟩

end ShortGCD.Search.Transport
