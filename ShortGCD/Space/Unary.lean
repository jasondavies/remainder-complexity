module

public import ShortGCD.Recursive

@[expose] public section

/-! # Unary recursion in the pointed structure collapses to explicit terms

Supply the input, 0 and 1 as the three entries of the environment.
Constants can be passed as extra arguments to every internal call.
On a positive argument `x` the one-test is the zero test on `1 % x`.
The cases 0, 1 and greater than 1 suffice even for partial functions
computed with finite nondeterminism.
-/

namespace ShortGCD.Space.Unary

open Recursive

abbrev env (a : ℕ) : Fin 3 → ℕ := ![a,0,1]

def Band (a b : ℕ) := a = b ∨ 1 < a ∧ 1 < b

def Link (a b x y : ℕ) := (x ≤ 1 ∧ x = y) ∨ (x = a ∧ y = b)

variable {a b x y u v t : ℕ}

lemma Band.symm (h : Band a b) : Band b a := by unfold Band at *; omega

lemma inputs (a b : ℕ) (i : Fin 3) : Link a b (env a i) (env b i) := by
  fin_cases i
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨Nat.zero_le _,rfl⟩
  exact .inl ⟨le_rfl,rfl⟩

lemma Link.unique (h : Link a b x y) (h' : Link a b x v) (he : Band a b) : y = v := by
  unfold Link Band at *
  omega

lemma Link.low (h : Link a b x y) (he : Band a b) (hl : x ≤ 1) : y = x := by
  unfold Link Band at *
  omega

lemma Link.pos (h : Link a b x y) (he : Band a b) (hl : 0 < x) : 0 < y := by
  unfold Link Band at *
  omega

lemma Link.rem (hx : Link a b x y) (hu : Link a b u v) (he : Band a b) (hp : 0 < u) :
    Link a b (x%u) (y%v) := by
  by_cases hl : u ≤ 1
  · rw [hu.low he hl,show u = 1 by omega,Nat.mod_one,Nat.mod_one]
    exact .inl ⟨by omega,rfl⟩
  by_cases h : x ≤ 1
  · have hv : 1 < v := by unfold Link Band at *; omega
    rw [hx.low he h,Nat.mod_eq_of_lt (show x < u by omega),Nat.mod_eq_of_lt (show x < v by omega)]
    exact .inl ⟨h,rfl⟩
  obtain ⟨rfl,rfl⟩ := hx.resolve_left (fun h' => h h'.1)
  obtain ⟨rfl,rfl⟩ := hu.resolve_left (fun h' => hl h'.1)
  rw [Nat.mod_self,Nat.mod_self]
  exact .inl ⟨by omega,rfl⟩

variable {F : Type} {ar : F → ℕ} {B : (f : F) → Set (Expr ar (ar f))}

theorem transport {n : ℕ} {r s : Fin n → ℕ} {e : Expr ar n}
    (he : Band a b) (h : Eval B r e t x) (hr : ∀ i, Link a b (r i) (s i)) :
    ∃ y, Eval B s e t y ∧ Link a b x y := by
  induction h with
  | var => exact ⟨_,.var ..,hr _⟩
  | rem _ _ hp ih ih' =>
    obtain ⟨_,hu,hx⟩ := ih hr
    obtain ⟨_,hv,hy⟩ := ih' hr
    exact ⟨_,.rem hu hv (hy.pos he hp),hx.rem hy he hp⟩
  | zero _ _ ih ih' =>
    obtain ⟨_,hu,hx⟩ := ih hr
    obtain ⟨_,hv,hy⟩ := ih' hr
    rw [hx.low he (by omega)] at hu
    exact ⟨_,.zero hu hv,hy⟩
  | pos _ hp _ ih ih' =>
    obtain ⟨_,hu,hx⟩ := ih hr
    obtain ⟨_,hv,hy⟩ := ih' hr
    exact ⟨_,.pos hu (hx.pos he hp) hv,hy⟩
  | call _ hb _ ih ih' =>
    choose ys hs hr' using (fun i => ih i hr)
    obtain ⟨_,ht,hy⟩ := ih' hr'
    exact ⟨_,.call hs hb ht,hy⟩

def Graph (B : (f : F) → Set (Expr ar (ar f))) (e : Expr ar 3) (a x : ℕ) :=
  ∃ t, Eval B (env a) e t x

def Functional (B : (f : F) → Set (Expr ar (ar f))) (e : Expr ar 3) :=
  ∀ a x y, Graph B e a x → Graph B e a y → x = y

variable {e : Expr ar 3}

lemma send (he : Band a b) (h : Graph B e a x) :
    ∃ y, Graph B e b y ∧ Link a b x y := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨y,hy,hl⟩ := transport he ht (inputs a b)
  exact ⟨y,⟨_,hy⟩,hl⟩

lemma piece (h : Functional B e) (a : ℕ) :
    ∃ s : Expr ar 3, s.CallFree ∧ ∀ b, Band a b → ∀ y, Graph B e b y ↔ Graph B s b y := by
  by_cases ht : ∃ x, Graph B e a x
  · obtain ⟨x,hx⟩ := ht
    obtain ⟨_,_,hl⟩ := send (a := a) (.inl rfl : Band a a) hx
    have hu : ∃ i, x = env a i := by
      rcases hl with ⟨hl,_⟩|⟨rfl,_⟩
      · rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
        · exact ⟨1,rfl⟩
        exact ⟨2,rfl⟩
      exact ⟨0,rfl⟩
    obtain ⟨i,rfl⟩ := hu
    refine ⟨.var i,by simp [Expr.CallFree],fun b he y => ?_⟩
    obtain ⟨z,hz,hz'⟩ := send he hx
    have hv := hz'.unique (inputs a b i) he
    subst z
    constructor
    · intro hy
      rw [h _ _ _ hy hz]
      exact ⟨_,.var ..⟩
    rintro ⟨_,hy⟩
    cases hy
    exact hz
  refine ⟨.rem (.var 1) (.var 1),by simp [Expr.CallFree],fun b he y => ?_⟩
  constructor
  · intro hy
    obtain ⟨x,hx,_⟩ := send he.symm hy
    exact (ht ⟨x,hx⟩).elim
  rintro ⟨_,hy⟩
  exact (Nat.lt_irrefl 0 hy.rem_vars_spec.2.2).elim

def split (u v w : Expr ar 3) : Expr ar 3 :=
  .iteZero (.var 0) u (.iteZero (.rem (.var 2) (.var 0)) v w)

lemma first (u v w : Expr ar 3) : Graph B (split u v w) 0 x ↔ Graph B u 0 x := by
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | zero _ h => exact ⟨_,h⟩
    | pos h hp _ => cases h; exact (Nat.lt_irrefl 0 hp).elim
  rintro ⟨_,h⟩
  exact ⟨_,.zero (.var _ 0) h⟩

lemma rest (u v w : Expr ar 3) (ha : 0 < a) :
    Graph B (split u v w) a x ↔ Graph B (if 1%a=0 then v else w) a x := by
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | zero h _ => exact (ha.ne h.var_spec.2).elim
    | pos _ _ h =>
      cases h with
      | zero h h' =>
        have he : 0 = 1%a := h.rem_vars_spec.2.1
        rw [ite_eq_left he.symm]
        exact ⟨_,h'⟩
      | pos h hp h' =>
        have he : 0 < 1%a := h.rem_vars_spec.2.1 ▸ hp
        rw [ite_eq_right he.ne']
        exact ⟨_,h'⟩
  have hr : Eval B (env a) (.rem (.var 2) (.var 0)) 1 (1%a) :=
    .rem (.var _ 2) (.var _ 0) ha
  split_ifs with he
  · rw [he] at hr
    rintro ⟨_,h⟩
    exact ⟨_,.pos (.var _ 0) ha (.zero hr h)⟩
  rintro ⟨_,h⟩
  exact ⟨_,.pos (.var _ 0) ha (.pos hr (Nat.pos_of_ne_zero he) h)⟩

/-- Every single-valued graph over one input and the two named
constants is already given by a call-free term. -/
theorem explicit (h : Functional B e) :
    ∃ s : Expr ar 3, s.CallFree ∧ ∀ a x, Graph B e a x ↔ Graph B s a x := by
  obtain ⟨u,hu,hu'⟩ := piece h 0
  obtain ⟨v,hv,hv'⟩ := piece h 1
  obtain ⟨w,hw,hw'⟩ := piece h 2
  refine ⟨split u v w,by simp [split,Expr.CallFree,hu,hv,hw],fun a x => ?_⟩
  rcases a.eq_zero_or_pos with rfl|ha
  · rw [first]
    exact hu' _ (.inl rfl) _
  rw [rest _ _ _ ha]
  rcases (show 1 ≤ a from ha).eq_or_lt with he|he
  · have : a = 1 := by omega
    subst a
    rw [Nat.mod_one,ite_eq_left rfl]
    exact hv' _ (.inl rfl) _
  rw [Nat.mod_eq_of_lt (show 1 < a by omega),ite_eq_right Nat.one_ne_zero]
  exact hw' _ (.inr ⟨by decide,by omega⟩) _

end ShortGCD.Space.Unary
