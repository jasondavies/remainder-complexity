module

public import ShortGCD.OptimalPaths
public import ShortGCD.RegisterRecursion

@[expose] public section

/-! # Certificates from arbitrary recursive evaluations

Each converging run of a correct recursive gcd program over
remainder and the zero test gives a generated certificate with at
most as many remainder facts as calls. The proof allows any choices
of bodies, with no tail recursion restriction.

As a consequence the examples in `OptimalPaths` require the entire
Euclidean division count on *every* successful computation. This
applies to the two-stack semantics and to finite register programs.
-/

namespace ShortGCD.Evaluation

open Finset Recursive
variable {σ : Type} {ar : σ → ℕ} {B : (f : σ) → Set (Expr ar (ar f))}
variable {n k K a b z c : ℕ} {r : Fin n → ℕ} {e : Expr ar n}
variable {F H : Finset RemFact} {p : ℕ → Prop} {π : ℕ → ℕ}

def Closed (p : ℕ → Prop) (F : Finset RemFact) :=
  ∀ f ∈ F, p f.1 → p f.2.1 → p f.2.2

def Covered (p : ℕ → Prop) (F : Finset RemFact) :=
  ∀ f ∈ F, p f.1 ∧ p f.2.1

def Preserves (π : ℕ → ℕ) (F : Finset RemFact) :=
  ∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1

lemma Closed.restrict (h : Closed p H) (hs : F ⊆ H) : Closed p F :=
  fun f hf => h f (hs hf)

lemma Preserves.restrict (h : Preserves π H) (hs : F ⊆ H) : Preserves π F :=
  fun f hf => h f (hs hf)

lemma covered_union (h : Covered p F) (h' : Covered p H) :
    Covered p (F ∪ H) := fun f hf => (mem_union.mp hf).elim (h f) (h' f)

lemma sound_union (h : SoundRems F) (h' : SoundRems H) :
    SoundRems (F ∪ H) := fun f hf => (mem_union.mp hf).elim (h f) (h' f)

/-- A finite set of facts suffices to repeat an evaluation after
any map which respects the facts and all relevant zero tests. -/
def Records (B : (f : σ) → Set (Expr ar (ar f))) (r : Fin n → ℕ)
    (e : Expr ar n) (K z : ℕ) (F : Finset RemFact) : Prop :=
  SoundRems F ∧ F.card ≤ K ∧
  ∀ p : ℕ → Prop, (∀ i, p (r i)) → Closed p F →
    p z ∧ Covered p F ∧
    ∀ π : ℕ → ℕ, (∀ x, p x → (π x = 0 ↔ x = 0)) → Preserves π F →
      Eval B (π ∘ r) e K (π z)

theorem records (h : Eval B r e K z) : ∃ F, Records B r e K z F := by
  induction h with
  | var r i =>
    refine ⟨∅,by simp [SoundRems],le_rfl,?_⟩
    exact fun _ hp _ => ⟨hp i,by simp [Covered],fun _ _ _ => .var _ _⟩
  | @rem n r x y i j u v hx hy hv ihx ihy =>
    obtain ⟨F,hF,hk,hx'⟩ := ihx
    obtain ⟨H,hH,hl,hy'⟩ := ihy
    let T : Finset RemFact := insert (u,v,u%v) (F ∪ H)
    have hs : F ∪ H ⊆ T := subset_insert ..
    have h₁ : F ⊆ T := subset_union_left.trans hs
    have h₂ : H ⊆ T := subset_union_right.trans hs
    have hf : (u,v,u%v) ∈ T := mem_insert_self ..
    refine ⟨T,?_,?_,?_⟩
    · intro f h
      rcases mem_insert.mp h with rfl|h
      · exact ⟨hv.ne',rfl⟩
      · exact sound_union hF hH f h
    · exact (card_insert_le ..).trans
        (Nat.succ_le_succ ((card_union_le ..).trans (Nat.add_le_add hk hl)))
    · intro p hp hc
      obtain ⟨hu,hc₁,hr₁⟩ := hx' p hp (hc.restrict h₁)
      obtain ⟨hv',hc₂,hr₂⟩ := hy' p hp (hc.restrict h₂)
      refine ⟨hc _ hf hu hv',?_,?_⟩
      · intro f h
        rcases mem_insert.mp h with rfl|h
        · exact ⟨hu,hv'⟩
        · exact covered_union hc₁ hc₂ f h
      · intro π hz hπ
        have he : π (u%v) = π u%π v := (hπ _ hf).2
        rw [he]
        exact .rem (hr₁ π hz (hπ.restrict h₁)) (hr₂ π hz (hπ.restrict h₂))
          (Nat.pos_of_ne_zero (hπ _ hf).1)
  | zero hx hy ihx ihy =>
    obtain ⟨F,hF,hk,hx'⟩ := ihx
    obtain ⟨H,hH,hl,hy'⟩ := ihy
    refine ⟨F ∪ H,sound_union hF hH,(card_union_le ..).trans (Nat.add_le_add hk hl),?_⟩
    intro p hp hc
    obtain ⟨hu,hc₁,hr₁⟩ := hx' p hp (hc.restrict subset_union_left)
    obtain ⟨hv,hc₂,hr₂⟩ := hy' p hp (hc.restrict subset_union_right)
    refine ⟨hv,covered_union hc₁ hc₂,fun π hz hπ => ?_⟩
    have ha := hr₁ π hz (hπ.restrict subset_union_left)
    rw [(hz _ hu).mpr rfl] at ha
    exact .zero ha (hr₂ π hz (hπ.restrict subset_union_right))
  | pos hx hpos hy ihx ihy =>
    obtain ⟨F,hF,hk,hx'⟩ := ihx
    obtain ⟨H,hH,hl,hy'⟩ := ihy
    refine ⟨F ∪ H,sound_union hF hH,(card_union_le ..).trans (Nat.add_le_add hk hl),?_⟩
    intro p hp hc
    obtain ⟨hu,hc₁,hr₁⟩ := hx' p hp (hc.restrict subset_union_left)
    obtain ⟨hv,hc₂,hr₂⟩ := hy' p hp (hc.restrict subset_union_right)
    refine ⟨hv,covered_union hc₁ hc₂,fun π hz hπ => ?_⟩
    exact .pos (hr₁ π hz (hπ.restrict subset_union_left))
      (Nat.pos_of_ne_zero (mt (hz _ hu).mp hpos.ne'))
      (hr₂ π hz (hπ.restrict subset_union_right))
  | @call n r f args costs values body K z ha hb hc iha ihc =>
    choose F hF using iha
    obtain ⟨H,hH,hl,hc'⟩ := ihc
    let T := univ.biUnion F
    have hT (i) : F i ⊆ T := subset_biUnion_of_mem F (mem_univ i)
    have hs : SoundRems T := by
      intro w hw
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
      exact (hF i).1 w hi
    have hk : T.card ≤ ∑ i, costs i :=
      card_biUnion_le.trans (sum_le_sum fun i _ => (hF i).2.1)
    refine ⟨T ∪ H,sound_union hs hH,(card_union_le ..).trans (Nat.add_le_add hk hl),?_⟩
    intro p hp hcl
    have sub (i) : F i ⊆ T ∪ H := (hT i).trans subset_union_left
    have hargs (i) := (hF i).2.2 p hp (hcl.restrict (sub i))
    obtain ⟨hv,hc₂,hr₂⟩ := hc' p (fun i => (hargs i).1) (hcl.restrict subset_union_right)
    refine ⟨hv,covered_union ?_ hc₂,?_⟩
    · intro w hw
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
      exact (hargs i).2.1 w hi
    · intro π hz hπ
      exact .call (values:=π ∘ values) (costs:=costs)
        (fun i => (hargs i).2.2 π hz (hπ.restrict (sub i)))
        hb (hr₂ π hz (hπ.restrict subset_union_right))


variable {t : Expr ar 2}

/-- From any successful computation on two inputs, collect a
generated diagram and replay the computation under every homomorphism.
The number of remainder facts can only decrease if calls repeat. -/
theorem diagram (h : Eval B ![a,b] t K z) :
    ∃ U : Cert, U.Sound ∧ U.Generated a b ∧ U.eq1s = ∅ ∧ U.rems.card ≤ K ∧
      Reach U.rems a b z ∧ ∀ π : ℕ → ℕ, U.Respects π →
        (π a = 0 ↔ a = 0) ∧ (π b = 0 ↔ b = 0) ∧
          Eval B ![π a,π b] t K (π z) := by
  obtain ⟨F,hs,hk,hr⟩ := records h
  have hstart : ∀ i, Reach F a b (![a,b] i) := by
    intro i
    fin_cases i
    · exact .left
    · exact .right
  have hcl : Closed (Reach F a b) F := fun f hf hx hy => .step hf hx hy
  obtain ⟨hout,hc,hr'⟩ := hr (Reach F a b) hstart hcl
  let S := insert a (insert b (F.image Diagram.result))
  have he (x) : x ∈ S ↔ Reach F a b x := by
    constructor
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact .left
      rcases mem_insert.mp hx with rfl|hx
      · exact .right
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact .step hf (hc _ hf).1 (hc _ hf).2
    · intro hx
      cases hx with
      | left => simp [S]
      | right => simp [S]
      | step hf _ _ =>
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Diagram.result hf))
  let U : Cert := ⟨F,S.image (fun x => (x,decide (x=0))),∅⟩
  refine ⟨U,⟨hs,?_,by simp [U]⟩,⟨hc,?_,by simp [U]⟩,rfl,hk,hout,?_⟩
  · intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    simp
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (he _).mp hx
  · intro π hπ
    have hz (x) (hx : Reach F a b x) : π x = 0 ↔ x = 0 := by
      simpa using hπ.2.1 (x,decide (x=0))
        (mem_image_of_mem (fun x => (x,decide (x=0))) ((he x).mpr hx))
    have hv : π ∘ ![a,b] = ![π a,π b] := by
      funext i
      fin_cases i <;> rfl
    exact ⟨hz _ .left,hz _ .right,hv ▸ hr' π hz hπ.1⟩

/-- Partial correctness on positive inputs suffices. There is no
assumption about how the successful run was chosen. -/
theorem lower (hc : ∀ x y k w, 0 < x → 0 < y → Eval B ![x,y] t k w → w = Nat.gcd x y)
    (ha : 0 < a) (hb : 0 < b) (h : Eval B ![a,b] t K z) :
    Book.callsGcd a b ≤ K := by
  obtain rfl := hc a b K z ha hb h
  obtain ⟨U,hs,hg,h1,hk,hr,hπ⟩ := diagram h
  have hu : U.CertifiesGcd a b := by
    refine ⟨hs,hg,hr,?_⟩
    intro π hp
    obtain ⟨ha',hb',h'⟩ := hπ π hp
    exact hc _ _ _ _ (Nat.pos_of_ne_zero (mt ha'.mp ha.ne'))
      (Nat.pos_of_ne_zero (mt hb'.mp hb.ne')) h'
  rw [Book.callsGcd_eq]
  exact le_trans (Nat.sInf_le (s:={k | ∃ V : Cert, V.CertifiesGcd a b ∧
    V.eq1s = ∅ ∧ V.rems.card = k}) ⟨U,hu,h1,rfl⟩) hk

def Returns (B : (f : σ) → Set (Expr ar (ar f))) (t : Expr ar 2) (a b K z : ℕ) :=
  Machine.Steps B ⟨[.eval (.mk ![a,b] t)],[]⟩ K ⟨[],[.nat z]⟩

theorem machine_lower (hc : ∀ x y k w, 0 < x → 0 < y →
    Returns B t x y k w → w = Nat.gcd x y)
    (ha : 0 < a) (hb : 0 < b) (h : Returns B t a b K z) :
    Book.callsGcd a b ≤ K :=
  lower (fun x y i w hx hy h' => hc x y i w hx hy (Machine.eval_iff_steps.mp h'))
    ha hb (Machine.eval_iff_steps.mpr h)


variable {P : Register.Program k}

lemma translate (P : Register.Program k) (a b K z : ℕ) :
    Eval (Register.compile P.line) ![a,b]
      (Register.head 0 (fun i => if i.val = 1 then 1 else 0)) K z ↔
      P.Returns (TailProgram.inputs k a b) K z := by
  have hv : ![a,b] ∘ (fun i : Fin k => if i.val = 1 then 1 else 0) =
      TailProgram.inputs k a b := by
    funext i
    simp only [Function.comp,TailProgram.inputs]
    split <;> rfl
  rw [Register.eval_iff_halts,hv]
  rfl

theorem register_lower (hc : ∀ x y i w, 0 < x → 0 < y →
    P.Returns (TailProgram.inputs k x y) i w → w = Nat.gcd x y)
    (ha : 0 < a) (hb : 0 < b) (h : P.Returns (TailProgram.inputs k a b) K z) :
    Book.callsGcd a b ≤ K :=
  lower (fun x y i w hx hy h' => hc x y i w hx hy ((translate P ..).mp h'))
    ha hb ((translate P ..).mpr h)

open TotalGuess (divisions)

/-- A single family of hard pairs for all programs, allowing
nondeterminism and unrestricted recursive calls. -/
theorem exact_optimality (n : ℕ) (hg : 0 < g) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ 2^(2^(n+1)-1)*g ≤ a ∧ a < 2^(2^(n+1))*g ∧ Nat.gcd a b = g ∧
      divisions a b = n+1 ∧ (∀ m, g ∈ OptimalPaths.rounds m {a,b} ↔ n ≤ m) ∧
      G a b = n ∧ Book.callsGcd a b = divisions a b ∧
      Book.callsRemGcd a b = (if g = 1 then n else n+1) ∧
      Book.callsCoprimeness a b = (if g = 1 then n else n+1) ∧
      (∀ (σ : Type) (ar : σ → ℕ) (B : (f : σ) → Set (Expr ar (ar f))) (t : Expr ar 2),
        (∀ x y i w, 0 < x → 0 < y → Returns B t x y i w → w = Nat.gcd x y) →
          ∀ K z, Returns B t a b K z → divisions a b ≤ K) ∧
      ∀ k (P : Register.Program k),
        (∀ x y i w, 0 < x → 0 < y →
          P.Returns (TailProgram.inputs k x y) i w → w = Nat.gcd x y) →
        ∀ K z, P.Returns (TailProgram.inputs k a b) K z → divisions a b ≤ K := by
  obtain ⟨a,b,hpath⟩ := OptimalPaths.path_exists g n 2
  obtain ⟨hb,hab,hsize,he,hcount,hG,h₀,h₁,h₂,_⟩ := hpath.optimal hg
  have h := h₀.trans hcount.symm
  refine ⟨a,b,hb,hab,hpath.magnitude,hsize,he,hcount,hpath.parallel hg le_rfl,hG,h,h₁,h₂,?_,?_⟩
  · exact fun _ _ _ _ hc _ _ hr => h.ge.trans (machine_lower hc (hb.trans hab) hb hr)
  · exact fun _ _ hc _ _ hr => h.ge.trans (register_lower hc (hb.trans hab) hb hr)

end ShortGCD.Evaluation
