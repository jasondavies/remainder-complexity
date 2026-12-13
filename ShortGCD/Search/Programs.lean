module

public import ShortGCD.Search.Select
public import ShortGCD.Search.Recursive
public import ShortGCD.Deterministic.Tail

@[expose] public section

/-! # A deterministic program matching the two leading charges

The program may depend on the cost cutoff `h`. It computes the gcd
on every input, and has a uniform bound on all pairs with `G ≤ h`.
The lower bound ranges over every finite deterministic recursive
program, and the upper bound already holds for tail recursion.
-/

namespace ShortGCD.Search
open Deterministic Register Recursive

variable {h k n : ℕ}

/-- A total deterministic program with one uniform remainder budget
for inputs up to a given generation cost. -/
def Achievable (h n : ℕ) : Prop :=
  ∃ F : Type, Finite F ∧ ∃ (ar : F → ℕ)
    (B : (f : F) → Set (Expr ar (ar f))) (e : Expr ar 2),
    (∀ f, ∃ t, B f = {t}) ∧
    ∀ a b, (∃ c, Eval B ![a,b] e c (Nat.gcd a b)) ∧
      ∀ c z, Eval B ![a,b] e c z → z = Nat.gcd a b ∧ (G a b ≤ h → c ≤ n)

theorem Achievable.lower (ha : Achievable h n) (hh : 0 < h) :
    W h + (level h).card ≤ n := by
  obtain ⟨F,_,ar,B,e,hb,hc⟩ := ha
  have ht : TotalAt B e 0 1 := by
    intro a b _ _ he
    rw [← he]
    exact (hc a b).1
  obtain ⟨a,b,_,_,_,he,⟨c,hr⟩,hm⟩ := recursive hb ht hh Nat.one_pos
  exact (hm _ _ hr).trans (((hc a b).2 _ _ hr).2 he.le)

theorem Achievable.weaken (ha : Achievable h n) (hh : k ≤ h) {m} (hn : n ≤ m) :
    Achievable k m := by
  obtain ⟨F,hF,ar,B,e,hb,hc⟩ := ha
  refine ⟨F,hF,ar,B,e,hb,fun a b => ⟨(hc a b).1,?_⟩⟩
  intro c z he
  obtain ⟨hz,ht⟩ := (hc _ _).2 c z he
  exact ⟨hz,fun hk => (ht (hk.trans hh)).trans hn⟩

/-- The budget when the final level has size parameter `h+2`, and
`2^k` bounds the number of terms to be sorted. -/
noncomputable def budget (h k : ℕ) :=
  2*W (h+2) + 2*W (h+1) + 2*k*(terms h).card + 4

namespace Context

def initial : Context where
  allowed p := 0 < p.2
  count := 2
  read i := if i = 1 then Prod.snd else Prod.fst
  size := le_rfl
  first := rfl
  second := rfl
  pos _ e := e

theorem solve (hk : (terms h).card ≤ 2^k) : initial.Solves (h+2) (budget h k) := by
  have he := (initial.generate hk).solves (h+2) ((terms (h+2)).card+2)
    (fun _ _ hr => finish hr)
  apply he.weaken
  unfold budget
  rw [terms_card (h+2)]
  have : W (h+2) = W (h+1) + (level (h+2)).card := W_succ (h+1)
  omega

lemma start (hs : initial.Solves h k) :
    ∃ t : Block, ∀ a b, ∀ s : Tape, s 0 = a → s 1 = b →
      ∃ c, Play fallback t s c (Nat.gcd a b) ∧ (G a b ≤ h → c ≤ k) := by
  obtain ⟨t,ht⟩ := hs
  refine ⟨.test 1 (.ret 0) t,fun a b s ha hb => ?_⟩
  rcases b.eq_zero_or_pos with rfl|hp
  · rw [Nat.gcd_zero_right,← ha]
    exact ⟨0,.yes hb (.ret ..),fun _ => Nat.zero_le _⟩
  have hw : initial.Loads (a,b) s := by
    intro i hi
    change i < 2 at hi
    interval_cases i
    · exact ha
    exact hb
  obtain ⟨c,hc,hl⟩ := ht (a,b) hp _ hw
  exact ⟨c,.no (hb.trans_ne hp.ne') hc,hl⟩

end Context

theorem registers (hk : (terms h).card ≤ 2^k) :
    ∃ w ≥ 2, ∃ P : Program w, P.Deterministic ∧
      ∀ a b, ∀ s : Tape, s 0 = a → s 1 = b →
        ∃ c, P.Returns (fun i => s i.val) c (Nat.gcd a b) ∧
          (G a b ≤ h+2 → c ≤ budget h k) := by
  obtain ⟨t,ht⟩ := Context.start (Context.solve hk)
  let L : Block.Layout := ⟨t,fallback⟩
  refine ⟨L.width,by unfold Block.Layout.width; omega,L.program,L.single,?_⟩
  intro a b s ha hb
  obtain ⟨c,hc,hl⟩ := ht a b s ha hb
  exact ⟨c,Play.returns (L := L) hc,hl⟩

lemma unique_eval {F : Type} {ar : F → ℕ} {B : (f : F) → Set (Expr ar (ar f))}
    {e : Expr ar 2} {a b i j x y : ℕ} (hb : ∀ f, ∃ e, B f = {e})
    (hx : Eval B ![a,b] e i x) (hy : Eval B ![a,b] e j y) : i = j ∧ x = y := by
  obtain ⟨_,h₁⟩ := Machine.Timed.of_steps (Machine.eval_iff_steps.mp hx)
  obtain ⟨_,h₂⟩ := Machine.Timed.of_steps (Machine.eval_iff_steps.mp hy)
  obtain ⟨c,t,hc,_,he⟩ := h₁.complete hb rfl h₂
  cases he with
  | refl => exact ⟨hc.symm,rfl⟩
  | cons step _ => exact (step.control_ne_nil rfl).elim

theorem achievable (hk : (terms h).card ≤ 2^k) : Achievable (h+2) (budget h k) := by
  obtain ⟨w,_,P,hP,hc⟩ := registers hk
  have hb := Tail.singleton P hP
  refine ⟨Tail.Sym P,inferInstance,arity w (Tail.Sym P),Tail.body P,Tail.entry P,hb,?_⟩
  intro a b
  obtain ⟨c,hr,ht⟩ := hc a b (fun i => if i = 1 then b else a) rfl rfl
  have he : Eval (Tail.body P) ![a,b] (Tail.entry P) c (Nat.gcd a b) :=
    Machine.eval_iff_steps.mpr ((Tail.run P ..).mpr hr)
  refine ⟨⟨c,he⟩,?_⟩
  intro j z hj
  obtain ⟨rfl,hz⟩ := unique_eval hb he hj
  exact ⟨hz.symm,ht⟩

/-- The optimum over deterministic algorithms, allowing the choice
of one algorithm for each generation cutoff. -/
noncomputable def optimum (h : ℕ) := sInf {n | Achievable h n}

theorem attainable (h : ℕ) : Achievable h (optimum h) := by
  have hx : ∃ n, Achievable h n := by
    have he : (terms h).card ≤ 2^(terms h).card := (Nat.lt_two_pow_self).le
    exact ⟨_,(achievable he).weaken (by omega) le_rfl⟩
  exact Nat.sInf_mem hx

theorem sandwich (hk : (terms h).card ≤ 2^k) :
    W (h+2) + (level (h+2)).card ≤ optimum (h+2) ∧ optimum (h+2) ≤ budget h k :=
  ⟨(attainable _).lower (by omega),Nat.sInf_le (s := {n | Achievable (h+2) n})
    (achievable hk)⟩

end ShortGCD.Search
