module

public import ShortGCD.Search.Probe
public import ShortGCD.Search.Transport

@[expose] public section

/-! # A worst-case search lower bound on the recursive machine

We follow one terminating computation on the chart with no
exception. Up to any deadline, all but the tested candidates
still force the same zero-test outcomes. Only tests against
divisors carrying a candidate count toward the second charge.
-/

namespace ShortGCD.Search
open Recursive Recursive.Machine Transport

variable {F : Type} {ar : F → ℕ} {B : (f : F) → Set (Expr ar (ar f))}
variable {s t : State ar} {g T c n h q : ℕ} {S L : Finset ℕ} {C : Chart T 0 g}

lemma cost_one (he : Step B s 1 t) (hw : Within (C.Holds S) s)
    (hs : Record h n S L) (ht : n < T) :
    ∃ U L', Record h (n+1) U L' ∧ L ⊆ L' ∧ Within (C.Holds U) t ∧
      ∀ d ∈ level h, ∀ D : Chart T d g, d ∉ L' →
        Step B (map (C.shift D h) s) 1 (map (C.shift D h) t) := by
  cases he with
  | rem x y hp cs vs =>
    have hx : C.Holds S x := hw.2 (.nat x) (by simp)
    have hy : C.Holds S y := hw.2 (.nat y) (by simp)
    obtain ⟨U,L',hr,hsu,hl,hv,hm⟩ := Chart.probe hs ht hx hy hp
    refine ⟨U,L',hr,hl,?_,?_⟩
    · have hw' := hw.mono (Q := C.Holds U) (fun _ hh => hh.mono hsu)
      simp only [Within,List.forall_mem_cons] at hw' ⊢
      exact ⟨hw'.1.2,hv,hw'.2.2.2⟩
    intro d hd D hne
    have hpos : 0 < C.shift D h y :=
      Nat.pos_of_ne_zero (mt (hy.shift_zero_iff D h hs.toHistory ht.le).mp hp.ne')
    simp only [map,List.map_cons,instr,value,hm d hd D hne]
    exact .rem _ _ hpos _ _

lemma exists_one (he : Step B s 1 t) (hw : Within (C.Holds S) s)
    (hs : Record h n S L) (ht : n ≤ T) {d : ℕ} (D : Chart T d g) :
    ∃ u, Step B (map (C.shift D h) s) 1 u := by
  cases he with
  | rem x y hp cs vs =>
    have hy : C.Holds S y := hw.2 (.nat y) (by simp)
    have hpos : 0 < C.shift D h y :=
      Nat.pos_of_ne_zero (mt (hy.shift_zero_iff D h hs.toHistory ht).mp hp.ne')
    exact ⟨_,.rem (C.shift D h x) _ hpos _ _⟩

lemma track (hb : ∀ f, ∃ e, B f = {e}) (hr : Steps B s c t)
    (he : t = ⟨[],[.nat g]⟩)
    (hw : Within (C.Holds S) s) (hs : Record h n S L) (hn : n < q) (ht : q ≤ T) :
    ∃ U L', Record h (q-1) U L' ∧ L ⊆ L' ∧
      ∀ d ∈ level h, ∀ D : Chart T d g, d ∉ L' →
        ∀ k z, Steps B (map (C.shift D h) s) k ⟨[],[.nat z]⟩ → q ≤ n+k := by
  induction hr generalizing n S L with
  | refl =>
    subst_vars
    have hg : C.Holds S g := hw.2 (.nat g) (by simp)
    exact (hg.ne hs.toHistory (by omega) rfl).elim
  | @cons s t u c l step _ ih =>
    have hcost : c = 0 ∨ c = 1 := by cases step <;> simp
    rcases hcost with rfl|rfl
    · obtain ⟨U,L',hr,hl,hm⟩ := ih he (zero step hw) hs hn
      refine ⟨_,_,hr,hl,?_⟩
      intro d hd D hne k z hk
      have mapped := transport step hw
        (φ := C.shift D h) (fun _ hx => hx.shift_zero_iff D h hs.toHistory (by omega))
      obtain ⟨i,hi,hi'⟩ := consume hb mapped hk
      have := hm d hd D hne i z hi'
      omega
    by_cases hq : n+1 < q
    · obtain ⟨V,L₁,hr,hl,hv,hm⟩ := cost_one step hw hs (by omega)
      obtain ⟨U,L',hu,hL,hf⟩ := ih he hv hr hq
      refine ⟨_,_,hu,hl.trans hL,?_⟩
      intro d hd D hne k z hk
      have mapped := hm d hd D (fun e => hne (hL e))
      obtain ⟨i,hi,hi'⟩ := consume hb mapped hk
      have := hf d hd D hne i z hi'
      omega
    refine ⟨S,L,by rwa [show q-1 = n by omega],Finset.Subset.refl _,?_⟩
    intro d _ D _ k z hk
    obtain ⟨_,hm⟩ := exists_one step hw hs (by omega) D
    obtain ⟨i,hi,_⟩ := consume hb hm hk
    omega

variable {e : Expr ar 2} {A : ℕ}

/-- A promise only on the common content and the input range
already suffices. The bodies may use arbitrary nested calls. -/
def TotalAt (B : (f : F) → Set (Expr ar (ar f))) (e : Expr ar 2) (A g : ℕ) :=
  ∀ a b, b < a → A < b → Nat.gcd a b = g → ∃ k, Eval B ![a,b] e k g

theorem tests (hb : ∀ f, ∃ e, B f = {e}) (hc : TotalAt B e A g)
    (hh : 0 < h) (hg : 0 < g) (hq : 0 < q) (ht : q ≤ T) :
    ∃ S L, Record h (q-1) S L ∧
      ∀ d ∈ level h, ∀ D : Chart T d g, d ∉ L →
        ∀ k z, Eval B ![D.val 0,D.val 1] e k z → q ≤ k := by
  obtain ⟨C,hC⟩ := chart T 0 A hg
  obtain ⟨k,hk⟩ := hc _ _ C.input_lt hC C.gcd
  have hw : Within (C.Holds {0,1}) (ar := ar) ⟨[.eval (.mk ![C.val 0,C.val 1] e)],[]⟩ := by
    simp only [Within,List.forall_mem_cons,ctrl,closed]
    refine ⟨⟨?_,by simp⟩,by simp⟩
    intro i
    fin_cases i
    · exact .inr ⟨0,by simp,rfl⟩
    · exact .inr ⟨1,by simp,rfl⟩
  obtain ⟨S,L,hs,_,hm⟩ := track hb (eval_iff_steps.mp hk) rfl hw (Record.start h) hq ht
  refine ⟨_,_,hs,?_⟩
  intro d hd D hne k z hr
  have hmap : C.shift D h ∘ ![C.val 0,C.val 1] = ![D.val 0,D.val 1] := by
    funext i
    fin_cases i
    · exact C.shift_left D hd hh
    · exact C.shift_right D hd hh
  have hl := hm d hd D hne k z
  simp only [map,List.map_cons,List.map_nil,instr,relabel,hmap,zero_add] at hl
  exact hl (eval_iff_steps.mp hr)

/-- **Search lower bound on the recursive machine.**
The first charge counts all terms up to size `h`. The second
counts all terms at size exactly `h`, each of which must be tested.
The result holds for every lower cutoff on the input size. -/
theorem recursive (hb : ∀ f, ∃ e, B f = {e}) (hc : TotalAt B e A g)
    (hh : 0 < h) (hg : 0 < g) :
    ∃ a b, b < a ∧ A < b ∧ Nat.gcd a b = g ∧ G a b = h ∧
      (∃ k, Eval B ![a,b] e k g) ∧
      ∀ k z, Eval B ![a,b] e k z → W h + (level h).card ≤ k := by
  let T := W h + (level h).card
  have ht : h ≤ T := (h_le_W h).trans (Nat.le_add_right ..)
  obtain ⟨S,L,hs,hm⟩ := tests hb hc hh hg (hh.trans_le ht) le_rfl
  obtain ⟨d,hd,hne⟩ := hs.missed (Nat.sub_lt (hh.trans_le ht) Nat.one_pos)
  obtain ⟨D,hD⟩ := chart T d A hg
  obtain ⟨V,hv,he⟩ := mem_level.mp hd
  refine ⟨_,_,D.input_lt,hD,D.gcd,?_,hc _ _ D.input_lt hD D.gcd,hm d hd D hne⟩
  rw [exact_cost D (level_gt hd hh) hv (by omega),he]
  omega

theorem factorial (hb : ∀ f, ∃ e, B f = {e}) (hc : TotalAt B e A g)
    (hh : 0 < h) (hg : 0 < g) :
    ∃ a b, b < a ∧ A < b ∧ Nat.gcd a b = g ∧ G a b = h ∧
      ∃ k, Eval B ![a,b] e k g ∧ 2*h.factorial ≤ k := by
  obtain ⟨a,b,hab,ha,he,hG,⟨k,hk⟩,hm⟩ := recursive hb hc hh hg
  refine ⟨a,b,hab,ha,he,hG,k,hk,?_⟩
  have := hm _ _ hk
  have := level_factorial h
  have := factorial_lower hh
  omega

end ShortGCD.Search
