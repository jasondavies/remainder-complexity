module

public import ShortGCD.Search.Query

@[expose] public section

/-! # Exact minimax search with free order observations

Evaluate the non-input terms once each in dependency order.
Knowing the promise `G ≤ h`, the least positive available value
afterwards is the answer. We supply a legal query strategy even on
inputs outside the promise.
-/

namespace ShortGCD.Search.Query
open Finset

variable {a b i j n h x y : ℕ} {S V : Finset ℕ}

/-- A symmetric remainder for constructing one term per unordered
pair of subterms. Zero propagates to zero. -/
def combine (x y : ℕ) : ℕ :=
  if min x y = 0 then 0 else max x y % min x y

lemma combine_comm (x y : ℕ) : combine x y = combine y x := by
  rw [combine,combine,min_comm,max_comm]

lemma combine_of_lt (h : y < x) (hy : 0 < y) : combine x y = x % y := by
  simp [combine,min_eq_right h.le,max_eq_left h.le,hy.ne']

def eval (a b i : ℕ) : ℕ :=
  if _h : i ≤ 1 then (if i = 0 then a else b) else
  combine (eval a b (Nat.unpair (i-2)).1) (eval a b (Nat.unpair (i-2)).2)
termination_by i
decreasing_by
  · have := Nat.unpair_left_le (i-2)
    omega
  · have := Nat.unpair_right_le (i-2)
    omega

@[simp] lemma eval_zero (a b : ℕ) : eval a b 0 = a := by rw [eval]; simp
@[simp] lemma eval_one (a b : ℕ) : eval a b 1 = b := by rw [eval]; simp

lemma eval_node (a b i j : ℕ) :
    eval a b (node i j) = combine (eval a b i) (eval a b j) := by
  rw [eval,dite_eq_right (node_gt_one i j).not_ge]
  simp [node]

/-- Label each new positive value of a derivation by an unordered
term. The set of subterms used grows by at most one per step. -/
lemma label (hd : Derives {a,b} n V) :
    ∃ S, History n S ∧ ∀ x ∈ V, 0 < x → ∃ i ∈ S, eval a b i = x := by
  induction hd with
  | refl =>
    refine ⟨_,History.start,?_⟩
    intro x hx _
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨0,by simp,eval_zero ..⟩
    exact ⟨1,by simp,(eval_one ..).trans (mem_singleton.mp hx).symm⟩
  | @step V n x y _ hx hy hp ih =>
    obtain ⟨S,hs,hV⟩ := ih
    by_cases ht : x%y = 0 ∨ x%y = x
    · refine ⟨S,hs.mono (Nat.le_succ _),?_⟩
      intro z hz hz'
      rcases mem_insert.mp hz with rfl|hz
      · rcases ht with ht|ht
        · omega
        rw [ht] at hz' ⊢
        exact hV _ hx hz'
      exact hV _ hz hz'
    have hl : y < x := by
      by_contra! h
      rcases h.eq_or_lt with rfl|h
      · simp at ht
      exact ht (.inr (Nat.mod_eq_of_lt h))
    obtain ⟨i,hi,ei⟩ := hV _ hx (hp.trans hl)
    obtain ⟨j,hj,ej⟩ := hV _ hy hp
    have ex : ∃ u ∈ S, ∃ v ∈ S, u < v ∧ eval a b (node u v) = x%y := by
      rcases lt_trichotomy i j with h|rfl|h
      · exact ⟨i,hi,j,hj,h,by rw [eval_node,ei,ej,combine_of_lt hl hp]⟩
      · omega
      exact ⟨j,hj,i,hi,h,by rw [eval_node,ei,ej,combine_comm,combine_of_lt hl hp]⟩
    obtain ⟨u,hu,v,hv,h,he⟩ := ex
    refine ⟨_,hs.push hu hv h,?_⟩
    intro z hz hz'
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨_,mem_insert_self ..,he⟩
    obtain ⟨i,hi,ei⟩ := hV _ hz hz'
    exact ⟨i,mem_insert_of_mem hi,ei⟩

/-- If an operand vanishes, use input 1 (the second input) as
a safe positive divisor for a redundant zero-producing call. -/
def query (i j : ℕ) : Command where
  ask s := (node i j, if s i = 0 then (i,1) else if s j = 0 then (j,1)
             else if s i < s j then (j,i) else (i,j))
  stable := by
    intro s t h
    simp only [h.zero,h.lt]

lemma query_legal (s : Store) (hs : 0 < s 1) : (query i j).legal s := by
  simp only [Command.legal,query]
  split_ifs <;> simp only <;> omega

lemma query_step (s : Store) (i j : ℕ) :
    (query i j).step s = Function.update s (node i j) (combine (s i) (s j)) := by
  simp only [Command.step,query]
  by_cases hi : s i = 0
  · simp [hi,combine]
  by_cases hj : s j = 0
  · simp [hi,hj,combine]
  rcases lt_or_ge (s i) (s j) with h|h
  · simp [combine,hi,hj,h,min_eq_left h.le,max_eq_right h.le]
  · simp [combine,hi,hj,h.not_gt,min_eq_right h,max_eq_left h]

/-- Execute a fixed list of queries for every pair of inputs. -/
lemma schedule (hs : Closed S) :
    ∃ p : List Command, p.length+2 = S.card ∧
      ∀ a b, 0 < b → Legal (init a b) p ∧
        ∀ i ∈ S, run (init a b) p i = eval a b i := by
  refine hs.induction (P := fun S => ∃ p : List Command, p.length+2 = S.card ∧
      ∀ a b, 0 < b → Legal (init a b) p ∧
        ∀ i ∈ S, run (init a b) p i = eval a b i) ?_ ?_
  · refine ⟨[],by simp,fun a b _ => ⟨trivial,?_⟩⟩
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [init,run]
  · rintro S hs i hi j hj _ hx ⟨p,hp,hr⟩
    refine ⟨p ++ [query i j],?_,?_⟩
    · rw [card_insert_of_notMem hx,List.length_append,List.length_singleton]
      omega
    intro a b hb
    obtain ⟨hl,hs'⟩ := hr a b hb
    refine ⟨(legal_append ..).mpr ⟨hl,query_legal _ ?_,trivial⟩,?_⟩
    · rwa [hs' 1 hs.right,eval_one]
    intro k hk
    rw [run_append,run,run,query_step,hs' _ hi,hs' _ hj,← eval_node]
    rcases mem_insert.mp hk with rfl|hk
    · exact Function.update_self ..
    rw [Function.update_of_ne (show k ≠ node i j from fun he => hx (he ▸ hk))]
    exact hs' _ hk

theorem upper (h : ℕ) :
    ∃ p : List Command, p.length = W h ∧
      ∀ a b, 0 < b → Legal (init a b) p ∧
        (G a b ≤ h → ∃ i ∈ terms h, run (init a b) p i = Nat.gcd a b) := by
  obtain ⟨p,hp,hr⟩ := schedule (terms_closed h)
  rw [terms_card] at hp
  refine ⟨p,by omega,?_⟩
  intro a b hb
  obtain ⟨hl,he⟩ := hr a b hb
  refine ⟨hl,fun hc => ?_⟩
  obtain ⟨n,V,hn,hd,hg⟩ := generates_G a b
  obtain ⟨S,hs,hV⟩ := label hd
  obtain ⟨i,hi,ei⟩ := hV _ hg (Nat.gcd_pos_of_pos_right a hb)
  have hi' := mem_terms.mpr ⟨S,hs.mono (hn.trans hc),hi⟩
  exact ⟨i,hi',(he i hi').trans ei⟩

theorem multiple (p : List Command) (s : Store) {g : ℕ}
    (hd : ∀ i, g ∣ s i) : ∀ i, g ∣ run s p i := by
  induction p generalizing s with
  | nil => exact hd
  | cons q p ih =>
    rw [run]
    apply ih
    intro i
    simp only [Command.step,Function.update_apply]
    split
    · exact (Nat.dvd_mod_iff (hd _)).mpr (hd _)
    · exact hd _

/-- With free order, returning the gcd is equivalent to generating it.
A budget of `W h` queries is both necessary and sufficient, even if
both inputs must exceed an arbitrary threshold. -/
theorem minimax (h n B : ℕ) :
    (∃ p : List Command, p.length ≤ n ∧ ∀ a b, b < a → B < b → G a b ≤ h →
      Legal (init a b) p ∧ ∃ i, run (init a b) p i = Nat.gcd a b) ↔ W h ≤ n := by
  constructor
  · rintro ⟨p,hp,hc⟩
    by_contra! hl
    obtain ⟨a,b,hab,hb,hg,he,hm⟩ := hard p (hp.trans_lt hl) B Nat.one_pos
    obtain ⟨i,hi⟩ := (hc a b hab hb he.le).2
    exact hm _ (hi.trans hg)
  · intro hn
    obtain ⟨p,hp,hr⟩ := upper h
    refine ⟨p,hp.le.trans hn,fun a b _ hb he => ?_⟩
    obtain ⟨hl,hg⟩ := hr a b (by omega)
    obtain ⟨i,_,hi⟩ := hg he
    exact ⟨hl,i,hi⟩

/-- After the universal schedule the answer can be read by a
finite scan of the term locations, using only order and zero tests. -/
theorem least_positive (h : ℕ) :
    ∃ p : List Command, p.length = W h ∧
      ∀ a b, 0 < b → Legal (init a b) p ∧ (G a b ≤ h →
        IsLeast {x | 0 < x ∧ ∃ i ∈ terms h, run (init a b) p i = x} (Nat.gcd a b)) := by
  obtain ⟨p,hp,hr⟩ := upper h
  refine ⟨p,hp,fun a b hb => ⟨(hr a b hb).1,fun he =>
    ⟨⟨Nat.gcd_pos_of_pos_right a hb,(hr a b hb).2 he⟩,?_⟩⟩⟩
  rintro _ ⟨hx,i,_,rfl⟩
  apply Nat.le_of_dvd hx
  apply multiple
  intro j
  unfold init
  split
  · exact Nat.gcd_dvd_left ..
  · exact Nat.gcd_dvd_right ..

theorem exact_level (h n B : ℕ) {g : ℕ} (hg : 0 < g) :
    (∃ p : List Command, p.length ≤ n ∧ ∀ a b, b < a → B < b →
      Nat.gcd a b = g → G a b = h →
        Legal (init a b) p ∧ ∃ i, run (init a b) p i = g) ↔ W h ≤ n := by
  constructor
  · rintro ⟨p,hp,hc⟩
    by_contra! hl
    obtain ⟨a,b,hab,hb,hg,he,hm⟩ := hard p (hp.trans_lt hl) B hg
    obtain ⟨i,hi⟩ := (hc a b hab hb hg he).2
    exact hm _ hi
  · intro hn
    obtain ⟨p,hp,hr⟩ := (minimax h n B).mpr hn
    refine ⟨p,hp,fun a b hab hb he hh => ?_⟩
    rw [← he]
    exact hr a b hab hb hh.le

end ShortGCD.Search.Query
