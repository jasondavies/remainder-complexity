module

public import ShortGCD.Search.Rename

@[expose] public section

/-! # Adaptive remainder queries with all order information for free

All locations initially hold copies of the inputs. Each query
chooses a destination and two operands. Any choice based on the
full order and the results of tests for zero and one is allowed.
A query strategy with a known time budget can retain its whole
transcript by always writing to fresh locations.
-/

namespace ShortGCD.Search.Query
open Finset

abbrev Store := ℕ → ℕ

def init (a b : ℕ) : Store := fun i => if i = 0 then a else b

structure Agree (s t : Store) : Prop where
  zero : ∀ i, s i = 0 ↔ t i = 0
  one : ∀ i, s i = 1 ↔ t i = 1
  lt : ∀ i j, s i < s j ↔ t i < t j

structure Command where
  ask : Store → ℕ × ℕ × ℕ
  stable : ∀ {s t}, Agree s t → ask s = ask t

def Command.step (q : Command) (s : Store) : Store :=
  let a := q.ask s
  Function.update s a.1 (s a.2.1 % s a.2.2)

def Command.legal (q : Command) (s : Store) : Prop :=
  0 < s (q.ask s).2.2

def run (s : Store) : List Command → Store
  | [] => s
  | q::qs => run (q.step s) qs

def Legal (s : Store) : List Command → Prop
  | [] => True
  | q::qs => q.legal s ∧ Legal (q.step s) qs

lemma run_append (s : Store) (p q : List Command) :
    run s (p++q) = run (run s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

lemma legal_append (s : Store) (p q : List Command) :
    Legal s (p++q) ↔ Legal s p ∧ Legal (run s p) q := by
  induction p generalizing s with
  | nil => simp [Legal,run]
  | cons _ _ ih => simp only [List.cons_append,Legal,run,ih,and_assoc]

variable {T g d n h a b i j : ℕ} {s : Store} {S : Finset ℕ} {C : Chart T 0 g}

/-- If none of the codes in the history is exceptional, even an
adaptive query sequence behaves identically after relabeling. -/
theorem simulate (hs : History n S) (hv : ∀ i, C.Holds S (s i))
    (p : List Command) (ht : n+p.length ≤ T) :
    ∃ U, History (n+p.length) U ∧ S ⊆ U ∧
      (∀ i, C.Holds U (run s p i)) ∧
      ∀ {d}, ∀ D : Chart T d g, d ∉ U →
        run (C.rename D ∘ s) p = C.rename D ∘ run s p := by
  induction p generalizing n s S with
  | nil => exact ⟨S,hs,subset_rfl,hv,fun _ _ => rfl⟩
  | cons q p ih =>
    rw [List.length_cons,← Nat.add_assoc,show n+p.length+1 = n+1+p.length by omega] at ht ⊢
    have hn : n < T := by omega
    obtain ⟨V,hV,hsV,hrem,hmap⟩ :=
      Chart.extend hs hn (hv (q.ask s).2.1) (hv (q.ask s).2.2)
    have hv' (i) : C.Holds V (q.step s i) := by
      simp only [Command.step,Function.update_apply]
      split
      · exact hrem
      · exact (hv _).mono hsV
    obtain ⟨U,hU,hVU,hr,hm⟩ := ih hV hv' ht
    refine ⟨U,hU,hsV.trans hVU,hr,?_⟩
    intro d D hd
    have ha : Agree (C.rename D ∘ s) s :=
      ⟨fun i => (hv i).zero D hs hn.le,fun i => (hv i).one D hs hn.le,
        fun i j => (hv i).lt D (hv j) hs hn.le⟩
    have he : q.step (C.rename D ∘ s) = C.rename D ∘ q.step s := by
      ext i
      simp only [Command.step,q.stable ha,Function.comp_apply,Function.update_apply]
      split
      · exact (hmap D (fun e => hd (hVU e))).symm
      · rfl
    rw [run,run,he,hm D hd]

/-- A single history accounts for all successes up to the deadline.
We even allow invalid queries with `x % 0 = x` for this lower bound. -/
theorem exceptions (p : List Command) (ht : p.length ≤ T) (hg : 0 < g) :
    ∃ S, History p.length S ∧ ∀ d, ∀ D : Chart T d g,
      (∃ i, run (init (D.val 0) (D.val 1)) p i = g) → d ∈ S := by
  obtain ⟨C,_⟩ := chart T 0 0 hg
  have hv (i) : C.Holds {0,1} (init (C.val 0) (C.val 1) i) := by
    unfold init
    split
    · exact .inr ⟨0,by simp,rfl⟩
    · exact .inr ⟨1,by simp,rfl⟩
  obtain ⟨S,hs,_,hr,hm⟩ := simulate History.start hv p (by simpa)
  rw [zero_add] at hs
  refine ⟨S,hs,?_⟩
  rintro d D ⟨i,hi⟩
  by_contra hd
  have he : C.rename D ∘ init (C.val 0) (C.val 1) = init (D.val 0) (D.val 1) := by
    ext j
    simp only [Function.comp_apply,init]
    split
    · exact C.rename_code D (Nat.zero_le _)
    · exact C.rename_code D (cap_ge _)
  rw [← he,hm D hd] at hi
  exact ((hr i).transfer D hs ht).ne hs ht hi

/-- Worst case even for prescribed gcd and prescribed generation cost,
and with a lower cutoff on the size of the inputs. -/
theorem hard (p : List Command) (hl : p.length < W h) (B : ℕ) (hg : 0 < g) :
    ∃ a b, b < a ∧ B < b ∧ Nat.gcd a b = g ∧ G a b = h ∧
      ∀ i, run (init a b) p i ≠ g := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun he => by simp [he] at hl
  obtain ⟨S,hs,hc⟩ := exceptions p hl.le hg
  obtain ⟨d,hd,hd'⟩ := missed hs hl
  obtain ⟨D,hD⟩ := chart (W h) d B hg
  obtain ⟨V,hv,he⟩ := mem_level.mp hd
  refine ⟨_,_,D.input_lt,hD,D.gcd,?_,fun i hi => hd' (hc d D ⟨i,hi⟩)⟩
  rw [exact_cost D (level_gt hd hh) hv (by have := h_le_W h; omega),he]
  omega

end ShortGCD.Search.Query
