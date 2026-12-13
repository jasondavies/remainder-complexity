module

public import ShortGCD.Search.Batch.Dispatch

@[expose] public section

/-! # Matching the decision runs and the transcript model
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Tape TotalGuess

variable {w n k c z i j : ℕ} {P : Policy w} {s u : Store} {q : Tree w k}

/-- The two policies agree for all continuations of the current
observable history. -/
def From (P : Policy w) (n : ℕ) (s : Store) (next : ℕ → Store → Action) :=
  ∀ m, n ≤ m → ∀ u : Store, (∀ i < n+2, u i = s i) → P.choose m u = next m u

lemma past {a b : ℕ} (h : ∀ i < n+1+2, u i = push s n a b i) :
    ∀ i < n+2, u i = s i := by
  intro i hi
  rw [h i (by omega),push,update_of_ne hi.ne]

lemma follow_ordinary {i j n : ℕ} {s : Store} (hj : j < n+2)
    (he : From P n s (fun m => ordinaryAt (m+2-(n+2)) (n+2) i j)) :
    Ends P n s (divisions (s i) (s j)) (Nat.gcd (s i) (s j)) := by
  have here := he n le_rfl s (fun _ _ => rfl)
  simp only [Nat.sub_self,ordinaryAt,legal] at here
  by_cases hz : s j = 0
  · rw [ite_eq_left hz] at here
    rw [hz,divisions_zero,Nat.gcd_zero_right]
    exact .give here
  rw [ite_eq_right hz] at here
  have hn : From P (n+1) (push s n i j)
      (fun m => ordinaryAt (m+2-(n+1+2)) (n+1+2) j (n+2)) := by
    intro m hm u hu
    rw [he m (by omega) u (past hu)]
    simp only [show m+2-(n+2) = m+2-(n+1+2)+1 by omega,ordinaryAt]
  have h₁ : push s n i j j = s j := update_of_ne hj.ne _ _
  have h₂ : push s n i j (n+2) = s i%s j := by simp [push]
  have hr := follow_ordinary (show n+2 < n+1+2 by omega) hn
  rw [h₁,h₂,gcd_step] at hr
  rw [divisions_step _ hz]
  exact .ask here hr
termination_by s j
decreasing_by exact h₂.trans_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hz))

theorem Exec.ends (e : Exec q s c z) (hk : k = n+2) (he : From P n s (dispatch q)) :
    Ends P n s c z := by
  induction e generalizing n with
  | ret i s =>
    have ht := he n le_rfl s (fun _ _ => rfl)
    rw [dispatch] at ht
    exact .give ht
  | @mod k c z s i j t hp _ ih =>
    subst k
    have ht := he n le_rfl s (fun _ _ => rfl)
    rw [dispatch,ite_eq_left rfl,legal,ite_eq_right hp.ne'] at ht
    refine .ask ht (ih (n:=n+1) rfl ?_)
    intro m hm u hu
    rw [he m (by omega) u (past hu),dispatch,ite_eq_right (by omega)]
  | @yes k c z s i t f hz _ ih =>
    apply ih hk
    intro m hm u hu
    rw [he m hm u hu,dispatch,hu _ (i.isLt.trans_eq hk),ite_eq_left hz]
  | @no k c z s i t f hz _ ih =>
    apply ih hk
    intro m hm u hu
    rw [he m hm u hu,dispatch,hu _ (i.isLt.trans_eq hk),ite_eq_right hz]
  | @left k c z s i j t f hw hl _ ih =>
    apply ih hk
    intro m hm u hu
    rw [he m hm u hu,dispatch,hu _ (i.isLt.trans_eq hk),hu _ (j.isLt.trans_eq hk),ite_eq_left hl]
  | @right k c z s i j t f hw hl _ ih =>
    apply ih hk
    intro m hm u hu
    rw [he m hm u hu,dispatch,hu _ (i.isLt.trans_eq hk),hu _ (j.isLt.trans_eq hk),
      ite_eq_right hl.not_gt]
  | euclid =>
    apply follow_ordinary (by omega)
    intro m hm u hu
    rw [he m hm u hu,dispatch,hk]

theorem Exec.policy {q : Tree w 2} (e : Exec q s c z) : Ends q.policy 0 s c z :=
  e.ends rfl (fun _ _ _ _ => rfl)

theorem Exec.trial {q : Tree w 2} {a b : ℕ} (e : Exec q (init a b) c z) (T : ℕ) :
    Tape.trial q.policy T a b = (min c T, if c < T then z else a.gcd b) := by
  simp only [Tape.trial,e.policy.observe_eq,zero_add]

lemma Exec.unique {q : Tree w 2} {r t : ℕ} (e : Exec q s c z) (f : Exec q s r t) :
    c = r ∧ z = t := by
  have h := (e.policy.observe_eq 0 (c+r+1)).symm.trans (f.policy.observe_eq _ _)
  simpa only [ite_eq_left (show c < c+r+1 by omega),ite_eq_left (show r < c+r+1 by omega),
    min_eq_left (show c ≤ c+r+1 by omega),min_eq_left (show r ≤ c+r+1 by omega),
    zero_add,Prod.mk.injEq] using h

end Batch

end ShortGCD.Search
