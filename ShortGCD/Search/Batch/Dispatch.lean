module

public import ShortGCD.Search.Batch.Decision
public import ShortGCD.Search.Tape.Random

@[expose] public section

/-! # Compiling a finite decision tree into a policy on transcripts
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Tape

/-- A run that actually returns, without an artificial deadline. -/
inductive Ends {w : ℕ} (P : Policy w) : ℕ → Store → ℕ → ℕ → Prop
  | give {n s i} : P.choose n s = .give i → Ends P n s 0 (s i)
  | ask {n s i j c z} : P.choose n s = .ask i j →
      Ends P (n+1) (push s n i j) c z → Ends P n s (c+1) z

variable {w n k c z i j : ℕ} {P : Policy w} {s u : Store}

theorem Ends.observe_eq (e : Ends P n s c z) (g m : ℕ) :
    observe P g m n s = (n + min c m, if c < m then z else g) := by
  induction e generalizing m with
  | give he =>
    cases m with
    | zero => simp [observe]
    | succ m => simp [observe,he]
  | @ask n s i j c z he _ ih =>
    cases m with
    | zero => simp [observe]
    | succ m =>
      simp only [observe,he,ih,Nat.succ_lt_succ_iff]
      congr 1
      omega

def legal (i j : ℕ) (s : Store) : Action :=
  if s j = 0 then .give i else .ask i j

/-- d Euclidean steps have elapsed since the fallback started.
The current dividend and divisor are determined by d and the starting
location k, independently of any quotients. -/
def ordinaryAt : ℕ → ℕ → ℕ → ℕ → Store → Action
  | 0,_,i,j,s => legal i j s
  | d+1,k,_,j,s => ordinaryAt d (k+1) j k s

/-- Recompute the location in the tree from the full transcript.
Every test on the way to the current node uses earlier locations. -/
def dispatch : {k : ℕ} → Tree w k → ℕ → Store → Action
  | _,.ret i,_,_ => .give i
  | k,.mod i j q,n,s => if n+2 = k then legal i j s else dispatch q n s
  | _,.test i q r,n,s => if s i = 0 then dispatch q n s else dispatch r n s
  | _,.lt _ i j q r,n,s => if s i < s j then dispatch q n s else dispatch r n s
  | k,.euclid,n,s => ordinaryAt (n+2-k) k 0 1 s

lemma zero (h : obs w s u) (i) : s i = 0 ↔ u i = 0 := by
  unfold obs at h
  split at h
  · exact h.zero i
  exact h i

lemma ordinary_stable (h : obs w s u) (d k i j : ℕ) :
    ordinaryAt d k i j s = ordinaryAt d k i j u := by
  induction d generalizing k i j with
  | zero => simp only [ordinaryAt,legal,zero h]
  | succ _ ih => exact ih _ _ _

lemma dispatch_stable (h : obs w s u) (q : Tree w k) (n : ℕ) :
    dispatch q n s = dispatch q n u := by
  induction q with
  | ret => rfl
  | mod _ _ _ ih => simp only [dispatch,legal,zero h,ih]
  | test _ _ _ i₁ i₂ => simp only [dispatch,zero h,i₁,i₂]
  | lt hw _ _ _ _ i₁ i₂ =>
    have ha : Agree s u := by simpa only [obs,ite_eq_left hw] using h
    simp only [dispatch,ha.lt,i₁,i₂]
  | euclid => exact ordinary_stable h _ _ _ _

lemma legal_ok (a b : ℕ) (he : legal a b s = .ask i j) : 0 < s j := by
  unfold legal at he
  split at he
  · contradiction
  next hn =>
    have := (Action.ask.inj he).2
    exact this ▸ Nat.pos_of_ne_zero hn

lemma ordinary_ok (d k a b : ℕ) (he : ordinaryAt d k a b s = .ask i j) : 0 < s j := by
  induction d generalizing k a b with
  | zero => exact legal_ok _ _ he
  | succ _ ih => exact ih _ _ _ he

lemma dispatch_ok (q : Tree w k) (he : dispatch q n s = .ask i j) : 0 < s j := by
  induction q with
  | ret => simp [dispatch] at he
  | mod _ _ _ ih =>
    rw [dispatch] at he
    split at he
    · exact legal_ok _ _ he
    exact ih he
  | test _ _ _ i₁ i₂ | lt _ _ _ _ _ i₁ i₂ =>
    rw [dispatch] at he
    split at he
    · exact i₁ he
    exact i₂ he
  | euclid => exact ordinary_ok _ _ _ _ he

def Tree.policy (q : Tree w 2) : Policy w where
  choose := dispatch q
  stable n {_ _} h := dispatch_stable h q n
  valid _ _ _ _ he := dispatch_ok q he

end Batch

end ShortGCD.Search
