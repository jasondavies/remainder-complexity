module

public import ShortGCD.TC.Ballot

@[expose] public section

/-! # Assigning repeated and complemented votes in a single threshold level
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {B d e k n m t w : ℕ}
  {f g : X → Prop} {u : α → X → Prop}

def holds (v : X → Row w) (f : X → ℕ) :=
  ∃ i : Fin w, ∀ x, v x i = f x

def flag (P : Prop) := if P then 1 else 0

def shows (v : X → Row w) (f : X → Prop) := holds v (fun x => flag (f x))

def available (A : Context X) (v : X → Row w) :=
  ∀ f, A.input f → holds v f

variable {v : X → Row w}

lemma flag_one {a : ℕ} (h : a ≤ 1) : flag (a = 1) = a := by
  unfold flag
  split <;> omega

lemma vote_flag (s : Bool) (P : Prop) :
    (if flag P = 0 then (!s).toNat else s.toNat) = vote s P := by
  by_cases h : P <;> simp [vote,flag,h]

variable [Fintype α]

def tallyAt (loc : α → Fin w) (s : α → Bool) (j : Fin w) :=
  ∑ i, if loc i = j then (s i).toNat else 0

theorem tallyAt_sum (loc : α → Fin w) (s : α → Bool) :
    ∑ j, (tallyAt loc s j + tallyAt loc (fun i => !(s i)) j) = Fintype.card α := by
  unfold tallyAt
  simp only [← sum_add_distrib]
  rw [sum_comm]
  have hh (i) : (∑ j, ((if loc i = j then (s i).toNat else 0) +
      (if loc i = j then (!s i).toNat else 0))) = 1 := by
    cases h : s i <;> simp
  simp only [hh,sum_const,card_univ,smul_eq_mul,mul_one]

def assigned (loc : α → Fin w) (s : α → Bool) (q : ℕ)
    (hw : Fintype.card α ≤ w) (hq : q ≤ w+1) : Gate w where
  yes := tallyAt loc s
  no := tallyAt loc (fun i => !(s i))
  quota := ⟨q,by omega⟩
  fan := (tallyAt_sum loc s).trans_le hw

theorem poll (loc : α → Fin w) (s : α → Bool) (q : ℕ)
    (hw : Fintype.card α ≤ w) (hq : q ≤ w+1) (v : Row w) :
    (assigned loc s q hw hq).poll v =
      ∑ i, if v (loc i) = 0 then (!(s i)).toNat else (s i).toNat := by
  let f (i : α) (j : Fin w) :=
    if loc i = j then (if v j = 0 then (!(s i)).toNat else (s i).toNat) else 0
  have he (j) : (assigned loc s q hw hq).vote j (v j) = ∑ i, f i j := by
    by_cases h : v j = 0 <;> simp [Gate.vote,h,assigned,tallyAt,f]
  unfold Gate.poll
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [f]

theorem realize (hu : ∀ i, shows v (u i)) (s : α → Bool) (q : ℕ)
    (hw : Fintype.card α ≤ w) (hq : q ≤ w+1) :
    ∃ g : Gate w, ∀ x, g.output (v x) = flag (win u s q x) := by
  unfold shows holds at hu
  choose loc h using hu
  refine ⟨assigned loc s q hw hq,fun x => ?_⟩
  rw [Gate.output,poll]
  simp_rw [h,vote_flag]
  change (if q ≤ ∑ i, vote (s i) (u i x) then 1 else 0) = _
  unfold flag win
  split <;> simp_all

end ShortGCD.TC
