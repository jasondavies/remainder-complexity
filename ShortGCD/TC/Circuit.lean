module

public import ShortGCD.TC.Gate
public import ShortGCD.TC.Formula
public import ShortGCD.TC.Word

@[expose] public section

/-! # Parallel evaluation of a family of bounded expressions
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {B d e k n m t w : ℕ}
  {f g : X → Prop} {u : α → X → Prop}

variable {v : X → Row w}

theorem dispatch [Fintype α] (h : ∀ i, ∃ g : Gate w, ∀ x, g.output (v x) = flag (u i x))
    (hw : Fintype.card α ≤ w) :
    ∃ level : Level w, ∀ i, shows (fun x j => (level j).output (v x)) (u i) := by
  choose g hg using h
  obtain ⟨addr⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card α ≤
    Fintype.card (Fin w) by rwa [Fintype.card_fin])
  let zero : Gate w := ⟨fun _ => 0,fun _ => 0,⟨0,by omega⟩,by simp⟩
  let r := Function.extend addr g (fun _ => zero)
  refine ⟨r,fun i => ⟨addr i,fun x => ?_⟩⟩
  change (r (addr i)).output (v x) = _
  rw [show r (addr i) = g i from addr.injective.extend_apply _ _ _]
  exact hg i x

/-- Compile all children in parallel and give every parent one fresh gate. -/
theorem compile [Fintype α] (hv : available A v) (hb : B ≤ w)
    (hw : Fintype.card α * B^t ≤ w) (hp : 0 < B) (hu : ∀ i, Formula A B t (u i)) :
    ∃ L : List (Level w), L.length = t ∧ ∀ i, shows (fun x => operate L (v x)) (u i) := by
  induction t generalizing α with
  | zero =>
    refine ⟨[],rfl,fun i => ?_⟩
    have h₀ (f : X → Prop) (hh : Formula A B 0 f) : shows v f := by
      cases hh with
      | @input g hg =>
        obtain ⟨j,hj⟩ := hv g hg
        exact ⟨j,fun x => (hj x).trans (flag_one (A.bit g hg x)).symm⟩
    exact h₀ _ (hu i)
  | succ t ih =>
    choose r hr he using fun i => (hu i).expose
    let Y := (i : α) × (r i).voters
    let req := fun j : Y => (r j.1).below j.2
    have hc : Fintype.card Y ≤ Fintype.card α * B := by
      unfold Y
      rw [Fintype.card_sigma]
      have h := sum_le_sum (s:=univ) fun i _ => (r i).card
      rwa [sum_const,smul_eq_mul,card_univ] at h
    have h₁ : Fintype.card Y * B^t ≤ w :=
      (Nat.mul_le_mul_right _ hc).trans ((by rw [mul_assoc,pow_succ'] : Fintype.card α * B * B^t =
        Fintype.card α * B^(t+1)).trans_le hw)
    obtain ⟨L,hl,hg⟩ := ih (u:=req) h₁ (fun j => hr j.1 j.2)
    have h₂ : Fintype.card α ≤ w := (Nat.le_mul_of_pos_right _ (pow_pos hp _)).trans hw
    have hh (i) : ∃ g : Gate w, ∀ x, g.output (operate L (v x)) = flag (u i x) := by
      rw [he i]
      exact realize (fun j => hg ⟨i,j⟩) (r i).sign (r i).quota
        ((r i).card.trans hb) ((r i).fits.trans (Nat.add_le_add_right hb _))
    obtain ⟨level,hlevel⟩ := dispatch (v:=fun x => operate L (v x)) hh h₂
    refine ⟨L++[level],by simp [hl],?_⟩
    simpa only [operate,List.foldl_append,List.foldl_cons,List.foldl_nil] using hlevel

end ShortGCD.TC
