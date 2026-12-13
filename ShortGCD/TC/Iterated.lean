module

public import ShortGCD.TC.Residues

@[expose] public section

/-! # Constant-depth iterated products from residue log tables
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

theorem log_table (hp : p.Prime) :
    ∃ (g : ZMod p) (L : ℕ → ℕ), (∀ r, L r ≤ p) ∧
      ∀ r : ℕ, r%p ≠ 0 → g^(L (r%p)) = (r : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ZMod p)ˣ)
  have hc : Nat.card (ZMod p)ˣ ≤ p := by
    rw [Nat.card_eq_fintype_card]
    apply le_trans _ (ZMod.card p).le
    exact Fintype.card_le_of_injective _ Units.val_injective
  have he (r : ℕ) : ∃ i : ℕ, i ≤ p ∧ ((r : ZMod p) ≠ 0 → (g : ZMod p)^i = r) := by
    by_cases h : (r : ZMod p) = 0
    · exact ⟨0,Nat.zero_le _,fun hh => False.elim (hh h)⟩
    let u := Units.mk0 (r : ZMod p) h
    have hu : u ∈ (range (Nat.card (ZMod p)ˣ)).image (fun i => g^i) := by
      rw [IsCyclic.image_range_card hg]; exact mem_univ _
    obtain ⟨i,hi,hg'⟩ := mem_image.mp hu
    refine ⟨i,(mem_range.mp hi).le.trans hc,fun _ => ?_⟩
    rw [← Units.val_pow_eq_pow_val,hg']
    rfl
  choose L hL hh using he
  refine ⟨g,L,hL,fun r hr => ?_⟩
  have hu : ((r%p:ℕ) : ZMod p) = (r : ZMod p) := by simp
  apply Eq.trans (hh (r%p) _) hu
  rw [hu,ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun h => hr (Nat.mod_eq_zero_of_dvd h)

def zeroFlag (v : ℕ) := if v = 0 then 1 else 0

theorem via_logs [Fintype α] {g : ZMod p} {L : ℕ → ℕ}
    (h : ∀ r : ℕ, r%p ≠ 0 → g^(L (r%p)) = (r : ZMod p)) (u : α → ℕ) :
    (∏ i, u i) % p =
      if ∑ i, zeroFlag (u i%p) = 0 then (g^(∑ i, L (u i%p))).val else 0 := by
  split
  · rename_i ht
    have hh (i) : u i %p ≠ 0 := by
      have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ht i (mem_univ _)
      intro he'
      simp [zeroFlag,he'] at he
    rw [← ZMod.val_natCast,Nat.cast_prod,Finset.prod_congr rfl
      (fun i _ => (h _ (hh i)).symm),Finset.prod_pow_eq_pow_sum]
  · rename_i ht
    have hh : ∃ i, u i % p = 0 := by
      by_contra! hu
      exact ht (sum_eq_zero (fun i _ => by simp [zeroFlag,hu i]))
    obtain ⟨i,hi⟩ := hh
    exact Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_of_mod_eq_zero hi).trans (dvd_prod_of_mem _ (mem_univ i)))

variable [Fintype α] {u : α → X → ℕ}

theorem Word.product_residue (hp : p.Prime) (hb : p ≤ A.cap d)
    (hu : ∀ i, Word A d (u i)) (hc : Fintype.card α ≤ A.cap d) :
    Tiny A (d+5) (fun x => (∏ i, u i x) % p) := by
  obtain ⟨g,L,hL,he⟩ := log_table hp
  have hw (i) := (hu i).residue hp.pos hb
  have hm : Fintype.card α ≤ A.cap (d+1) := hc.trans (A.mono (by omega))
  have hl : p ≤ A.cap (d+1) := hb.trans (A.mono (by omega))
  have ht (w : ℕ → ℕ) (hb : ∀ x, w x ≤ p) :
      Tiny A (d+3) (fun x => ∑ i, w (u i x%p)) ∧
        ∀ x, (∑ i, w (u i x%p)) < A.cap (d+3) := by
    have h (i : α) (x : X) := (hb (u i x%p)).trans hl
    refine ⟨(Tiny.sum (fun i => (hw i).map w) hm h).up 1,fun x => ?_⟩
    have hs := sum_le_sum (s:=univ) fun i _ => h i x
    rw [sum_const,card_univ,smul_eq_mul] at hs
    have hr : A.cap (d+2) < A.cap (d+3) :=
      lt_of_lt_of_le (by have := A.pos (d+2); omega) (A.double (d+2))
    apply lt_of_le_of_lt _ hr
    rw [A.grow]
    exact hs.trans (Nat.mul_le_mul_right _ hm)
  obtain ⟨hz,hz'⟩ := ht zeroFlag (fun r => by unfold zeroFlag; have := hp.pos; split <;> omega)
  obtain ⟨hq,hq'⟩ := ht L hL
  simp_rw [via_logs he (fun i => u i _)]
  exact hz.pair hq (fun y t => if y = 0 then (g^t).val else 0) hz' hq'

theorem Word.product (hu : ∀ i, Word A d (u i)) (hc : Fintype.card α ≤ A.cap d) :
    Word A (d+25) (fun x => ∏ i, u i x) := by
  have hb (x : X) : (∏ i, u i x) < 2^A.cap (d+2) := by
    have he := prod_le_prod (s:=univ) (f:=fun i => u i x)
      (g:=fun _ => 2^A.cap d) fun i _ => ((hu i).bound x).le
    rw [prod_const,card_univ,← pow_mul] at he
    refine he.trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
    have h₁ : A.cap d * Fintype.card α ≤ A.cap (d+1) :=
      (Nat.mul_le_mul_left _ hc).trans_eq (A.grow d).symm
    have h₂ : 2*A.cap (d+1) ≤ A.cap (d+2) := A.double (d+1)
    have := A.pos (d+1)
    omega
  obtain ⟨P,s,hP,hs⟩ := A.source (d+2)
  apply reconstruct (d:=d+13) hs (A.mono (by omega)) _ hb
  intro p
  exact product_residue (hs.prime _ p.property) ((hs.top _ p.property).trans hP)
    (fun i => (hu i).up 8) (hc.trans (A.mono (by omega)))

theorem Word.pow (h : Word A d f) (hk : k ≤ A.cap d) :
    Word A (d+25) (fun x => f x ^ k) := by
  simpa using Word.product (fun _ : Fin k => h) (by rwa [Fintype.card_fin])

end ShortGCD.TC
