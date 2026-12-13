module

public import ShortGCD.TC.Program
public import ShortGCD.TC.Readout

@[expose] public section

/-! # Finite conversion of an integer program to a Boolean circuit
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

open Packed.Elementary

variable {B k n w ℓ U : ℕ} {C : Set Wire} {F : Finset ℕ} {f g z : Wire}

theorem simulate (h : Run (2^n-1) U (load F) k C)
    (hu : U < 2^ℓ) (hb : ℓ ≤ B) (hk : k+1 ≤ B) (hw : width B 116 ≤ w) :
    ∃ L : List (Level w), L.length = 349*k ∧
      HoldsAll ℓ k (fun x : Fin (2^n) => operate L (binary w x.val)) C := by
  induction h with
  | start hs =>
    have hm := (width_ge _ _).trans hw
    exact ⟨[],by simp,start_row hs hu (by omega)⟩
  | drop _ hs ih =>
    obtain ⟨L,hL,s,hc,hv,he⟩ := ih hk
    exact ⟨L,hL,s,hc,hv,fun f hf => he f (hs hf)⟩
  | @step k C f g z hr hf hg hz ih =>
    obtain ⟨L,hL,h⟩ := ih (by omega)
    have h₁ := operation hz (h.ready hb hf) (h.ready hb hg)
    have h₂ := on_interval ((hr.step hf hg hz).bound z (Set.mem_insert ..)) hu
    obtain ⟨M,hM,hout⟩ := h.progress hw hb hk h₂ h₁
    refine ⟨L++M,by rw [List.length_append,hL,hM,Nat.mul_succ],?_⟩
    simpa only [operate,List.foldl_append] using hout

/-- The circuit works simultaneously on the entire interval and the
answer occupies the low positions of its final row. -/
theorem arithmetic_converse (h : Computes (2^n-1) U k (load F) f) (hu : U < 2^ℓ)
    (hb : n+ℓ+k+1 ≤ B) (hw : width B 116 ≤ w) :
    ∃ L : List (Level w), L.length = 349*(k+1)+1 ∧
      ∀ x < 2^n, packed L x = f x := by
  obtain ⟨C,hr,g,hg,he⟩ := h
  have hl : ℓ ≤ B := by omega
  obtain ⟨L,hL,ho⟩ := simulate hr hu hl (by omega) hw
  let v (x : Fin (2^n)) := operate L (binary w x.val)
  let out := readWire n g
  have hr' : Word (bus v B) 116 out := (ho.ready hl hg).up 116
  have hc : Fintype.card Unit ≤ B := by rw [Fintype.card_unit]; omega
  obtain ⟨M,hM,hout⟩ := batch (by decide : 0 < 116) hw hc hl (fun _ : Unit => hr')
  have hsmall := on_interval (hr.bound g hg) hu
  obtain ⟨l,hend⟩ := place hsmall (hout ())
  refine ⟨L++M++[l],?_,?_⟩
  · rw [List.length_append,List.length_append,hL,hM,List.length_singleton,Nat.mul_succ 349 k]
  intro x hx
  let p : Fin (2^n) := ⟨x,hx⟩
  have hp : operate (L++M++[l]) (binary w x) = binary w (g x) := by
    simpa only [v,operate,List.foldl_append,List.foldl_cons,List.foldl_nil,readWire,p] using hend p
  have hh : ℓ ≤ w := by have := (width_ge _ _).trans hw; omega
  have hm : g x < 2^w := (hsmall p).trans_le (Nat.pow_le_pow_right (by decide) hh)
  rw [packed,hp,collect_binary hm,he x (Nat.le_sub_one_of_lt hx)]

end ShortGCD.TC
