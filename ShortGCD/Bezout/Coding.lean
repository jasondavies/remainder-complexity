module

public import ShortGCD.TC.Families

@[expose] public section

/-! # Serializing a finite array as a single binary integer
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open TC
open Parallel (Level operate binary digit collect Gate)

variable {X α : Type} {n w m c : ℕ}

theorem encode_bits (y : Parallel.Row n) (hy : ∀ i, y i ≤ 1) :
    collect y < 2^n ∧ ∀ i : Fin n, digit 2 (collect y) i = y i := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    let z (i : Fin n) := y i.succ
    obtain ⟨hz,hi⟩ := ih z (fun i => hy i.succ)
    have he : collect y = y 0 + 2*collect z := by
      rw [collect,Fin.sum_univ_succ,collect,mul_sum]
      simp [Fin.val_succ,z,pow_succ',mul_assoc]
    rw [he]
    have h₀ := hy 0
    constructor
    · rw [pow_succ]; omega
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [digit,Nat.mod_eq_of_lt (show y 0 < 2 by omega)]
    simp only [digit,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2),
      Nat.div_eq_of_lt (show y 0 < 2 by omega),zero_add]
    exact hi j

/-- The order of the words is a parameter. The low bit of a word is first. -/
def bits (e : α ≃ Fin c) (n : ℕ) (u : α → ℕ) : Parallel.Row (c*n) :=
  fun i =>
    let j := finProdFinEquiv.symm i
    digit 2 (u (e.symm j.1)) j.2

def code (e : α ≃ Fin c) (n : ℕ) (u : α → ℕ) := collect (bits e n u)

theorem bit_at (e : α ≃ Fin c) (n : ℕ) (u : α → ℕ) :
    code e n u < 2^(c*n) ∧ ∀ i : Fin (c*n), digit 2 (code e n u) i = bits e n u i :=
  encode_bits _ (fun _ => bit_le ..)

theorem addressed (e : α ≃ Fin c) (n : ℕ) (u : α → ℕ) (i : α) (j : Fin n) :
    digit 2 (code e n u) (finProdFinEquiv (e i,j)).val = digit 2 (u i) j := by
  rw [(bit_at e n u).2]
  simp [bits]

theorem inputs {u : X → α → ℕ} (e : α ≃ Fin c) (h : c*n ≤ w) (i : α) :
    wired n (fun r => binary w (code e n (u r))) (fun r => u r i) := by
  intro j
  let a := finProdFinEquiv (e i,j)
  exact ⟨⟨a.val,a.isLt.trans_le h⟩,fun _ => addressed e n _ i j⟩

theorem outputs {u : X → α → ℕ} {v : X → Parallel.Row w}
    (e : α ≃ Fin c) (hu : ∀ i, wired n v (fun r => u r i)) :
    ∃ L : Level w, ∀ r, (fun i => (L i).output (v r)) = binary w (code e n (u r)) := by
  have he (r) := (bit_at e n (u r)).1
  apply place he
  intro i
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv (m:=c) (n:=n)).surjective i
  simp only [(bit_at e n _).2,bits,Equiv.symm_apply_apply]
  exact hu (e.symm a) j

theorem arrange {u : X → α → ℕ} {v : X → ℕ}
    (e : α ≃ Fin c) (h : c*n ≤ w)
    {L : List (Level w)} (hu : ∀ i, wired n (fun r => operate L (binary w (v r)))
      (fun r => u r i)) :
    ∃ net : List (Level w), net.length = L.length+1 ∧
      ∀ r, Parallel.packed net (v r) = code e n (u r) := by
  obtain ⟨l,hl⟩ := outputs e hu
  refine ⟨L++[l],by simp,fun r => ?_⟩
  have hr : operate (L++[l]) (binary w (v r)) = binary w (code e n (u r)) := by
    simpa only [operate,List.foldl_append,List.foldl_cons,List.foldl_nil] using hl r
  rw [Parallel.packed,hr]
  exact collect_binary ((bit_at e n (u r)).1.trans_le (Nat.pow_le_pow_right (by decide) h))

theorem unpack (e : α ≃ Fin c) (n : ℕ) (u : α → ℕ) (i : α) (h : u i < 2^n) :
    digit (2^n) (code e n u) (e i) = u i := by
  have he (j : Fin n) : digit 2 (code e n u) (n*(e i).val+j.val) =
      digit 2 (u i) j := by
    simpa [finProdFinEquiv,Nat.mul_comm,add_comm] using addressed e n u i j
  rw [← segment_sum]
  simp_rw [he]
  exact (binary_sum ..).trans (Nat.mod_eq_of_lt h)

end ShortGCD.Bezout
