module

public import ShortGCD.Acceleration.Pivot

@[expose] public section

/-! # Cost of a stretch with no intermediate carry

A digit acts by the same matrix on the Euclidean entries and on
the residues when there is no carry. This keeps the leading
constant equal to one in the estimate for the mass.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {N h i j n k l b t a u v : ℕ}


def remAt (e : ℕ → ℕ) (h i : ℕ) := e i % e h

def Plain (e : ℕ → ℕ) (h i : ℕ) : Prop :=
  remAt e h i = digit e i * remAt e h (i+1) + remAt e h (i+2)

def Between (e : ℕ → ℕ) (h i j : ℕ) :=
  ∀ m, i ≤ m → m+2 ≤ j → Plain e h m

theorem raised (s : Segment e N) (hi : i+2 ≤ N) (hc : ¬Plain e h i) :
    e h ≤ digit e i * remAt e h (i+1) + remAt e h (i+2) := by
  have he : remAt e h i = (digit e i * remAt e h (i+1) + remAt e h (i+2)) % e h := by
    rw [remAt,equation s hi,remAt,remAt,Nat.add_mod_mod]
    symm
    rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  by_contra! hf
  exact hc (he.trans (Nat.mod_eq_of_lt hf))

theorem plain_basis (s : Segment e N) (hi : i ≤ j) (hj : j+1 ≤ N)
    (ht : Between e h i (j+1)) :
    ∃ u v, e i = u * e j + v * e (j+1) ∧
      remAt e h i = u * remAt e h j + v * remAt e h (j+1) ∧ v ≤ u := by
  induction j, hi using Nat.le_induction with
  | base => exact ⟨1,0,by simp,by simp,by omega⟩
  | succ j h₁ ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := ih (by omega) (fun m hl hr => ht m hl (by omega))
    have he := equation s (i:=j) (by omega)
    have hq : remAt e h j = digit e j * remAt e h (j+1) + remAt e h (j+2) :=
      ht j h₁ (by omega)
    refine ⟨u*digit e j+v,u,?_,?_,?_⟩
    · rw [hu,he]
      ring
    · rw [hv,hq]
      ring
    · exact (Nat.le_mul_of_pos_right _ (digit_pos s (by omega))).trans (Nat.le_add_right ..)

theorem Between.length (ht : Between e h i (j+2))
    (s : Segment e N) (hi : i ≤ j) (hj : j+2 ≤ N) (hh : h ≤ N)
    (hc : e h ≤ 2^a * remAt e h (j+2)) :
    lg (e i) ≤ lg (e j) + a + 1 := by
  obtain ⟨u,v,hu,hv,hw⟩ := plain_basis (h:=h) s hi (by omega)
    (fun m hl hr => ht m hl (by omega))
  have hp : remAt e h (j+2) ≤ remAt e h j := by
    have := ht j hi le_rfl
    unfold Plain at this
    omega
  have hc' : u ≤ 2^a := by
    by_contra! hf
    have h₁ := Nat.mul_le_mul hf.le hp
    have h₂ : remAt e h i < e h := Nat.mod_lt _ (s.pos _ hh)
    omega
  have h₁ := Nat.mul_le_mul_right (e j) hc'
  have h₂ := Nat.mul_le_mul (hw.trans hc') (s.desc j (by omega)).le
  have h₃ : e i ≤ 2^(a+1)*e j := by
    rw [pow_succ',mul_assoc]
    omega
  have := lg_mono h₃
  rw [lg_shift _ (s.pos _ (by omega))] at this
  omega


def Carry (e : ℕ → ℕ) (h j : ℕ) := ¬Plain e h (j-1)

theorem before_carry (e : ℕ → ℕ) (h : ℕ) (hj : 0 < j) :
    ∃ i < j, Between e h i j ∧ (i = 0 ∨ Carry e h i) := by
  let T := {m ∈ range j | m+2 ≤ j ∧ ¬Plain e h m}
  by_cases hi : T.Nonempty
  · let i := T.max' hi
    have hm : i ∈ T := max'_mem ..
    have hq : i+2 ≤ j ∧ ¬Plain e h i := (mem_filter.mp hm).2
    refine ⟨i+1,by omega,?_,.inr hq.2⟩
    intro m hl hr
    by_contra he
    have ht : m ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),hr,he⟩
    have : m ≤ i := le_max' _ m ht
    omega
  · refine ⟨0,hj,?_,.inl rfl⟩
    intro m _ hr
    by_contra he
    exact hi ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hr,he⟩⟩

theorem carry_recovery (s : Segment e N) (hj : 0 < j) (hj' : j < h)
    (hn : h ≤ N) (hc : Carry e h j) (hm : e h ≤ 2^b*(e h-remAt e h (j+1))) :
    e h ≤ 2^(b+(edge e (j-1)+1))*remAt e h j := by
  have hv : j-1+1 = j := Nat.sub_add_cancel hj
  have he := raised s (i:=j-1) (by omega) hc
  rw [hv,show j-1+2 = j+1 by omega] at he
  have hd : digit e (j-1) ≤ 2^(edge e (j-1)+1) := by
    apply Nat.le_of_mul_le_mul_right _ (s.pos j (by omega))
    have hx : digit e (j-1)*e j ≤ e (j-1) := by rw [digit,hv]; exact Nat.div_mul_le_self ..
    exact hx.trans (lg_upper (s.pos _ (by omega)) (by unfold edge; rw [hv]; omega)).le
  apply hm.trans
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ ((show e h - remAt e h (j+1) ≤ digit e (j-1) * remAt e h j
    by omega).trans (Nat.mul_le_mul_right _ hd))

theorem prev_bound (p : Pivot e N h k l) (hh : 0 < h) (hn : h < N)
    (ha : k*l^2 ≤ a) : e h ≤ 2^a * remAt e h (h-1) := by
  have he : e (h+1) = remAt e h (h-1) := by
    have := p.seg.step (h-1) (by omega)
    rwa [Nat.sub_add_cancel hh,show h-1+2=h+1 by omega] at this
  have hx := p.front h le_rfl hn
  rw [right,Nat.sub_self,Nat.add_zero,edge] at hx
  have hl := Nat.mul_le_mul_left k p.large
  have hl' := Nat.mul_le_mul_left (k*l) p.large
  rw [mul_comm l k] at hx
  rw [sq,← mul_assoc] at ha
  rw [← he]
  exact (lg_upper (p.seg.pos (h+1) hn) (by have := p.kpos; omega)).le

end ShortGCD.Acceleration
