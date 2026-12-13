module

public import ShortGCD.Parallel.Dyadic
public import ShortGCD.Parallel.Simulation
public import ShortGCD.Packed.Contraction

@[expose] public section

/-! # Shortening a multiple with the dyadic approximation network
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {A : Network}
  {s : Finset ℕ} {P U x y H d e i m z v a b c : ℕ} {w : Table} {u : State}

/-- Choose the slope and supply the network with its first word. -/
theorem prepare (O : Arithmetic M L U) (R : Room M U x) (hy : y ≤ x)
    (hc : Current U x y c i) (hl : (1*2^H)^2*x.gcd y < c)
    (hu : 2^(2*m) ≤ U) (hm : 2^(2*m) ∈ L.items) :
    ∃ v, v < c ∧ x.gcd y ∣ v ∧ (∀ b : ℕ, 0 < b → b ≤ 2^H → ¬ c ∣ b*v) ∧
      Layers M L (row U x y c i) 15013
        (insert (word ↑(2^(2*m)*v/c:ℕ)) (row U x y c i ∪ signals (ratio U x i) v)) := by
  obtain ⟨v,hv,hg,ha,h⟩ := O.prepare R hy hc hl
  rw [one_mul] at ha
  have h' : Dual M L (row U x y c i) 15000 (ratio U x i) c := .get subset_union_right
  have hz := initial_word O hm hu (ratio_pos O.pos R.pos i) hc.pos hv hc.normal.low
    hc.normal.high h h'
  refine ⟨v,hv,hg,ha,Layers.block (by decide) ?_ ?_⟩
  · exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_union_le ..).trans (Nat.add_le_add row_card (signals_card ..))) |>.trans (by decide))
  intro z hz'
  rcases mem_insert.mp hz' with rfl|hz'
  · exact hz
  rcases mem_union.mp hz' with hz'|hz'
  · exact .mem hz'
  · exact (h.out z hz').depth (by decide)

theorem step (O : Arithmetic M L U) (hp : 1024 ≤ P) (h : Pool P s) (hu : space P ≤ U)
    (ht : Solves P s A m) (hl : A.menu h m ⊆ L.items) (hm : m ≤ P)
    (hH : m ≤ H) (hd : 0 < d) (hcost : (A.steps.length+1)*d ≤ m-1)
    (R : Room M U x) (hy : y ≤ x) (hc : Current U x y c i)
    (hbig : (1*2^H)^2*x.gcd y < c) :
    ∃ z k t, 0 < z ∧ x.gcd y ∣ z ∧ 2^k*z ≤ c ∧ d ≤ k ∧ k ≤ H ∧
      t*d ≤ 16000*k ∧ Layers M L (row U x y c i) t (row U x y z i) := by
  have hf : 2^(2*m) ≤ U := (menu_fit (A:=A) hp h hm (mem_insert_self ..)).trans hu
  have hd' : d ≤ m-1 := (Nat.le_mul_of_pos_left d (Nat.succ_pos _)).trans hcost
  obtain ⟨v,hv,hg,ha,h₁⟩ := prepare O R hy hc hbig hf (hl (mem_insert_self ..))
  let X := 2^(2*m)*v/c
  have hX : X < 2^(2*m) := tight hv (by positivity)
  have he := ht.close X hX
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hH
  have hb' := (Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 2*m by omega)).trans hf
  obtain ⟨hz,hz'⟩ := he.lift hc.pos (by omega) (ha _ he.pos (he.den.trans hb))
  let F := row U x y c i ∪ signals (ratio U x i) v
  have hF : #F ≤ 8 := (card_union_le ..).trans (Nat.add_le_add row_card (signals_card ..))
  have h₂ := evaluate O hp h hu hF ht hl (hX.le.trans (input_fit hm))
  let G := insert (word (A.out s A.numerator X)) (insert (word (A.out s A.denominator X)) F)
  have hs : F ⊆ G := (subset_insert ..).trans (subset_insert ..)
  have hv' : Dual M L G 0 (ratio U x i) v := .get (subset_union_right.trans hs)
  have hc' : Dual M L G 0 (ratio U x i) c :=
    .get (subset_union_right.trans (subset_union_left.trans hs))
  have h₃ := Dual.diff_mul O R (ratio_pos O.pos R.pos i).le hv' hc' hv.le hc.le hc.normal.high
    (.mem (mem_insert_of_mem (mem_insert_self ..))) (.mem (mem_insert_self ..))
    (he.den.trans hb') (he.num.trans hb')
  refine ⟨_,m-1,15013+40*(A.steps.length+1)+2,hz,
    dist_dvd (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hc.multiple _),
    hz',hd',by omega,?_,(h₁.trans h₂).trans (pack_row h₃
      (subset_union_left.trans (subset_union_left.trans hs)) (by decide))⟩
  rw [add_mul,add_mul,mul_assoc]
  omega

end ShortGCD.Parallel
