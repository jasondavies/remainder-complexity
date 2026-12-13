module

public import ShortGCD.Packed.Disjoint
public import ShortGCD.Packed.Progress

@[expose] public section

/-! # Natural-number statements for the opening list

This module isolates the two outcomes of the prefix argument and the
descent from an arbitrary list. The latter retains P^96 in the setup
cost before the coarser estimate used in the global recurrence.
-/

namespace ShortGCD.Packed

open Finset Acceleration Acceleration.Packet GreedyProbe

variable {U A : Finset ℕ} {e : ℕ → ℕ} {H d k n N P m r x y t ℓ : ℕ}

def HasList (A : Finset ℕ) (H x y : ℕ) :=
  (∀ i, 0 < i → i ≤ H → i*x ∈ A) ∧ (∀ j ≤ H, y+j*x ∈ A)

namespace Prefix

def startupCost (H : ℕ) := (2*H+1)*(2^(H+5)*2-1)

/-- The cost is independent of the bit bound, the scale and the number
of stored Euclidean remainders. -/
theorem startup (hH : 1 ≤ H) (hn : 64 ≤ n) (hd : d ≤ n/64)
    (s : Segment e N) (hc : (e 0).Coprime (e 1))
    (hN : prefixLength H d ≤ N) (h₀ : e 0 ≤ 2^n) (he : 2^(n-n/64) < e N)
    (hm : m ∈ A) (hl : 2^(n/4) < m) (ha : ∀ j ≤ N, e j ∈ A) :
    (∃ z, 0 < z ∧ 2^d*z ≤ m ∧ Generates A 3 z) ∨
    (∃ x y k T, y < x ∧ x ≤ m ∧ 2^(n/64) * Nat.gcd x y ≤ m ∧
      k ≤ startupCost H ∧ Derives A k T ∧ HasList T H x y) := by
  have hp : 0 < m := Nat.zero_lt_of_lt hl
  have hb : e 0 ≤ 2^(n/64)*e N := by
    apply h₀.trans
    apply le_trans _ (Nat.mul_le_mul_left _ he.le)
    rw [←pow_add,Nat.add_sub_of_le (Nat.div_le_self ..)]
  obtain ⟨U,hu,hq⟩ := opening_list s hb hN hc (by positivity) ((threshold hn).trans_lt hl)
  have hav : ∀ x ∈ U, Generates A 1 x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := hu _ hx
    exact Generates.mod (ha _ hj) hm hp
  rcases hq with ⟨z,hz,hz',hg⟩|⟨x,y,hx,hy,hg,h₁,h₂⟩
  · exact Or.inl ⟨z,hz,hz',calls_of_get hg hav⟩
  have hm' : ∀ z ∈ U, z ≤ m := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := hu _ hz
    exact (Nat.mod_lt _ hp).le
  obtain ⟨a,T,ht,hT,ho⟩ := collect_list h₁ h₂ hav
  rw [show H+(H+1) = 2*H+1 by omega] at ht
  have hi : x ≤ m := by
    simpa using get_bound (h₁ 1 (by decide) hH) hm'
  refine Or.inr ⟨x,y,a,T,hy,hi,?_,ht,hT,ho⟩
  apply (Nat.mul_le_mul_left _ hg).trans
  rw [←mul_assoc,←pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans
    (Nat.mul_div_le ..)

end Prefix

open Prefix FixedRegister.Pulses

lemma HasList.packet {p : Pair} (h : HasList A (size ℓ) p.x p.y) :
    Route (up A) (packetCost ℓ 0) (Printing.packet ℓ p) := by
  have hs : 0 < size ℓ := pow_pos (positive ℓ) _
  have ha : p.x ∈ A := by simpa using h.1 1 Nat.one_pos hs
  refine assemble_cells (view ℓ) p (up_mem ha) ?_
  apply one_item (U := A)
  · exact fun i hi hu => .leaf (h.1 i hi hu)
  · exact fun j hj => .leaf (h.2 j hj)
  exact fun z hz => (Calc.get (up_mem hz)).cost (by decide)

private lemma setup_charge {a b c d W Y t r : ℕ}
    (ht : t*d ≤ a*d + b*(r+W)) (ha : a ≤ c*Y)
    (hw : W ≤ Y) (hd : 1 ≤ d) (u : ℕ) (hy : 1 ≤ Y) :
    (u+t)*d ≤ (u+c+b)*(Y*d+r) := by
  have hu : d ≤ Y*d+r := (Nat.le_mul_of_pos_left d hy).trans (Nat.le_add_right ..)
  have hW := hw.trans (Nat.le_mul_of_pos_right Y hd)
  rw [add_mul,add_mul,add_mul]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hu) ht).trans ?_
  rw [←add_assoc]
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    rw [mul_add]
    exact ((Nat.mul_le_mul_right _ ha).trans_eq (mul_assoc ..)).trans (Nat.le_add_right ..)
  exact Nat.mul_le_mul_left _ (by omega)

/-- After the opening list has been supplied, the setup term is P^96.
The parameter r is any upper bound for the binary logarithm of x/g. -/
theorem list_descent :
    ∃ H C : ℕ, 1 ≤ H ∧
    ∀ k P N : ℕ, 2^40 ≤ k → P = 2^(2*k) → 0 < N → N ≤ 2^(P^4) →
    ∀ (A : Finset ℕ) (x y r : ℕ), y < x → x ≤ 2^N → x ≤ 2^r * Nat.gcd x y →
      HasList A H x y →
      ∃ t, t * speed k ≤ C * (P^96 * speed k + r) ∧ Generates A t (Nat.gcd x y) := by
  obtain ⟨ℓ,C,_,G⟩ := Printing.ready
  refine ⟨size ℓ,packetCost ℓ 0+openingFactor C+blockFactor,pow_pos (positive ℓ) _,
    fun k P N hk hp hn hn' A x y r hxy hx hr hA => ?_⟩
  let q : Pair := ⟨x,y,hxy⟩
  obtain ⟨M,L,p,h,he,hw,hd,hL⟩ := design hk hp hn hn'
  obtain ⟨t,ht,hu⟩ := h.start G q (by rwa [he]) hr
  rw [hd] at ht
  have hp₀ : 0 < P := by rw [hp]; positivity
  have hw' : p.W ≤ P^96 := hw.trans_le (Nat.pow_le_pow_right hp₀ (by decide))
  have hd' : 1 ≤ speed k := (show 1 ≤ k by omega).trans (speed_ge (by omega))
  exact ⟨_,setup_charge ht (preparation_bound hp₀ hw hL) hw' hd' _ (pow_pos hp₀ _),
    ((HasList.packet (p:=q) hA).trans hu).generate⟩

end ShortGCD.Packed
