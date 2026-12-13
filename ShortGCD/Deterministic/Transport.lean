module

public import ShortGCD.Deterministic.Plan
public import ShortGCD.Deterministic.Repetition

@[expose] public section

/-! # Exact transport of displacements

The two divisions preserve their quotients throughout the allowed
range of shifts. Each shifted copy can use a newly computed operand
while retaining the old center and both original shifts.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {C A M X T d f x y z a b n k : ℕ} {S : Finset ℕ}

private lemma recover {q r : ℕ} (he : a = q*b + r) (hr : r < b) : a%b = r := by
  rw [he,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr]

lemma Move.transport (h : Move C A T M X) (ht : 2 ≤ T)
    (hd : d ≤ T^13 * x) (hf : f ≤ x) (hc : T^55 * x < C) :
    X ≤ A % (C+f) ∧ (C+d) % (A % (C+f)) = X + (d+M*f) := by
  obtain ⟨q,b,H,_,_,hm,hq,ha,hh,he,hx⟩ := h.data
  have hp : 0 < T := by omega
  have h₁ : M*f ≤ T^12*x := Nat.mul_le_mul h.bound hf
  have h₂ : q*f ≤ T^12*x :=
    Nat.mul_le_mul (hq.trans (Nat.pow_le_pow_right hp (by decide))) hf
  have h₃ : M*f + q*f ≤ T^13*x := by
    have hu : M*f + q*f ≤ 2*(T^12*x) := by omega
    refine hu.trans ?_
    rw [← mul_assoc,pow_succ' T 12]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
  have h₄ : d + M*f + q*f ≤ T^14*x := by
    have hu : d + M*f + q*f ≤ 2*(T^13*x) := by omega
    refine hu.trans ?_
    rw [← mul_assoc,pow_succ' T 13]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
  have h₅ : d+M*f+q*f < H-X := by
    apply Nat.lt_of_mul_lt_mul_left (a:=T^41)
    refine (Nat.mul_le_mul_left _ h₄).trans_lt ?_
    rw [← mul_assoc,← pow_add]
    exact hc.trans_le hx
  have hv : A % (C+f) = H - q*f := by
    apply recover (q:=q) _ (by omega)
    rw [mul_add]
    omega
  rw [hv]
  refine ⟨by omega,recover (q:=b) ?_ (by omega)⟩
  have h₆ : b*(H-q*f) + M*f = b*H := by
    rw [hm,mul_comm q b,mul_assoc,← mul_add,Nat.sub_add_cancel (by omega)]
  omega

lemma Build.transport (h : Build z S 3 n A) (hm : Move C A T M X) (ht : 2 ≤ T)
    (hz : z ≤ X) (hd : d ≤ T^13*x) (hf : f ≤ x) (hc : T^55*x < C)
    (hx : C+d ∈ S) (hy : C+f ∈ S) :
    Build z S 9 (n+2) (X+(d+M*f)) := by
  have h₁ := hm.drops
  obtain ⟨hr,he⟩ := hm.transport ht hd hf hc
  have h₂ := h.rem (.get hy) (by omega : z ≤ C+f)
  have h₃ := (Build.get hx).rem h₂ (hz.trans hr)
  rw [← he]
  simpa only [zero_add,add_zero] using h₃

lemma boxes_room (hk : 4 ≤ k) : limit k ^ 97 ≤ boxes k := by
  have h₁ := reach_big hk
  unfold stride at h₁
  have h₂ := Nat.mul_le_mul_right (reach k) (show 97*k^2 ≤ reach k by omega)
  rw [mul_assoc,← sq] at h₂
  rw [limit,← pow_mul,mul_comm (budget k)]
  exact exp_le h₂

lemma margin_room (hk : 4 ≤ k) {U : ℕ}
    (hx : boxes k * x < U) (hc : U ≤ limit k ^ 42 * C) : limit k ^ 55 * x < C := by
  apply Nat.lt_of_mul_lt_mul_left (a:=limit k ^ 42)
  rw [← mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_right _ (boxes_room hk)).trans_lt (hx.trans_le hc)

def live (a b C x y d : ℕ) : Finset ℕ := {C,C+x,C+y,C+d,a,b}

lemma live_card (a b C x y d : ℕ) : #(live a b C x y d) ≤ 6 := by
  unfold live
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))))))

lemma live_input (a b C x y d : ℕ) : ({a,b} : Finset ℕ) ⊆ live a b C x y d := by
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;> simp [live]

theorem transport_live (h : Build z {a,b} 3 n A) (hm : Move C A T M X)
    (ht : 2 ≤ T) (hz : z ≤ X) (hd : d ≤ T^13*x) (hxy : y < x)
    (hf : f = 0 ∨ f = x ∨ f = y) (hc : T^55*x < C) :
    Plan z (live a b C x y d) (4*(n+2)) (live a b X x y (d+M*f)) := by
  let S := live a b C x y d
  have ha := h.start (live_input a b C x y d)
  have hlu : x ≤ T^13*x := Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < T) _)
  have keep (v : ℕ) (hv : v ≤ T^13*x) (hs : C+v ∈ S) :
      Build z S 9 (n+2) (X+v) := by
    simpa only [mul_zero,add_zero] using
      ha.transport hm ht hz hv (f:=0) (Nat.zero_le x) hc hs (by simp [live])
  have h₀ : Build z S 9 (n+2) X := by
    simpa using keep 0 (Nat.zero_le _) (by simp [S,live])
  have h₁ := keep x hlu (by simp [S,live])
  have h₂ := keep y (hxy.le.trans hlu) (by simp [S,live])
  have h₃ : Build z S 9 (n+2) (X+(d+M*f)) := by
    apply ha.transport hm ht hz hd (by omega : f ≤ x) hc (by simp [live])
    rcases hf with rfl|rfl|rfl <;> simp [live]
  have hw : #S ≤ 6 := live_card ..
  apply (h₀.four h₁ h₂ h₃ (by omega)).finish
  exact insert_subset_insert _ (insert_subset_insert _ (insert_subset_insert _
    (insert_subset_insert _ (live_input ..))))

end ShortGCD.Deterministic.Initialization
