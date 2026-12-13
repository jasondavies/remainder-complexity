module

public import ShortGCD.Deterministic.Segment

@[expose] public section

/-! # Finite remainder expressions and opening lists

The sources are entries on an ordinary Euclidean segment. The depth
bound here counts only the operations after selecting these entries.
A fixed depth gives finitely many tree shapes and a bounded number
of leaves. Their positions may vary with the input.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

/-- Every non-leaf has two children. -/
inductive Get (S : ℕ → Prop) : ℕ → ℕ → Prop
  | leaf {d x} (h : S x) : Get S d x
  | reduce {d x y} (hx : Get S d x) (hy : Get S d y) (h : 0 < y) :
      Get S (d+1) (x%y)

variable {S : ℕ → Prop} {b c d j x y z t H G : ℕ}

theorem Get.mono (h : Get S d x) (hl : d ≤ b) : Get S b x := by
  induction h generalizing b with
  | leaf h => exact .leaf h
  | reduce _ _ h ux uy =>
    cases b with
    | zero => omega
    | succ b => exact .reduce (ux (by omega)) (uy (by omega)) h

theorem Get.expand {R : ℕ → Prop} (h : Get S d x)
    (hl : ∀ n, S n → R n) : Get R d x := by
  induction h with
  | leaf h => exact .leaf (hl _ h)
  | reduce _ _ h a b => exact .reduce a b h

theorem Get.difference (ha : Get S d x) (hb : Get S d y)
    (he : x = y+z) (hl : z < y) : Get S (d+1) z := by
  rw [he] at ha
  simpa only [Nat.add_mod_left,Nat.mod_eq_of_lt hl] using ha.reduce hb (by omega)

theorem Get.modulo (ha : Get S d x) (hb : Get S d y)
    (q : ℕ) (he : x = q*y+z) (hl : z < y) : Get S (d+1) z := by
  rw [he,mul_comm q y] at ha
  simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hl] using ha.reduce hb (by omega)

def Ready (S : ℕ → Prop) (d H G : ℕ) : Prop :=
  ∃ x y, 0 < x ∧ y < x ∧ Nat.gcd x y ≤ G ∧
    (∀ j, 0 < j → j ≤ H → Get S d (j*x)) ∧
    (∀ j ≤ H, Get S d (y+j*x))

theorem Ready.mono (h : Ready S d H G) (hl : d ≤ b) (hc : G ≤ c) : Ready S b H c := by
  obtain ⟨x,y,hx,hy,hg,ha,hb⟩ := h
  exact ⟨x,y,hx,hy,hg.trans hc,fun j h₁ h₂ => (ha j h₁ h₂).mono hl,
    fun j h₁ => (hb j h₁).mono hl⟩

theorem shift_mod (x b i j : ℕ) (hx : 0 < x) (hj : j < i) :
    ∃ t < i, (b+t*x)%(i*x) = b%x + j*x := by
  let q := b/x
  let u := i*(q+1)+j-q
  have hu : i*(q+1)+j = q+u := by
    have := Nat.le_mul_of_pos_left (q+1) (show 0 < i by omega)
    unfold u
    omega
  have hm : (q+u%i)%i=j := by
    rw [Nat.add_mod_mod,← hu,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  refine ⟨u%i,Nat.mod_lt _ (by omega),?_⟩
  have he : b=b%x+q*x := by rw [mul_comm q,Nat.mod_add_div]
  have ht : b%x+j*x < i*x := by
    have hh := Nat.mul_le_mul_right x (show j+1 ≤ i by omega)
    rw [Nat.succ_mul] at hh
    have := Nat.mod_lt b hx
    omega
  have hp : j+i*((q+u%i)/i)=q+u%i := by
    rw [← hm,Nat.mod_add_div]
  have hr : b+u%i*x = b%x+j*x + i*x*((q+u%i)/i) := by
    calc
      _ = b%x+(q+u%i)*x := by rw [add_mul,← add_assoc,← he]
      _ = _ := by rw [← hp,add_mul,← add_assoc,mul_right_comm i,hp]
  rw [hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]


theorem ready_from (hx : 0 < x) (hg : Nat.gcd x b ≤ G)
    (ha : ∀ j, 0 < j → j ≤ H+1 → Get S d (j*x))
    (hb : ∀ j ≤ H, Get S d (b+j*x)) : Ready S (d+1) H G := by
  refine ⟨x,b%x,hx,Nat.mod_lt _ hx,?_,?_,?_⟩
  · rwa [Nat.gcd_comm,← Nat.gcd_rec]
  · exact fun i hi hi' => (ha i hi (by omega)).mono (by omega)
  · intro j hj
    obtain ⟨t,ht,he⟩ := shift_mod x b (H+1) j hx (by omega)
    rw [← he]
    exact (hb t (by omega)).reduce (ha _ (by omega) le_rfl) (by positivity)

theorem ready_progression (hx : 0 < x) (hg : Nat.gcd x b ≤ G) (ht : (H+1)*x < b)
    (ha : ∀ j ≤ H+1, Get S d (b+j*x)) : Ready S (d+2) H G := by
  have hb : Get S d b := by simpa using ha 0 (by omega)
  apply ready_from hx hg
  · intro j _ hj
    exact (ha _ hj).difference hb rfl ((Nat.mul_le_mul_right x hj).trans_lt ht)
  · exact fun j hj => (ha _ (by omega)).mono (by omega)

end ShortGCD.Acceleration
