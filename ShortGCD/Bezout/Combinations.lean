module

public import ShortGCD.Packed.Density

@[expose] public section

/-! # Nonnegative linear combinations representing a gcd modulo a positive integer
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

abbrev Row (m : ℕ) := Fin m → ℕ

def form {m : ℕ} (x u : Row m) : ℕ := ∑ i, x i * u i

def gcd {m : ℕ} (x : Row m) : ℕ := univ.gcd x

variable {m b a c g : ℕ} {x u v : Row m}

lemma common (x : Row m) (i : Fin m) : gcd x ∣ x i := gcd_dvd (mem_univ i)

lemma divides : g ∣ gcd x ↔ ∀ i, g ∣ x i :=
  ⟨fun h i => h.trans (common _ i),fun h => Finset.dvd_gcd (fun i _ => h i)⟩

lemma factor (x u : Row m) (c : ℕ) : form x (fun i => c*u i) = c*form x u := by
  simp only [form,mul_sum,mul_left_comm c]

lemma scale (x u : Row m) (c : ℕ) : form (fun i => c*x i) u = c*form x u := by
  simp only [form,mul_sum,mul_assoc]

lemma plus (x u v : Row m) : form x (fun i => u i + v i) = form x u + form x v := by
  simp only [form,mul_add,sum_add_distrib]

lemma reduce (x u : Row m) (b : ℕ) :
    form x (fun i => u i % b) ≡ form x u [MOD b] :=
  Nat.ModEq.sum fun _ _ => (Nat.mod_modEq _ _).mul_left _

/-- The coefficients for a remainder, reduced independently at each coordinate. -/
def adjust (b q j : ℕ) (u v : Row m) : Row m :=
  fun i => (q*u i + (b-j*v i%b))%b

lemma adjust_form (hb : 0 < b) (hv : form x v ≡ a [MOD b]) (q j : ℕ) (u : Row m) :
    form x (adjust b q j u v) + j*a ≡ q*form x u [MOD b] := by
  have he (i : Fin m) : adjust b q j u v i + j*v i ≡ q*u i [MOD b] := by
    have hd : b-j*v i%b+j*v i%b = b := Nat.sub_add_cancel (Nat.mod_lt _ hb).le
    refine ((Nat.mod_modEq _ b).add (Nat.mod_modEq _ b).symm).trans ?_
    rw [add_assoc,hd]
    exact Nat.add_mod_right ..
  refine ((Nat.ModEq.refl _).add (hv.symm.mul_left j)).trans ?_
  rw [← factor,← factor,← plus]
  exact Nat.ModEq.sum fun i _ => (he i).mul_left _

lemma remainder_form (hb : 0 < b) (hv : form x v ≡ a [MOD b]) (q : ℕ) (u : Row m) :
    form x (adjust b q (q*form x u /a) u v) ≡ q*form x u %a [MOD b] := by
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (q*form x u /a*a))
  rw [Nat.mod_add_div' _ a]
  exact adjust_form hb hv q _ u

/-- For each positive modulus a nonnegative linear combination represents the gcd. -/
theorem represents (x : Row m) (hb : 0 < b) :
    ∃ u : Row m, form x u ≡ gcd x [MOD b] := by
  have hx : ∃ h : ℕ, 0 < h ∧ ∃ v : Row m, form x v ≡ h [MOD b] :=
    ⟨b,hb,fun _ => 0,by simp [form,Nat.ModEq]⟩
  let h := Nat.find hx
  obtain ⟨hp,v,hv⟩ := Nat.find_spec hx
  have hd : h ∣ gcd x := by
    refine divides.mpr fun i => Nat.dvd_of_mod_eq_zero ?_
    by_contra! hr
    let e : Row m := fun j => if j = i then 1 else 0
    have h₁ : 1*form x e = x i := by simp [form,e]
    have h₂ := remainder_form hb hv 1 e
    rw [h₁] at h₂
    exact (Nat.mod_lt (x i) hp).not_ge (Nat.find_min' hx ⟨Nat.pos_of_ne_zero hr,_,h₂⟩)
  obtain ⟨d,hd⟩ := hd
  refine ⟨fun i => d*v i,?_⟩
  rw [factor,hd,mul_comm h]
  exact hv.mul_left _

lemma primitive (hg : 0 < gcd x) (hb : 0 < b) :
    ∃ u : Row m, form (fun i => x i/gcd x) u ≡ 1 [MOD b] := by
  let y : Row m := fun i => x i/gcd x
  have he : gcd x * gcd y ∣ gcd x := by
    refine divides.mpr fun i => ?_
    conv => rhs; rw [← Nat.mul_div_cancel' (common x i)]
    exact mul_dvd_mul_left (gcd x) (common y i)
  have h₁ : gcd y = 1 := Nat.eq_one_of_dvd_one (by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    simpa only [mul_one] using he)
  obtain ⟨u,hu⟩ := represents y hb
  exact ⟨u,h₁ ▸ hu⟩

end ShortGCD.Bezout
