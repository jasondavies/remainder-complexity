module

public import ShortGCD.Deterministic.Transport
public import ShortGCD.Acceleration.Fold

@[expose] public section

/-! # A move at two different scales

The bounds on the two tests may be far apart. There is no bound
on an individual Euclidean quotient independent of the local scale.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {A B C K L R T U M X p q r s : ℕ}


def ReliableAt (C K R A B : ℕ) :=
  ∀ p q, 0 < p → 0 < q → q ≤ K*K → Apart C (R*(p*A)) (R*(q*B))

def Near (C K T A : ℕ) :=
  ∃ p q, 0 < p ∧ 0 < q ∧ p ≤ K ∧ q ≤ K ∧ ¬Apart C (T*(p*A)) (T*(q*C))

private theorem combine (hp : 0 < s) (hq : 0 < q)
    (ha : T*(p*A) < T*(q*C) + C)
    (hb : T*(s*C) < T*(r*B) + C) :
    T*(s*p*A) < T*(q*r*B) + (s+q)*C := by
  have h₁ := Nat.mul_lt_mul_of_pos_left ha hp
  have h₂ := Nat.mul_lt_mul_of_pos_left hb hq
  rw [mul_add] at h₁ h₂
  rw [add_mul]
  linear_combination h₁ + h₂

private theorem cancel (h : 2*K*R ≤ T) (hp : 0 < R) (hk : s+q ≤ 2*K)
    (hl : R*A+C ≤ R*B)
    (hu : T*B < T*A+(s+q)*C) : False := by
  have hh := Nat.mul_le_mul_left T hl
  have hh' := Nat.mul_lt_mul_of_pos_left hu hp
  have h₀ := Nat.mul_le_mul_right C ((Nat.mul_le_mul_right R hk).trans h)
  rw [mul_add,mul_left_comm T,mul_left_comm T R] at hh
  rw [mul_add,mul_left_comm R (s+q),← mul_assoc (s+q)] at hh'
  omega

theorem ReliableAt.exclude (h : ReliableAt C K R A B) (hp : 0 < R)
    (ht : 2*K*R ≤ T) (ha : Near C K T A) (hb : Near C K T B) : False := by
  obtain ⟨p,q,hp',hq,_,hq',ha⟩ := ha
  obtain ⟨r,s,hr,hs,hr',hs',hb⟩ := hb
  unfold Apart at ha hb
  push Not at ha hb
  rcases h (s*p) (q*r) (by positivity) (by positivity) (Nat.mul_le_mul hq' hr') with h|h
  · exact cancel ht hp (show q+s ≤ 2*K by omega) h (combine hq hs hb.2 ha.1)
  · exact cancel ht hp (show s+q ≤ 2*K by omega) h (combine hs hq ha.2 hb.1)

def Suitable (C K T U A : ℕ) :=
  ¬Near C K T A ∧ ¬Near C (T^4) U A

structure Checks (C K R T L A B : ℕ) : Prop where
  first : ReliableAt C K R A B
  second : ReliableAt C (T^4) L A B

theorem suitable_one {F : ℕ}
    (hr : 0 < R) (hl : 0 < L) (ht : 2*K*R ≤ T) (hu : 2*T^4*L ≤ U)
    (hab : Checks C K R T L A B)
    (hbf : Checks C K R T L B F) (haf : Checks C K R T L A F) :
    Suitable C K T U A ∨ Suitable C K T U B ∨ Suitable C K T U F := by
  have h₁ := hab.first.exclude hr ht
  have h₂ := hbf.first.exclude hr ht
  have h₃ := haf.first.exclude hr ht
  have h₄ := hab.second.exclude hl hu
  have h₅ := hbf.second.exclude hl hu
  have h₆ := haf.second.exclude hl hu
  by_cases h : Near C K T A
  · by_cases e : Near C (T^4) U B
    · exact .inr (.inr ⟨h₃ h,h₅ e⟩)
    · exact .inr (.inl ⟨h₁ h,e⟩)
  by_cases e : Near C (T^4) U A
  · by_cases u : Near C K T B
    · exact .inr (.inr ⟨h₂ u,h₆ e⟩)
    · exact .inr (.inl ⟨u,h₄ e⟩)
  exact .inl ⟨h,e⟩


theorem Suitable.second (h : Suitable C K T U A) (ht : 2 ≤ T) (hk : K ≤ T)
    (hq : q ≤ K) (hp : 0 < p) (hp' : p ≤ T+1) :
    Apart C (U*(p*A)) (U*((q*p+1)*C)) := by
  have ha : p ≤ T^2 := hp'.trans (succ_power (n:=1) ht (by simp))
  have hb : q*p ≤ T^3 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (hq.trans hk) ha
  have hc := succ_power ht hb
  exact of_not_not fun he => h.2 ⟨p,q*p+1,hp,by omega,
    ha.trans (Nat.pow_le_pow_right (by omega) (by decide)),hc,he⟩

theorem Suitable.move {N : ℕ} (h : Suitable C K T U A)
    (ht : 2 ≤ T) (hk : K ≤ T) (hu : T ≤ U) (hc : 0 < C)
    (hn : 0 < N) (hl : N*C ≤ A) (hr : A ≤ K*C) :
    ∃ M X, N ≤ M ∧ Move C A U M X := by
  let q := A/C
  let z := A%C
  have hq : N ≤ q := (Nat.le_div_iff_mul_le hc).mpr hl
  have hq' : q ≤ K := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self A C).trans hr) hc
  have ha : A = q*C+z := by rw [mul_comm q]; exact (Nat.div_add_mod A C).symm
  have hz : z < C := Nat.mod_lt _ hc
  have hz' : C ≤ T*z := by
    have hh : Apart C (T*(1*A)) (T*(q*C)) :=
      of_not_not fun hh => h.1 ⟨1,q,by decide,by omega,by omega,hq',hh⟩
    rw [one_mul,ha,mul_add] at hh
    unfold Apart at hh
    omega
  have hp : 0 < z := Nat.pos_of_mul_pos_left (hc.trans_le hz')
  let b := C/z
  let X := C%z
  have hb : 0 < b := Nat.div_pos hz.le hp
  have hb' : b ≤ T := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self C z).trans hz') hp
  have he : C = b*z+X := by rw [mul_comm b]; exact (Nat.div_add_mod C z).symm
  have hx : X < z := Nat.mod_lt _ hp
  have h₁ := h.second ht hk hq' hb (by omega)
  have h₂ := h.second ht hk hq' (show 0 < b+1 by omega) (by omega)
  have h₃ : b*A + X = (q*b+1)*C := by rw [ha]; linear_combination -he
  have h₄ : (b+1)*A = (q*(b+1)+1)*C + (z-X) := by
    have hs := Nat.sub_add_cancel hx.le
    rw [ha]
    linear_combination -he - hs
  rw [← h₃,mul_add] at h₁
  rw [h₄,mul_add] at h₂
  unfold Apart at h₁ h₂
  have h₅ : U ≤ U^41 := Nat.le_self_pow (by decide) _
  have hm : q*b ≤ U^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨q*b,X,hq.trans (Nat.le_mul_of_pos_right _ hb),Nat.mul_pos (by omega) hb,
    hm.trans (Nat.pow_le_pow_right (by omega) (by decide)),?_,
    le_trans (by omega : C ≤ U*X) (Nat.mul_le_mul_right _ h₅),q,b,z,
    by omega,hb,rfl,(show q ≤ U by omega).trans (Nat.le_self_pow (by decide) _),
    ha,hz,he,le_trans (by omega : C ≤ U*(z-X)) (Nat.mul_le_mul_right _ h₅)⟩
  have := Nat.le_mul_of_pos_left z hb
  omega

end ShortGCD.Acceleration
