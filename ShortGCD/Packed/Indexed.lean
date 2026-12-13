module

public import ShortGCD.Packed.Relations
public import ShortGCD.Deterministic.Segment

@[expose] public section

/-! # Remainders and the signed coefficients of the second input -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix

open GreedyProbe Deterministic.Initialization

variable {e : ℕ → ℕ} {N i j d H : ℕ} {p q : Point}

lemma signed_basis (s : Segment e N) (hi : i+1 ≤ N) :
    ∃ u v : ℕ, 0 < u ∧ v ≤ u ∧ e 0 = u*e i+v*e (i+1) ∧
      ∃ σ c t : ℤ, σ.natAbs = 1 ∧
        (e i:ℤ) = -σ*v*e 1+c*e 0 ∧ (e (i+1):ℤ) = σ*u*e 1+t*e 0 := by
  induction i with
  | zero => exact ⟨1,0,by decide,by decide,by simp,1,1,0,by decide,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨u,v,hu,hv,he,σ,c,t,hσ,hc,ht⟩ := ih (by omega)
    let r := digit e i
    have hr : 0 < r := digit_pos s (by omega)
    have hf : e i = r*e (i+1)+e (i+2) := equation s hi
    have hg : (e i:ℤ) = r*e (i+1)+e (i+2) := by exact_mod_cast hf
    refine ⟨u*r+v,u,by positivity,(Nat.le_mul_of_pos_right _ hr).trans (Nat.le_add_right ..),
      ?_,-σ,t,c-r*t,by simpa using hσ,by simpa using ht,?_⟩
    · rw [he,hf]; ring
    push_cast
    linear_combination hc - hg - (r:ℤ)*ht

structure Indexed (e : ℕ → ℕ) (H i : ℕ) (p : Point) : Prop where
  value : p false = e (i+1)
  row : Row (e 0) (e 1) H p
  pos : ∀ j, 0 < weight p j
  lower : weight p true*e i ≤ e 0
  upper : e 0 ≤ 2*weight p true*e i

theorem indexed (s : Segment e N) (hn : e 0 ≤ H*e N) (hi : i+1 ≤ N) :
    ∃ p, Indexed e H i p := by
  obtain ⟨u,v,hu,hv,he,σ,c,t,hσ,_,ht⟩ := signed_basis s hi
  have h₁ := s.mono (show i ≤ i+1 by omega) hi
  have h₂ := Nat.mul_le_mul hv h₁
  have h₃ : u ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (s.pos N le_rfl)
    exact (Nat.mul_le_mul_left _ (s.mono (by omega : i ≤ N) le_rfl)).trans
      (by omega)
  let p : Point := fun j => if j then σ*u else e (i+1)
  have h₄ : weight p true = u := by simp [weight,p,Int.natAbs_mul,hσ]
  have h₅ : weight p false = e (i+1) := by simp [weight,p]
  refine ⟨p,rfl,⟨?_,h₄.le.trans h₃,⟨t,ht⟩⟩,?_,?_,?_⟩
  · rw [h₅]
    exact (s.mono (Nat.zero_le _) hi).trans (Nat.le_mul_of_pos_left _ (hu.trans_le h₃))
  · intro j
    cases j
    · rw [h₅]; exact s.pos _ hi
    · rw [h₄]; exact hu
  · rw [h₄]; omega
  · rw [h₄,mul_assoc]; omega

def stride (d : ℕ) := 2*(d+6)

lemma both (s : Segment e N) (hp : Indexed e H i p) (hq : Indexed e H j q)
    (hj : j+1 ≤ N) (hl : i+stride d ≤ j) :
    32*2^d*weight q false ≤ weight p false ∧
      32*2^d*weight p true ≤ weight q true := by
  unfold stride at hl
  have hfac : 32*2^d = 2^(d+5) := by rw [pow_add,mul_comm]; norm_num
  rw [hfac]
  constructor
  · simp only [weight,hp.value,hq.value,Int.natAbs_natCast]
    exact decay s (by omega) hj
  have h := decay s (i:=i) (j:=j) (t:=d+6) hl (by omega)
  have h₁ := ((Nat.mul_le_mul_left (weight p true) h).trans hp.lower).trans hq.upper
  rw [show d+6 = (d+5)+1 by omega,pow_succ'] at h₁
  have h₂ : 2*(2^(d+5)*weight p true)*e j ≤ 2*weight q true*e j := by
    convert h₁ using 1
    ring
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_right h₂ (s.pos j (by omega))) (by decide)

end Prefix

end ShortGCD.Packed
