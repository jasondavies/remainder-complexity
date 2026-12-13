module

public import ShortGCD.Deterministic.LocalHeight

@[expose] public section

/-! # Excluding simultaneous small errors

If two values are both very close to small rational multiples
of the center, eliminating the center contradicts separation.
The same argument handles the two tests in a move.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {A B C T L W E p q r s : ℕ}

def Approx (C T A L W E : ℕ) : Prop :=
  ∃ p q, 0 < p ∧ p ≤ T^L ∧ 0 < q ∧ q ≤ T^W ∧
    T^E * (p*A) < T^E * (q*C) + C ∧
    T^E * (q*C) < T^E * (p*A) + C

private lemma eliminate (hp : 0 < s) (hq : 0 < q)
    (ha : T^E * (p*A) < T^E * (q*C) + C)
    (hb : T^E * (s*C) < T^E * (r*B) + C) :
    T^E * (s*p*A) < T^E * (q*r*B) + (s+q)*C := by
  have h₁ := Nat.mul_lt_mul_of_pos_left ha hp
  have h₂ := Nat.mul_lt_mul_of_pos_left hb hq
  rw [mul_add] at h₁ h₂
  rw [add_mul]
  linear_combination h₁ + h₂

private lemma drop_scale (ht : 2 ≤ T) (hs : s ≤ T^W) (hq : q ≤ T^W)
    (hu : E = L+W+2+(W+1))
    (h : T^E * A < T^E * B + (s+q)*C) :
    T^(L+W+2) * A < T^(L+W+2) * B + C := by
  have hl : s+q ≤ T^(W+1) :=
    (Nat.add_le_add hs hq).trans (by
      rw [pow_succ',← two_mul]
      exact Nat.mul_le_mul_right _ ht)
  apply Nat.lt_of_mul_lt_mul_left (a:=T^(W+1))
  rw [mul_add,← mul_assoc,← mul_assoc _ _ B,← pow_add,add_comm (W+1),← hu]
  exact h.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)

lemma Reliable.exclude (h : Reliable C T A B) (ht : 2 ≤ T) (hu : L+W ≤ 24)
    (he : E = L+W+2+(W+1)) (ha : Approx C T A L W E) (hb : Approx C T B L W E) :
    False := by
  obtain ⟨p,q,hp,_,hq,hq',ha₁,ha₂⟩ := ha
  obtain ⟨r,s,hr,hr',hs,hs',hb₁,hb₂⟩ := hb
  have h₁ := drop_scale ht hs' hq' he (eliminate hs hq ha₁ hb₂)
  have h₂ := drop_scale ht hq' hs' he (eliminate hq hs hb₁ ha₂)
  have h₃ : q*r ≤ T^(L+W) := by
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul hq' hr'
  have h₄ := h (L+W) hu _ _ (Nat.mul_pos hs hp) (Nat.mul_pos hq hr) h₃
  unfold Apart at h₄
  omega

def Viable (C T A : ℕ) : Prop :=
  ¬Approx C T A 0 3 9 ∧ ¬Approx C T A 10 14 41

lemma viable_one {F : ℕ} (ht : 2 ≤ T) (hab : Reliable C T A B)
    (hbf : Reliable C T B F) (haf : Reliable C T A F) :
    Viable C T A ∨ Viable C T B ∨ Viable C T F := by
  have h₁ := hab.exclude (L:=0) (W:=3) (E:=9) ht (by decide) rfl
  have h₂ := hbf.exclude (L:=0) (W:=3) (E:=9) ht (by decide) rfl
  have h₃ := haf.exclude (L:=0) (W:=3) (E:=9) ht (by decide) rfl
  have h₄ := hab.exclude (L:=10) (W:=14) (E:=41) ht (by decide) rfl
  have h₅ := hbf.exclude (L:=10) (W:=14) (E:=41) ht (by decide) rfl
  have h₆ := haf.exclude (L:=10) (W:=14) (E:=41) ht (by decide) rfl
  by_cases h : Approx C T A 0 3 9
  · by_cases e : Approx C T B 10 14 41
    · exact .inr (.inr ⟨h₃ h,h₅ e⟩)
    · exact .inr (.inl ⟨h₁ h,e⟩)
  by_cases e : Approx C T A 10 14 41
  · by_cases u : Approx C T B 0 3 9
    · exact .inr (.inr ⟨h₂ u,h₆ e⟩)
    · exact .inr (.inl ⟨u,h₄ e⟩)
  exact .inl ⟨h,e⟩

lemma Vicinity.candidate {v : ℕ → ℕ} {k i g D : ℕ} (H : Vicinity v k C i g D) :
    ∃ j, i ≤ j ∧ j ≤ i+2 ∧ Viable C (2^D) (v j) := by
  have h := viable_one H.base (H.consecutive (j:=i) le_rfl (by omega))
    (H.consecutive (j:=i+1) (by omega) le_rfl) H.endpoints
  rcases h with h|h|h
  · exact ⟨i,le_rfl,by omega,h⟩
  · exact ⟨i+1,by omega,by omega,h⟩
  · exact ⟨i+2,by omega,le_rfl,h⟩

end ShortGCD.Deterministic.Initialization
