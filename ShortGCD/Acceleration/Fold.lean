module

public import ShortGCD.Acceleration.Progression

@[expose] public section

/-! # Compressing subset sums into an interval

At each step, offsets from a widely separated pair of translated
sets become positive signed differences. One more summand is
allowed after each compression.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {P Q S : ℕ → Prop} {a b c d h i j k m n r u v w x y D G H : ℕ}


inductive Sums (P : ℕ → Prop) : ℕ → ℕ → Prop
  | nil : Sums P 0 0
  | snoc {k u v : ℕ} (h : Sums P k u) (hp : P v) : Sums P (k+1) (u+v)

theorem Sums.bound (h : Sums P k u) (hb : ∀ x, P x → x ≤ b) : u ≤ k*b := by
  induction h with
  | nil => simp
  | snoc h hp ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (hb _ hp)

theorem Sums.widen (h : Sums P k u) (hf : ∀ i, P i → Q i) : Sums Q k u := by
  induction h with
  | nil => exact .nil
  | snoc _ hp ih => exact ih.snoc (hf _ hp)

theorem Sums.increase (h : Sums P k u) (hz : P 0) (hl : k ≤ n) : Sums P n u := by
  induction n, hl using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.snoc hz

theorem Sums.shift (h : Sums P k u) (hk : 0 < k)
    (hf : ∀ i, P i → Q i) (he : ∀ i, P i → Q (i+m)) : Sums Q k (u+m) := by
  cases h with
  | nil => omega
  | snoc h hp =>
    rw [Nat.add_assoc]
    exact (h.widen hf).snoc (he _ hp)

theorem Sums.rep (hx : P x) (k : ℕ) : Sums P k (k*x) := by
  induction k with
  | zero => rw [zero_mul]; exact .nil
  | succ k ih => rw [Nat.succ_mul]; exact ih.snoc hx

theorem Sums.singleton (hx : P x) : Sums P 1 x := by simpa using rep hx 1

def Pure (S : ℕ → Prop) (d : ℕ) (P : ℕ → Prop) (k : ℕ) :=
  ∀ u v, Sums P k u → Sums P k v → v ≤ u → Get S d (u-v)

theorem Pure.one (hs : ∀ i, P i → Get S d (D+i))
    (hl : ∀ i, P i → i < D) : Pure S (d+1) P 1 := by
  intro u v hu hv he
  have hp : ∀ i, Sums P 1 i → P i := by
    intro i hi
    cases hi with
    | snoc hz hp =>
      cases hz
      rwa [zero_add]
  have := hl _ (hp u hu)
  exact (hs u (hp u hu)).difference (hs v (hp v hv)) (by omega) (by omega)

theorem Pure.drop (g : Pure S d Q k) (hk : 0 < k) (hz : P 0)
    (hf : ∀ i, P i → Q i) (he : ∀ i, P i → Q (i+m))
    (hl : ∀ i, P i → i ≤ b) (hm : 4*(k*b) < m) :
    Pure S (d+1) P (k+1) := by
  have aux : ∀ u v, Sums P k u → Sums P k v → Get S d (u+m-v) := by
    intro u v hu hv
    have := hv.bound hl
    exact g _ _ (hu.shift hk hf he) (hv.widen hf) (by omega)
  intro u v hu hv h
  cases hu with
  | @snoc k₁ s y ha hy =>
    cases hv with
    | @snoc k₂ t z hb hz' =>
      have hu := Sums.increase (Sums.singleton hy) hz hk
      have hv := Sums.increase (Sums.singleton hz') hz hk
      have := ha.bound hl
      have := hb.bound hl
      have := hu.bound hl
      have := hv.bound hl
      exact (aux s t ha hb).difference (aux z y hv hu) (by omega) (by omega)



theorem lift_half (hm : 0 < m) (hd : x ∣ m)
    (ha : Get S d D) (hb : Get S d (D+m)) (hc : Get S d (m+m)) :
    ∃ u, m ≤ u ∧ u < m+m ∧ Get S (d+1) u ∧ u%x = D%x := by
  let r := D%(m+m)
  have hr : r < m+m := Nat.mod_lt _ (by omega)
  have he : r%x = D%x := Nat.mod_mod_of_dvd _ (dvd_add hd hd)
  by_cases hh : m ≤ r
  · exact ⟨r,hh,hr,ha.reduce hc (by omega),he⟩
  · have hh' : (D+m)%(m+m) = r+m := by
      rw [← Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt (by unfold r at *; omega)
    have hv := hb.reduce hc (by omega)
    rw [hh'] at hv
    refine ⟨r+m,by omega,by omega,hv,?_⟩
    obtain ⟨y,rfl⟩ := hd
    rwa [Nat.add_mul_mod_self_left]

theorem gcd_sub (hu : u%x = D%x) (hl : m ≤ u) (hd : x ∣ m) :
    Nat.gcd x (u-m) = Nat.gcd x D := by
  have he : u%x = (u-m)%x := by
    have hh := congrArg (fun v => v%x) (Nat.sub_add_cancel hl)
    obtain ⟨y,rfl⟩ := hd
    rwa [Nat.add_mul_mod_self_left,eq_comm] at hh
  rw [Nat.gcd_rec x (u-m),← he,hu,← Nat.gcd_rec]

theorem Pure.ready (g : Pure S d P (H+2)) (hx : 0 < x) (hd : x ∣ m)
    (hm : 4*((H+2)*x) < m) (h₀ : P 0) (h₁ : P x) (h₂ : P m)
    (ha : Get S d D) (hb : Get S d (D+m)) (hg : Nat.gcd x D ≤ G) :
    Ready S (d+3) H G := by
  have hz := Sums.increase Sums.nil h₀ (show 0 ≤ H+2 by omega)
  have hmk : Sums P (H+2) m := (Sums.singleton h₂).increase h₀ (by omega)
  have hmx : Sums P (H+2) (m+m) := ((Sums.singleton h₂).snoc h₂).increase h₀ (by omega)
  have hneg : ∀ j ≤ H, Get S d (m-j*x) := by
    intro j hj
    have := Nat.mul_le_mul_right x (show j ≤ H+2 by omega)
    exact g _ _ hmk ((Sums.rep h₁ j).increase h₀ (by omega)) (by omega)
  have hpos : ∀ j ≤ H, Get S d (m+j*x) := by
    intro j hj
    rw [Nat.add_comm]
    exact g _ _ (((Sums.rep h₁ j).snoc h₂).increase h₀ (by omega)) hz (Nat.zero_le _)
  have hp : ∀ j, 0 < j → j ≤ H+1 → Get S (d+2) (j*x) := by
    intro j _ hj
    exact (g _ _ ((Sums.rep h₁ j).increase h₀ (by omega)) hz (Nat.zero_le _)).mono (by omega)
  obtain ⟨u,hl,hu,hv,he⟩ := lift_half (by omega) hd ha hb (g _ _ hmx hz (Nat.zero_le _))
  rw [Nat.add_mul] at hm
  by_cases hh : u < 2*(m-H*x)
  · apply ready_from hx (show Nat.gcd x (u-m) ≤ G by rwa [gcd_sub he hl hd]) hp
    intro j hj
    have := Nat.mul_le_mul_right x hj
    exact hv.difference ((hneg j hj).mono (Nat.le_succ _)) (by omega) (by omega)
  · have hg' : Nat.gcd x (u-(m+H*x)) ≤ G := by
      rwa [gcd_sub he (by omega) (dvd_add hd (dvd_mul_left _ _))]
    apply ready_from hx hg' hp
    intro j hj
    have := Nat.mul_le_mul_right x hj
    have ht := (hpos (H-j) (by omega)).mono (Nat.le_succ _)
    rw [Nat.sub_mul] at ht
    exact hv.difference ht (by omega) (by omega)


def translated (P : ℕ → Prop) (m : ℕ) (u : ℕ) := P u ∨ ∃ i, P i ∧ u = i+m

structure Layers (H x b n : ℕ) (P : ℕ → Prop) : Prop where
  zero : P 0
  bound : ∀ u, P u → u ≤ b*x
  finish : ∀ {S : ℕ → Prop} {d D G : ℕ}, (∀ u, P u → Get S d (D+u)) →
    Pure S d P (H+2-n) → Nat.gcd x D ≤ G → Ready S (d+n+3) H G

theorem Layers.extend (h : Layers H x b n P) (hn : n < H+1)
    (hx : 0 < x) (hm : 4*((H+2)*b) < m) : Layers H x (b+m) (n+1) (translated P (m*x)) := by
  refine ⟨.inl h.zero,?_,?_⟩
  · intro u hu
    rw [Nat.add_mul]
    rcases hu with hp|⟨i,hi,rfl⟩
    · have := h.bound _ hp
      omega
    · exact Nat.add_le_add_right (h.bound _ hi) _
  · intro S d D G ha hb hg
    have hl : 4*((H+2-(n+1))*(b*x)) < m*x := by
      rw [← mul_assoc (H+2-(n+1)),← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right b
        (show H+2-(n+1) ≤ H+2 by omega))).trans_lt hm) hx
    have hp := hb.drop (by omega) h.zero (fun i hi => .inl hi)
      (fun i hi => .inr ⟨i,hi,rfl⟩) h.bound hl
    rw [show H+2-(n+1)+1 = H+2-n by omega] at hp
    rw [show d+(n+1) = d+1+n by omega]
    exact h.finish (fun u hu => (ha _ (.inl hu)).mono (by omega)) hp hg

def initial (x m u : ℕ) := u=0 ∨ u=x ∨ u=m*x ∨ u=x+m*x

theorem Layers.start (hx : 0 < x) (hm : 4*(H+2) < m) :
    Layers H x (1+m) 0 (initial x m) := by
  refine ⟨.inl rfl,?_,?_⟩
  · intro u hu
    rw [add_mul,one_mul]
    unfold initial at hu
    omega
  · intro S d D G ha hb hg
    have hl := Nat.mul_lt_mul_of_pos_right hm hx
    rw [mul_assoc] at hl
    exact hb.ready hx (dvd_mul_left _ _) hl (.inl rfl) (.inr (.inl rfl))
      (.inr (.inr (.inl rfl))) (ha _ (.inl rfl)) (ha _ (.inr (.inr (.inl rfl)))) hg

theorem Layers.close (h : Layers H x b (H+1) P)
    (ha : ∀ u, P u → Get S d (D+u)) (hl : b*x < D) (hg : Nat.gcd x D ≤ G) :
    Ready S (d+H+5) H G := by
  have hp := Pure.one ha (fun i hi => (h.bound i hi).trans_lt hl)
  rw [show d+H+5 = d+1+(H+1)+3 by omega]
  apply h.finish (fun u hu => (ha u hu).mono (by omega)) _ hg
  rwa [show H+2-(H+1) = 1 by omega]

end ShortGCD.Acceleration
