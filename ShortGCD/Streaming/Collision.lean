module

public import ShortGCD.Streaming.Cell

@[expose] public section

/-! # A prefix which cannot be compressed to fewer registers

A box contains more perturbations than tuples of retained values.
Their difference gives a perturbation of a common multiple, invisible
in all retained registers and to all zero tests.
-/

namespace ShortGCD.Streaming.Lower

open Finset

variable {m k n B H d : ℕ}

abbrev Noise (m d : ℕ) := Fin m → Fin d

def center (u : Point m) (d : ℕ) : Point m := fun i => d*u i

def add (u : Point m) (a : Noise m d) : Point m := fun i => d*u i + a i

def shift (u : Point m) (a b : Noise m d) : Point m := fun i => d*u i + a i - b i

variable {u v x y : Point m} {a b : Noise m d}

lemma near_center (hd : 0 < d) (u : Point m) : Near u (center u d) d :=
  ⟨hd,fun i => by simp [center]⟩

lemma near_add (hd : 0 < d) (u : Point m) (a : Noise m d) : Near u (add u a) d := by
  refine ⟨hd,fun i => ?_⟩
  simp [add,le_of_lt (a i).isLt]

lemma near_shift (hu : ∀ i, 2 ≤ u i) (hd : 0 < d) (a b : Noise m d) :
    Near u (shift u a b) d := by
  refine ⟨hd,fun i => ?_⟩
  have h₁ := Nat.mul_le_mul_left d (hu i)
  have h₂ := (a i).isLt
  have h₃ := (b i).isLt
  unfold shift
  rw [abs_le]
  omega

lemma box_bounds (h : Box n B u) (hn : Near u x d) (i : Fin m) :
    d ≤ x i ∧ x i ≤ d*(B+1) := by
  have h₁ := Nat.mul_le_mul_left d (h.size i).1
  have h₂ := Nat.mul_le_mul_left d (h.size i).2
  have hi := abs_le.mp (hn.2 i)
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma miss (hu : ∀ i, 2 ≤ u i) (hab : a ≠ b) : ¬∀ i, d ∣ shift u a b i := by
  intro hd
  apply hab
  funext i
  apply Fin.ext
  have h₁ := Nat.mul_le_mul_left d (hu i)
  have h₂ := (b i).isLt
  have he : shift u a b i + b i = d*u i + a i := by unfold shift; omega
  have hr := congrArg (· % d) he
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd i),zero_add,Nat.mod_mod,
    Nat.mod_eq_of_lt (b i).isLt,Nat.mul_add_mod,Nat.mod_eq_of_lt (a i).isLt] at hr
  exact hr.symm

lemma cancel (c : Row m) (h : Box n B u) (a b : Noise m d)
    (he : dot c (add u a) = dot c (add u b)) : dot c (center u d) = dot c (shift u a b) := by
  have hs : dot c (center u d) + dot c (add u a) = dot c (shift u a b) + dot c (add u b) := by
    unfold dot
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,← mul_add]
    congr 1
    have h₁ := Nat.mul_le_mul_left d (h.size i).1
    have h₂ := (b i).isLt
    unfold center add shift
    omega
  exact add_right_cancel (he ▸ hs)

lemma collide (hk : k < m) (h : Box n B u) (hd : d = (B+2)^m)
    (F : Fin k → Point m → ℕ) (ht : ∀ j, Term n (F j)) :
    ∃ a b : Noise m d, a ≠ b ∧ ∀ j, F j (add u a) = F j (add u b) := by
  have hp : 0 < d := hd.symm ▸ by positivity
  let G : Noise m d → Fin k → Fin (d*(B+2)) :=
    fun a j => ⟨F j (add u a),lt_of_le_of_lt ((ht j).bound (fun i => (box_bounds h
      (near_add hp u a) i).2)) (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp)⟩
  have hc : Fintype.card (Fin k → Fin (d*(B+2))) < Fintype.card (Noise m d) := by
    simp only [Noise,Fintype.card_fun,Fintype.card_fin,mul_pow]
    calc
      _ < d^k * d := Nat.mul_lt_mul_of_pos_left (by
        exact (Nat.pow_lt_pow_right (by omega : 1 < B+2) hk).trans_eq hd.symm) (by positivity)
      _ = d^(k+1) := (pow_succ ..).symm
      _ ≤ d^m := Nat.pow_le_pow_right hp hk
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt G hc
  exact ⟨a,b,hab,fun j => congrArg Fin.val (congrFun he j)⟩

def SameTests (n : ℕ) (x y : Point m) :=
  ∀ f, Term n f → (f x = 0 ↔ f y = 0)

def cap (m n : ℕ) := (bound m n+2)^m * (bound m n+1)

def answer (x : Point m) (z : ℕ) := Nat.gcd ((List.ofFn x).foldl Nat.gcd 0) z

lemma dvd_fold (d a : ℕ) (xs : List ℕ) :
    d ∣ xs.foldl Nat.gcd a ↔ d ∣ a ∧ ∀ b ∈ xs, d ∣ b := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    simp [ih,Nat.dvd_gcd_iff,and_assoc]

lemma dvd_answer (x : Point m) (d : ℕ) : d ∣ answer x d ↔ ∀ i, d ∣ x i := by
  simp [answer,Nat.dvd_gcd_iff,dvd_fold,List.mem_ofFn]

/-- The prefix x and the possible last entry d are chosen *before*
the k values to keep. Even access to the truth table of every zero
test through depth n cannot resolve the collision with the prefix y. -/
theorem incompressible (hk : k < m) (n : ℕ) :
    ∃ (x : Point m) (d : ℕ),
      (∀ i, 0 < x i ∧ x i ≤ cap m n) ∧ 0 < d ∧ d ≤ cap m n ∧
      ∀ F : Fin k → Point m → ℕ, (∀ j, Term n (F j)) →
        ∃ y : Point m, (∀ i, 0 < y i ∧ y i ≤ cap m n) ∧
          SameTests n x y ∧ (∀ j, F j x = F j y) ∧ answer x d ≠ answer y d := by
  obtain ⟨u,h⟩ := box_exists m n
  let d := (bound m n+2)^m
  have hd : 0 < d := by unfold d; positivity
  have good (x) (hx : Near u x d) (i) : 0 < x i ∧ x i ≤ cap m n :=
    ⟨hd.trans_le (box_bounds h hx i).1,(box_bounds h hx i).2⟩
  have hx := near_center hd u
  refine ⟨center u d,d,good _ hx,hd,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),?_⟩
  intro F ht
  obtain ⟨a,b,hab,he⟩ := collide hk h (d:=d) rfl F ht
  have hs (i) := (h.size i).1
  have hy := near_shift hs hd a b
  refine ⟨shift u a b,good _ hy,?_,?_,?_⟩
  · intro f hf
    obtain ⟨_,_,ht⟩ := h.linear f hf
    exact (ht _ _ hx).2.trans (ht _ _ hy).2.symm
  · intro j
    obtain ⟨c,_,hc⟩ := h.linear _ (ht j)
    have he' : dot c (add u a) = dot c (add u b) := by
      rw [← (hc _ _ (near_add hd u a)).1,← (hc _ _ (near_add hd u b)).1,he j]
    have hg := cancel c h a b he'
    rw [← (hc _ _ hx).1,← (hc _ _ hy).1] at hg
    exact_mod_cast hg
  · intro e
    have h₁ : d ∣ answer (center u d) d := (dvd_answer ..).mpr (fun i => dvd_mul_right ..)
    exact miss hs hab ((dvd_answer ..).mp (e ▸ h₁))

end ShortGCD.Streaming.Lower
