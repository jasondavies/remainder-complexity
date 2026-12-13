module

public import ShortGCD.Deterministic.Growth

@[expose] public section

/-! # Selecting a cut in a weighted sequence

A cut is tested on every interval which starts or ends there.
On each side the total positive weight of failing positions is at
most the total penalty. The proof jumps over a witnessing interval
when a test fails.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {u w f g : ℕ → ℕ} {i j m n K N : ℕ}

def mass (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f i

@[simp] lemma mass_zero (f : ℕ → ℕ) : mass f 0 = 0 := sum_range_zero _

@[simp] lemma mass_succ (f : ℕ → ℕ) (n : ℕ) :
    mass f (n+1) = mass f n + f n := sum_range_succ f n

lemma mass_mono (f : ℕ → ℕ) : Monotone (mass f) :=
  monotone_nat_of_le_succ fun _ => by simp

lemma mass_add (f g : ℕ → ℕ) (n : ℕ) :
    mass (fun i => f i + g i) n = mass f n + mass g n := sum_add_distrib

lemma mass_const (k n : ℕ) : mass (fun _ => k) n = n*k := by simp [mass]

lemma mass_scale (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    mass (fun i => k*f i) n = k * mass f n := (mul_sum ..).symm

lemma mass_le (h : ∀ i < n, f i ≤ g i) : mass f n ≤ mass g n :=
  sum_le_sum fun i hi => h i (mem_range.mp hi)

lemma mass_lower (h : ∀ i < n, 0 < f i) : n ≤ mass f n := by
  simpa only [mass_const,Nat.mul_one] using
    (mass_le (f:=fun _ => 1) (g:=f) (n:=n) h)

lemma mass_upper (h : ∀ i < n, f i ≤ K) : mass f n ≤ n*K := by
  simpa only [mass_const] using (mass_le (g:=fun _ => K) h)

lemma mass_interval (h : i ≤ j) (hfg : ∀ t, i ≤ t → t < j → f t ≤ g t) :
    mass f j + mass g i ≤ mass f i + mass g j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have ht := hfg j h (by omega)
    have := ih (fun _ h₁ h₂ => hfg _ h₁ (by omega))
    rw [mass_succ,mass_succ]
    omega

lemma mass_forward (f : ℕ → ℕ) (i n : ℕ) :
    mass f i + mass (fun t => f (i+t)) n = mass f (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mass_succ,← add_assoc,ih,← Nat.add_assoc,mass_succ]

lemma mass_reverse (f : ℕ → ℕ) (h : n ≤ i) :
    mass f (i-n) + mass (fun t => f (i-1-t)) n = mass f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mass_succ f (i-(n+1))
    rw [show i-(n+1)+1 = i-n by omega] at he
    rw [mass_succ,show i-1-n = i-(n+1) by omega]
    have := ih (by omega)
    omega

def PassRight (u w : ℕ → ℕ) (N i : ℕ) : Prop :=
  ∀ j, i ≤ j → j ≤ N → mass u i + mass w j ≤ mass u j + mass w i

def PassLeft (u w : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j ≤ i+1, mass u j + mass w (i+1) ≤ mass u (i+1) + mass w j

def lost (u : ℕ → ℕ) (p : ℕ → Prop) (i : ℕ) := if p i then 0 else u i

lemma lost_le (u : ℕ → ℕ) (p : ℕ → Prop) (i : ℕ) : lost u p i ≤ u i := by
  unfold lost
  split <;> omega

lemma lost_right (u w : ℕ → ℕ) (N : ℕ) :
    mass (lost u (PassRight u w N)) N ≤ mass w N := by
  let a := lost u (PassRight u w N)
  suffices ∀ l i, i+l = N → mass a N + mass w i ≤ mass a i + mass w N by
    simpa [a] using this N 0 (by omega)
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro i hi
    by_cases he : i = N
    · rw [he]
    by_cases hp : PassRight u w N i
    · have ha : a i = 0 := ite_eq_left hp
      have ht := ih (l-1) (by omega) (i+1) (by omega)
      rw [mass_succ,mass_succ,ha] at ht
      omega
    · unfold PassRight at hp
      push Not at hp
      obtain ⟨j,h₁,h₂,h₃⟩ := hp
      have hl : i < j := by
        rcases h₁.eq_or_lt with rfl|h
        · omega
        exact h
      have ht := ih (N-j) (by omega) j (by omega)
      have hu := mass_interval (f:=a) (g:=u) h₁ (fun t _ _ => lost_le _ _ t)
      omega

lemma lost_left (u w : ℕ → ℕ) (N : ℕ) :
    mass (lost u (PassLeft u w)) N ≤ mass w N := by
  let a := lost u (PassLeft u w)
  change mass a N ≤ _
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero => simp
    | succ i =>
      by_cases hp : PassLeft u w i
      · have ha : a i = 0 := ite_eq_left hp
        rw [mass_succ,mass_succ,ha]
        have := ih i (by omega)
        omega
      · unfold PassLeft at hp
        push Not at hp
        obtain ⟨j,h₁,h₂⟩ := hp
        have hl : j < i+1 := by
          rcases h₁.eq_or_lt with h|h
          · rw [h] at h₂
            omega
          exact h
        have ht := ih j hl
        have hu := mass_interval (f:=a) (g:=u) h₁ (fun t _ _ => lost_le _ _ t)
        omega


/-- The first and last `m` positions are excluded. -/
lemma cut (hu : ∀ i, u i ≤ K) (hm : 2*m ≤ N)
    (hw : 2*mass w N + 2*(m*K) < mass u N) :
    ∃ i, m ≤ i ∧ i+m < N ∧ 0 < u i ∧ PassRight u w N i ∧ PassLeft u w i := by
  by_contra! h
  let a := lost u (PassRight u w N)
  let b := lost u (PassLeft u w)
  have hm' : m ≤ N-m := by omega
  have ht : mass u (N-m) + mass (fun i => a i + b i) m ≤
      mass u m + mass (fun i => a i + b i) (N-m) := by
    apply mass_interval hm'
    intro t h₁ h₂
    by_cases hp : 0 < u t
    · have hh := h t h₁ (by omega) hp
      dsimp [a,b,lost]
      split_ifs <;> first | omega | grind
    omega
  rw [mass_add,mass_add] at ht
  have hl : mass u m ≤ m*K := mass_upper fun i _ => hu i
  have hr := mass_interval (f:=u) (g:=fun _ => K) (Nat.sub_le N m) (fun t _ _ => hu t)
  rw [mass_const,mass_const,Nat.sub_mul] at hr
  have ha : mass a (N-m) ≤ mass w N :=
    (mass_mono a (Nat.sub_le N m)).trans (lost_right u w N)
  have hb : mass b (N-m) ≤ mass w N :=
    (mass_mono b (Nat.sub_le N m)).trans (lost_left u w N)
  omega

lemma PassRight.forward {h : ℕ} (hp : PassRight u w N h) (hn : h+n ≤ N) :
    mass (fun t => w (h+t)) n ≤ mass (fun t => u (h+t)) n := by
  have := hp (h+n) (Nat.le_add_right ..) hn
  have := mass_forward w h n
  have := mass_forward u h n
  omega

lemma PassLeft.backward {h : ℕ} (hp : PassLeft u w h) (hn : n ≤ h) :
    mass (fun t => w (h-1-t)) n ≤ mass (fun t => u (h-1-t)) n + u h := by
  have ht := hp (h-n) (by omega)
  rw [mass_succ,mass_succ] at ht
  have := mass_reverse w hn
  have := mass_reverse u hn
  omega

end ShortGCD.Deterministic.Initialization
