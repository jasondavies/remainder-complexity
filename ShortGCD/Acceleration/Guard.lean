module

public import ShortGCD.Acceleration.Formula

@[expose] public section

/-! # Separation for nonzero formal rows and their differences
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {f g : Formula}

/-- Height of the exact formal row generated with the actual quotients. -/
theorem Formula.Legal.bound (h : Formula.Legal e n d f)
    (hc : 0 < C) (s : Window.Bounded C e N) (hr : 2*(height C n d+1)+1 ≤ N) :
    small (f.row e) (2^height C n d) := by
  induction h with
  | @leaf d i hi =>
    have := height_lower hc n d
    have hn : n ≤ N := by omega
    exact (entry_small s.toSegment hi hn (s.bound n hn)).mono (exp_le (by omega))
  | @rem d f g hf hg hg' ih ih' =>
    have hl := height_increase hc n d
    let j := 2*(height C n d+1)+1
    have hj : j ≤ N := by unfold j; omega
    have hh := positive_later s.toSegment hj (height_of_get hc s hj hg.get) hg'
    have hu : f.run e ≤ e 0 := hf.get.le (by
      rintro u ⟨i,hi,rfl⟩
      have := height_lower hc n d
      exact s.toSegment.mono (Nat.zero_le _) (by omega))
    have hq : f.run e / g.run e ≤ 2^(C*j) := by
      apply Nat.le_of_mul_le_mul_right _ hg'
      exact (Nat.div_mul_le_self ..).trans (hu.trans ((s.bound _ hj).trans
        (Nat.mul_le_mul_left _ hh)))
    apply ((ih hj).submul (ih' hj) hq).mono
    have ht : 2^(C*j)+1 ≤ 2^(C*j+1) := by
      rw [pow_succ]
      have : 0 < 2^(C*j) := by positivity
      omega
    refine (Nat.mul_le_mul_right _ ht).trans ?_
    rw [← pow_add]
    exact exp_le (height_next hc n d)

/-- The premise concerns a nonzero row, even before evaluating the linear form. -/
theorem signed_floor (s : Segment e N) (hj : 2*(t+1)+1 ≤ N)
    (hu : small u (2^t)) (hne : u ≠ 0) :
    e N ≤ (value (e 0) (e 1) u).natAbs := by
  let j := 2*(t+1)
  have hp : 0 < u.1.natAbs+u.2.natAbs := by
    by_contra! hf
    exact hne (Prod.ext (show u.1 = 0 by omega) (show u.2 = 0 by omega))
  have hb : u.2.natAbs * e j < e 0 :=
    (Nat.mul_lt_mul_of_pos_right (hu.2.trans_lt (exp_lt (Nat.lt_succ_self t)))
      (s.pos j (by omega))).trans_le (decay s (i:=0) (by omega) (by omega))
  have hs := separate s (Nat.zero_le j) hj hp hb
  have ht := s.mono (show 1 ≤ j+1 by omega) hj
  have ht' : e 1 < e 0 := s.desc 0 (by omega)
  have he : e N ≤ e (j+1) := s.mono hj le_rfl
  have hl := Nat.le_mul_of_pos_left (e 1) hp
  rw [add_mul] at hl
  have hv := Nat.mul_le_mul_left u.1.natAbs ht'.le
  have hh (c : ℤ) (z : ℕ) : c*z = (↑(c.natAbs*z:ℕ):ℤ) ∨
      c*z = -(↑(c.natAbs*z:ℕ):ℤ) := by
    have hd : (c*(z:ℤ)).natAbs = c.natAbs*z := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
    omega
  rw [show 0+1=1 by rfl] at hs
  unfold Apart at hs
  let w := value (e 0) (e 1) u
  have hw : ((w.natAbs:ℤ) = w ∨ (w.natAbs:ℤ) = -w) := by omega
  generalize h : (value (e 0) (e 1) u).natAbs = m
  have hm : ((m:ℤ) = w ∨ (m:ℤ) = -w) := h ▸ hw
  clear h hw
  unfold w value at hm
  rcases hh u.1 (e 0) with h|h <;> rcases hh u.2 (e 1) with h'|h' <;>
    rw [h,h'] at hm <;> omega

theorem floor_pair (s : Window.Bounded C e N) (hc : 0 < C)
    (hr : EnoughRoom C n d N) (hf : Formula.Legal e n d f)
    (hg : Formula.Legal e n d g) :
    (f.row e ≠ 0 → e N ≤ f.run e) ∧
    (f.row e ≠ g.row e → e N ≤ ((f.run e:ℤ) - (g.run e:ℤ)).natAbs) := by
  have hb := height_pos hc n d
  unfold EnoughRoom at hr
  have hi : 2*(height C n d+1)+1 ≤ N := by omega
  have hn : n ≤ N := by have := height_lower hc n d; omega
  have hu := hf.bound hc s hi
  have hv := hg.bound hc s hi
  constructor
  · intro h
    simpa only [hf.value s.toSegment hn,Int.natAbs_natCast] using signed_floor s.toSegment hi hu h
  · intro h
    have hh := hu.submul hv (le_refl 1)
    rw [show 1+1 = 2 by rfl,← pow_succ'] at hh
    have hz : submul (f.row e) (g.row e) 1 ≠ 0 := by
      simpa only [show submul (f.row e) (g.row e) 1 = f.row e - g.row e by
        ext <;> simp [submul],sub_ne_zero] using h
    simpa only [value_submul,hf.value s.toSegment hn,hg.value s.toSegment hn,
      Nat.cast_one,one_mul] using signed_floor s.toSegment (by omega) hh hz

open Real

variable {p : ℝ}

/-- The integer prefix condition follows from the logarithmic hypothesis. -/
theorem log_bound (s : Segment e N)
    (hl : ∀ j ≤ N, Real.logb 2 ((e 0:ℝ)/e j) ≤ p*j) :
    Window.Bounded ⌈p⌉₊ e N := by
  refine ⟨s, fun i hi => ?_⟩
  have hp : (0:ℝ) < e i := by exact_mod_cast s.pos i hi
  have h₀ : (0:ℝ) < e 0 := by exact_mod_cast s.pos 0 (by omega)
  have hz : Real.logb 2 ((e 0:ℝ)/e i) ≤ ↑(⌈p⌉₊*i : ℕ) :=
    (hl i hi).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  rw [logb_le_iff_le_rpow (by norm_num) (by positivity), rpow_natCast,div_le_iff₀ hp] at hz
  exact_mod_cast hz

theorem reserve_scale (hp : 1 ≤ p) (hn : 2 ≤ n)
    (hr : (n:ℝ)*(100*p)^(d+3) ≤ N) :
    EnoughRoom ⌈p⌉₊ n d N := by
  have hc : (⌈p⌉₊:ℝ) ≤ 2*p := by linarith [Nat.ceil_lt_add_one (show 0 ≤ p by linarith)]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (8:ℝ)*⌈p⌉₊ ≤ 100*p := by linarith
  have h₂ : (20:ℝ)*(n + (⌈p⌉₊:ℝ)*n + 1) ≤ n*(100*p)^3 := by
    have h₃ := pow_le_pow_right₀ (show (1:ℝ) ≤ 100*p by linarith) (show 2 ≤ 3 by decide)
    apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by positivity))
    have hd := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ n by positivity)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity)
      (show (0:ℝ) ≤ p^2-p by nlinarith)]
  have := mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₁ d) (by positivity) (by positivity)
  rw [mul_assoc (↑n:ℝ),← pow_add,add_comm 3 d,mul_assoc (20:ℝ)] at this
  unfold EnoughRoom height
  exact_mod_cast this.trans hr

theorem reserve (s : Segment e N) (hp : 1 ≤ p) (hn : 2 ≤ n)
    (hl : ∀ j ≤ N, Real.logb 2 ((e 0:ℝ)/e j) ≤ p*j)
    (hr : (n:ℝ)*(100*p)^(d+3) ≤ N)
    (hf : Formula.Legal e n d f) (hg : Formula.Legal e n d g) :
    (f.row e ≠ 0 → e N ≤ f.run e) ∧
    (f.row e ≠ g.row e → e N ≤ ((f.run e:ℤ) - (g.run e:ℤ)).natAbs) :=
  floor_pair (log_bound s hl) (Nat.ceil_pos.mpr (by linarith)) (reserve_scale hp hn hr) hf hg

end ShortGCD.Acceleration.Formal
