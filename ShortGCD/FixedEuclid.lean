module

public import ShortGCD.FixedAverages

@[expose] public section

/-! # The ordinary Euclidean path

Failure to obtain high efficiency on this path gives a linear prefix
bound on the total bit length of the quotients. Scaled terms and their
fractional parts are available at constant width by replaying the path.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset Filter
open scoped Topology

variable {s t : ℝ} {V : ℕ → ℝ} {p i j : ℕ}

namespace Descent

variable (D : Descent V)
include D

theorem ratio (i : ℕ) : Irrational (V i / V (i+1)) := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have h := (div_eq_div_iff (D.pos _).ne' (by exact_mod_cast hb)).mp he
  have h' := congrArg abs h
  rw [abs_mul,abs_of_pos (D.pos i),abs_mul,abs_of_pos (D.pos _),
    ← Int.cast_abs,← Int.cast_abs,← Nat.cast_natAbs,← Nat.cast_natAbs] at h'
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (a.natAbs:ℝ) (by norm_num : (1:ℝ)<2)
  have he' := D.consecutive (i:=i) (k:=i+2*n) (a:=b.natAbs) (b:=a.natAbs)
    (by omega) (by omega)
    ((mul_lt_mul_of_pos_right hn (D.pos _)).trans_le (D.geometric i n))
  rw [mul_comm _ (V i),h',sub_self,abs_zero] at he'
  exact (D.pos _).not_ge he'

end Descent

/-- The Euclidean sequence on an irrational ratio. -/
def euclid (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | i+2 => euclid t i - ⌊euclid t i / euclid t (i+1)⌋₊ * euclid t (i+1)

def digit (t : ℝ) (i : ℕ) : ℕ := ⌊euclid t i / euclid t (i+1)⌋₊

def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

lemma pow_bits (n : ℕ) : n < 2^(bits n) := Nat.lt_pow_succ_log_self (by decide) n

lemma bits_bound {n : ℕ} (hn : 0 < n) : 2^(bits n) ≤ 2*n := by
  rw [bits,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')

namespace euclid

private lemma step (hx : 0 < s) (hl : s < t) (hir : Irrational (t/s)) :
    0 < t-⌊t/s⌋₊*s ∧ t-⌊t/s⌋₊*s < s ∧ Irrational (s/(t-⌊t/s⌋₊*s)) := by
  have he : t/s - ⌊t/s⌋₊ = (t-⌊t/s⌋₊*s)/s := by rw [sub_div,mul_div_cancel_right₀ _ hx.ne']
  have hi := hir.sub_natCast ⌊t/s⌋₊
  rw [he] at hi
  have ht := hx.trans hl
  have h₁ := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity : 0 ≤ t/s))
  have h₂ := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (t/s))
  refine ⟨lt_of_le_of_ne (sub_nonneg.mpr h₁) ?_,by linarith,?_⟩
  · intro e
    apply hi.ne_zero
    rw [← e,zero_div]
  · simpa using hi.inv


variable (ht : t ∈ Set.Ioo (0:ℝ) 1) (hir : Irrational t)

include ht hir

theorem invariant (i : ℕ) : 0 < euclid t (i+1) ∧ euclid t (i+1) < euclid t i ∧
    Irrational (euclid t i / euclid t (i+1)) := by
  induction i with
  | zero => simpa [euclid] using And.intro ht.1 (And.intro ht.2 hir.inv)
  | succ i ih =>
    rw [euclid.eq_3 t i]
    exact step ih.1 ih.2.1 ih.2.2

theorem pos (i : ℕ) : 0 < euclid t i :=
  (invariant ht hir i).1.trans (invariant ht hir i).2.1

theorem digit_pos (i : ℕ) : 0 < digit t i := by
  obtain ⟨hp,hl,_⟩ := invariant ht hir i
  exact Nat.floor_pos.mpr ((one_le_div hp).mpr hl.le)

omit ht hir in
theorem equation (t : ℝ) (i : ℕ) :
    euclid t i = digit t i * euclid t (i+1) + euclid t (i+2) := by
  rw [euclid.eq_3 t i,digit]
  ring

theorem descent : Descent (euclid t) :=
  ⟨pos ht hir,fun i => (invariant ht hir i).2.1,
    fun i => ⟨digit t i,digit_pos ht hir i,equation t i⟩⟩

theorem segment (i n : ℕ) : Path 3 {euclid t i,euclid t (i+1)} n
    {euclid t (i+n),euclid t (i+n+1)} := by
  induction n with
  | zero => exact .drop (by simp)
  | succ n ih =>
    rw [Nat.add_succ]
    refine ih.trans (.one (a:=euclid t (i+n)) (b:=euclid t (i+n+1)) (z:=euclid t (i+n+2)) ?_
      (by simp) (by simp) (digit t (i+n)) ?_ (pos ht hir _).le
      ((descent ht hir).lt (i+n+1)) ?_)
    · have h := card_insert_le (euclid t (i+n)) ({euclid t (i+n+1)} : Finset ℝ)
      rw [card_singleton] at h
      omega
    · linarith only [equation t (i+n)]
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu ⊢
      tauto


theorem path (n : ℕ) : Path 3 {1,t} n {euclid t n,euclid t (n+1)} := by
  have h := segment ht hir 0 n
  simpa [euclid] using h

theorem supply (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Supply (source t r) (r*euclid t n) := by
  have h := (path ht hir n).scale hr
  simp only [image_insert,image_singleton,mul_one] at h
  exact ⟨n,(h.width (by decide)).finish (by simp)⟩

/-- Reach any earlier value and retain it while continuing the descent
down to the normalizing divisor. -/
theorem supply_fract (i j : ℕ) (hij : i ≤ j) :
    Supply (source t (euclid t j)⁻¹) (Int.fract ((euclid t j)⁻¹*euclid t i)) := by
  have h := (segment ht hir i (j-i)).retain {euclid t i}
  rw [Nat.add_sub_of_le hij,card_singleton] at h
  have hp : Path 4 {1,t} (i+(j-i)) {euclid t i,euclid t j} := by
    refine ((path ht hir i).width (by decide)).trans ((h.start ?_).finish ?_)
    · intro x hx
      simp at hx ⊢
      tauto
    · intro x hx
      simp only [mem_insert,mem_singleton,mem_union] at hx ⊢
      tauto
  have hs := hp.scale (inv_pos.mpr (pos ht hir j))
  simp only [image_insert,image_singleton,mul_one,inv_mul_cancel₀ (pos ht hir j).ne'] at hs
  let x := (euclid t j)⁻¹*euclid t i
  have hx : 0 ≤ x := mul_nonneg (inv_nonneg.mpr (pos ht hir j).le) (pos ht hir i).le
  refine ⟨_,hs.trans (.one (a:=x) (b:=1) (z:=Int.fract x) ?_ (by simp [x]) (by simp)
    ⌊x⌋₊ ?_ (Int.fract_nonneg x) (Int.fract_lt_one x) (by simp [x]))⟩
  · have h' := card_insert_le x ({1} : Finset ℝ)
    rw [card_singleton] at h'
    exact lt_of_le_of_lt h' (by decide)
  · rw [Int.fract,← Int.natCast_floor_eq_floor hx]
    simp


/-- One quotient costs no more than one extra bit over the logarithmic gain. -/
theorem product (n : ℕ) :
    2^(Averages.psum (fun i => bits (digit t i)) n)*euclid t n ≤ 2^n := by
  induction n with
  | zero => simp [euclid]
  | succ n ih =>
    have hq : (2:ℝ)^(bits (digit t n)) ≤ 2*digit t n := by
      exact_mod_cast bits_bound (digit_pos ht hir n)
    have hstep : (2:ℝ)^(bits (digit t n))*euclid t (n+1) ≤ 2*euclid t n := by
      linarith [mul_le_mul_of_nonneg_right hq (pos ht hir (n+1)).le,
        equation t n,pos ht hir (n+2)]
    rw [Averages.psum_succ,pow_add,mul_assoc,pow_succ]
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans
      (by linarith [mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 2)])

theorem prefix_bound (h : ¬UnboundedRate 22 t) :
    ∃ C, ∀ n : ℕ, Averages.psum (fun i => bits (digit t i)) n ≤ C*n := by
  unfold UnboundedRate at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  refine ⟨2*p+1,?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have he : 1 ≤ euclid t n * 2^(p*(n+1)) := by
    by_contra! h
    exact hp ⟨n,_,((path ht hir n).width (by decide)).finish (by simp),pos ht hir n,h⟩
  let I := Averages.psum (fun i => bits (digit t i)) n
  have hle : (2:ℝ)^I ≤ 2^(n+p*(n+1)) := by
    rw [pow_add]
    calc (2:ℝ)^I
      _ ≤ 2^I * (euclid t n * 2^(p*(n+1))) := le_mul_of_one_le_right (by positivity) he
      _ = 2^I * euclid t n * 2^(p*(n+1)) := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (product ht hir n) (by positivity)
  have hI := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hle
  apply hI.trans
  nlinarith [Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hn)]

end euclid

end ShortGCD.FixedRegister
