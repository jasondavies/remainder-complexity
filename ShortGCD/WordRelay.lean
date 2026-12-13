module

public import ShortGCD.WordSeed
public import ShortGCD.WordWindow

@[expose] public section

/-! # Turning an old unit into the next independent register

The reader starts with a shifted remainder of x by Z = B^128 w.
A further shift of each digit keeps both divisions stable. The
individual samples are obtained by remainder alone. Subtracting a
known multiple of w then leaves the desired remainder at the new
main center.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses.Reader

open Finset Item Clock

variable {x w H t Z δ : ℝ} {B q : ℕ}

def bar (Z x : ℝ) := window (x/Z)*Z

def net (B : ℕ) (Z x w H : ℝ) := (part B (x/Z) 128:ℝ)*w-H

def beam (B c : ℕ) (H : ℝ) := (1024*(B:ℝ)+128*c)*H

theorem place_bar {S : Finset ℝ} (hx : 0 < x) (hz : 0 < Z)
    (h : Z ∈ S) (h' : ∀ c : ℕ, c ≤ 1 → x+c/2*Z ∈ S) :
    Calc S 1 (bar Z x) := by
  obtain ⟨c,q,hc,he⟩ := choose_shift (x/Z)
  have hi := inner (by positivity : 0 ≤ x/Z)
  refine (Calc.get (h' c hc)).rem (.get h) q ?_ ?_ ?_
  · have hh := congrArg (fun u : ℝ => u*Z) he
    simp only [add_mul,div_mul_cancel₀ _ hz.ne'] at hh
    unfold bar
    linarith
  · exact mul_nonneg (by linarith) hz.le
  · exact mul_lt_of_lt_one_left hz (by linarith)

theorem relay (hx : 0 < x) (hw : 0 < w) (hz : Z = (B:ℝ)^128*w)
    (hb : 2 ≤ B) (he : 2 ∣ B) (hh : 0 < H) (hs : 64*H ≤ Z)
    (hi : Irrational (x/w)) :
    ∃ y : ℝ, 0 < y ∧ y < w ∧ Irrational (y/w) ∧
      y = x-⌊x/w⌋*w ∧ H+y = bar Z x-net B Z x w H ∧ H+y < net B Z x w H := by
  have hB : (2:ℝ) ≤ B := by exact_mod_cast hb
  have hw' : 64*w ≤ Z := by
    have hh : (64:ℝ) ≤ (B:ℝ)^128 := by
      calc
        _ ≤ (B:ℝ)^6 := by exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hB _)
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    rw [hz]
    exact mul_le_mul_of_nonneg_right hh hw.le
  have hz' : 0 < Z := by linarith
  let u := x/Z
  have hu : 0 < u := by unfold u; positivity
  let y := bar Z x - part B u 128*w
  have hy : y/w = (B:ℝ)^128*window u-part B u 128 := by
    have heq : Z/w = (B:ℝ)^128 := (div_eq_iff hw.ne').mpr hz
    unfold y bar
    rw [sub_div,mul_div_cancel_right₀ _ hw.ne',mul_div_assoc,heq,mul_comm]
  have hpart := frac_bounds (place_nonneg B (window_pos hu.le).le 128)
  change 0 ≤ (B:ℝ)^128*window u-part B u 128 ∧
    (B:ℝ)^128*window u-part B u 128 < 1 at hpart
  rw [← hy] at hpart
  have hfrac : ∃ m : ℤ, y/w = x/w-m := by
    obtain ⟨c,q,_,heq⟩ := choose_shift u
    have hd : 2 ∣ B^128 := he.trans (dvd_pow_self _ (by decide))
    have hm : (2:ℝ)*↑(B^128/2:ℕ) = (B:ℝ)^128 := by exact_mod_cast Nat.mul_div_cancel' hd
    have hu' : (B:ℝ)^128*u = x/w := by
      have : (0:ℝ) < B := by linarith
      unfold u
      rw [hz]
      field_simp
    rw [hy,show (B:ℝ)^128*window u = x/w+↑(B^128/2*c:ℕ) - ↑(B^128*q) by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
      linear_combination -(B:ℝ)^128*heq - (c:ℝ)/2*hm + hu']
    refine ⟨(↑(B^128*q) : ℤ) + ↑(part B u 128) - ↑(B^128/2*c:ℕ),?_⟩
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  obtain ⟨m,hm⟩ := hfrac
  have hm' : ⌊x/w⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hir : Irrational (y/w) := hm.symm ▸ hi.sub_intCast m
  have hmod : y = x-⌊x/w⌋*w := by
    rw [hm']
    calc
      y = (x/w-m)*w := (div_eq_iff hw.ne').mp hm
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hw.ne']
  have hy₁ : 0 < y := by
    simpa using (lt_div_iff₀ hw).mp (lt_of_le_of_ne hpart.1 hir.ne_zero.symm)
  have hy₂ : y < w := (div_lt_one hw).mp hpart.2
  have hbar : Z/4 ≤ bar Z x := by
    unfold bar
    linarith [mul_le_mul_of_nonneg_right (inner hu.le).1 hz'.le]
  have hnet : H+y = bar Z x-net B Z x w H := by
    unfold y net u
    ring
  exact ⟨y,hy₁,hy₂,hir,hmod,hnet,by linarith⟩


/-- A shift by one eighth of the dividend unit suffices when the first
remainder is near zero. The quotient stays exactly the same. -/
theorem choose_beam (B : ℕ) (ht : 0 ≤ t) (hh : 0 < H) :
    let q := ⌊(B:ℝ)/window t⌋₊
    let D := window t*(1024*H)
    ∃ c : ℕ, c ≤ 1 ∧ 64*H ≤ beam B c H - q*D ∧ beam B c H - q*D < D := by
  have hp := window_pos ht
  have hl := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ (B:ℝ)/window t))
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((B:ℝ)/window t))
  have h₁ := mul_le_mul_of_nonneg_right hl hh.le
  have h₂ := mul_lt_mul_of_pos_right hu hh
  have h₃ := mul_le_mul_of_nonneg_right (inner ht).1 hh.le
  dsimp only
  unfold beam
  by_cases h : 64*H ≤ 1024*(B:ℝ)*H-⌊(B:ℝ)/window t⌋₊*(window t*(1024*H))
  · exact ⟨0,by decide,by push_cast; constructor <;> linarith⟩
  · exact ⟨1,by decide,by push_cast; constructor <;> linarith⟩

variable {S : Finset ℝ} {D : ℝ}

theorem sample_probe (hh : 0 < H) (hs : 0 ≤ δ) (ht : (q:ℝ)*δ ≤ H)
    (ha : ∀ c : ℕ, c ≤ 1 → beam B c H ∈ S ∧ beam B c H-H ∈ S)
    (hd : Calc S 1 D) (hd' : Calc S 1 (D+δ))
    (hc : ∃ c : ℕ, c ≤ 1 ∧ 64*H ≤ beam B c H - q*D ∧ beam B c H - q*D < D) :
    Calc S 5 (H+q*δ) := by
  obtain ⟨c,hc,hl,hu⟩ := hc
  obtain ⟨h₁,h₂⟩ := ha c hc
  have hq : 0 ≤ (q:ℝ)*δ := by positivity
  have h₃ := (Calc.get h₁).rem hd q (z:=beam B c H - q*D) rfl (by linarith) hu
  have h₄ := (Calc.get h₂).rem hd' q (z:=beam B c H-H-q*(D+δ)) rfl
    (by linarith) (by linarith)
  exact h₃.diff h₄ (by ring) (by linarith) (by linarith)

/-- The full and displaced moduli differ by a unit of the new scale. -/
theorem window_modulus (hh : 0 < H) (ht : 0 ≤ t) (hd : 0 ≤ δ) (hs : δ ≤ H)
    (h : 1024*H ∈ S)
    (h' : ∀ c : ℕ, c ≤ 1 → t*(1024*H)+(512*(c:ℝ)*H+δ) ∈ S) :
    Calc S 1 (window t*(1024*H)+δ) := by
  obtain ⟨c,q,hc,he⟩ := choose_shift t
  have hl := mul_le_mul_of_nonneg_right (inner ht).1 hh.le
  have hu := mul_le_mul_of_nonneg_right (inner ht).2 hh.le
  refine (Calc.get (h' c hc)).rem (.get h) q ?_ (by linarith) (by linarith)
  linear_combination -1024*H*he



variable {R : Device} {A : Archive} {i : ℕ}

abbrev high (R : Device) (i : ℕ) := base (level R.Z (i+1))

/-- All the extra inputs for the reader are fixed nonnegative forms in
the two units x and w. The ordinary reader shelf is separate. -/
structure Supply (R : Device) (A : Archive) (i : ℕ) (x w H : ℝ) (S : Finset ℝ) : Prop where
  kept : shelf R A i ⊆ S
  raw₁ : high R i+w ∈ S
  raw₂ : high R i+H ∈ S
  main : R.Z ∈ S
  shifted : ∀ c : ℕ, c ≤ 1 → x+(c:ℝ)/2*R.Z ∈ S
  scale : 1024*high R i ∈ S
  beams : ∀ c : ℕ, c ≤ 1 → beam R.B c (high R i) ∈ S ∧ beam R.B c (high R i)-high R i ∈ S
  phases : ∀ j < 128, ∀ c : ℕ, c ≤ 1 →
    ∀ δ : ℝ, δ = 0 ∨ δ = unit R.B (level R.Z i) ∨ δ = unit R.B (level R.Z (i+1)) →
    place R.B (x/R.Z) j*(1024*high R i)+(512*(c:ℝ)*high R i+δ) ∈ S


namespace Supply

variable (P : Supply R A i x w H S) (G : Config R A)
include P G

omit P in
theorem high_pos : 0 < high R i := by
  have hp := level_pos G.pos (i+1)
  unfold high base mark
  positivity

theorem get_sample (hx : 0 < x) {j : ℕ} (hj : j < 128)
    {v : ℝ} (hv : v ∈ wire R i (word (sample R.B (x/R.Z) j))) :
    Calc S 5 v := by
  have hp := G.pos
  have h := G.equipped (U:=∅) (i:=i)
  have hh := high_pos (i:=i) G
  have ht : 0 ≤ x/R.Z := by positivity
  have hs := place_nonneg R.B ht j
  have hb : (5:ℕ) ≤ R.B := le_trans (by decide) G.large
  let q := sample R.B (x/R.Z) j
  have hq : |(q:ℝ)| ≤ (R.B:ℝ)^2 := by
    rw [Nat.abs_cast]
    exact_mod_cast (sample_bounds R.B ht j).2.trans
      ((Nat.mul_le_mul_right R.B hb).trans (sq _).symm.le)
  have hmod : Calc S 1 (window (place R.B (x/R.Z) j)*(1024*high R i)) := by
    simpa only [add_zero] using (window_modulus hh hs (δ:=0) le_rfl hh.le P.scale
      (fun c hc => P.phases j hj c hc 0 (.inl rfl)))
  obtain ⟨K,hK,rfl⟩ : ∃ K, (K = level R.Z (i+1) ∨ K = level R.Z i) ∧
      v = high R i+(q:ℝ)*unit R.B K := by
    simp only [wire,code,mem_insert,mem_singleton] at hv
    exact hv.elim (fun hv => ⟨_,.inl rfl,hv⟩) (fun hv => ⟨_,.inr rfl,hv⟩)
  have hd := unit_pos G.sized.pos (h.lane hK).1
  have hl : level R.Z (i+1) ≤ high R i := by
    have := h.clean.pos
    norm_num [high,base,mark]
    linarith
  have hδ := ((le_abs_self _).trans (h.unit_size hK).1).trans hl
  have hδ' := ((le_abs_self _).trans (h.word_size hK hq)).trans hl
  have hmod' := window_modulus hh hs hd.le hδ P.scale
    (fun c hc => P.phases j hj c hc _ (Or.inr (hK.symm.imp (congrArg _) (congrArg _))))
  exact sample_probe hh hd.le hδ' P.beams hmod hmod' (choose_beam R.B hs hh)

theorem start (hx : 0 < x) :
    ∀ v ∈ insert (bar R.Z x) (memory R A i (input R.B (x/R.Z) w H)), Calc S 5 v := by
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact (place_bar hx G.pos P.main P.shifted).cost (by decide)
  simp only [memory,mem_union,mem_biUnion,input,samples,mem_image,mem_range] at hv
  rcases hv with hv|⟨u,hu|hu,hv⟩
  · exact (Calc.get (P.kept hv)).cost (by decide)
  · obtain ⟨j,hj,rfl⟩ := hu
    exact P.get_sample G hx hj hv
  · simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> rw [wire,code,mem_singleton] at hv <;> subst v
    · exact (Calc.get P.raw₁).cost (by decide)
    · exact (Calc.get P.raw₂).cost (by decide)

end Supply

end ShortGCD.FixedRegister.Pulses.Reader
