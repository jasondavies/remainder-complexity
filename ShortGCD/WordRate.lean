module

public import ShortGCD.WordPlan

@[expose] public section

/-! # Choosing the parameters for any target rate

First choose the digit radix D with sufficiently many bits per layer.
Only then choose the number of digits. It can be as large as necessary
to accommodate the CRT table. None of the register bounds depends on
either choice.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Seed

/-- Uniform bound for remainder calls per digit count n. -/
def rateCost := 2*(21180*work+2^90+1)

theorem cost_bound {n : ℕ} (hn : 0 < n) : expense n ≤ rateCost*n := by
  have h : layers n ≤ 21180*n := by unfold layers; omega
  have h₁ := Nat.mul_le_mul_right work h
  have h₂ := Nat.mul_le_mul_left (2^90+1) hn
  unfold expense rateCost
  nlinarith

theorem length_bound {n : ℕ} (hn : 0 < n) : opening n+1+512 ≤ 2000000*n := by
  unfold opening layers
  omega

variable {B k i j n a d p l D : ℕ} {A : Archive}

theorem enough_bits (hn : 0 < n) (hd : p*rateCost+1 ≤ d)
    (hb : B = (2^d)^(8*n)) : 2^(p*expense n+1) ≤ B^64 := by
  have h := Nat.mul_le_mul_left p (cost_bound hn)
  have h' := Nat.mul_le_mul_right n hd
  rw [hb,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem fit_clock (hn : 0 < n) (hd : 2000000 ≤ d) (ha : a = (2^d)^n) :
    Forms.freq (opening n) ≤ a := by
  rw [ha,← pow_mul]
  exact (fib_bound _).trans (Nat.pow_le_pow_right (by decide)
    ((length_bound hn).trans (Nat.mul_le_mul_right n hd)))

theorem well (h₂ : 2^128 ∣ B) (hd : A.den ∣ B)
    (hf : Forms.freq i ≤ B) (hk : B^127 ∣ k) (hk' : 0 < k)
    (hu : k ≤ B^128) : Well A B k i := by
  have h₁ : 256 ∣ B := dvd_trans (by decide : 256 ∣ 2^128) h₂
  have h₃ : 16777216 ∣ B := dvd_trans (by decide : 16777216 ∣ 2^128) h₂
  refine ⟨hk',hu,?_,?_,hf⟩
  · apply dvd_trans (Nat.mul_dvd_mul h₁ (dvd_refl (B^24)))
    apply dvd_trans _ hk
    rw [← pow_succ']
    exact pow_dvd_pow _ (by decide)
  · apply dvd_trans (Nat.mul_dvd_mul h₃ hd)
    apply dvd_trans _ hk
    rw [← sq]
    exact pow_dvd_pow _ (by decide)



/-- There is a large separation between the main and reading centers,
but still enough room to form the reader's largest dividend. -/
theorem separate (ha : 2048 ≤ a) (hb : B = a^8) (hk : k = a^4*B^127)
    (hf : Forms.freq i ≤ a) :
    64*center k i ≤ B^128 ∧ 2*Forms.limit B i ≤ k ∧
    B^127 ≤ k ∧ k ≤ B^128 ∧ B^127 ∣ k := by
  have hp : 0 < a := by omega
  have h₁ : 64*Forms.freq i*a^4 ≤ B := calc
    _ ≤ a*a*a^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hf)
    _ = a^6 := by ring
    _ ≤ a^8 := Nat.pow_le_pow_right hp (by decide)
    _ = _ := hb.symm
  have h₂ : 2*(1024*Forms.freq i) ≤ a^4 := calc
    _ = 2048*Forms.freq i := by ring
    _ ≤ a*a := Nat.mul_le_mul ha hf
    _ ≤ a^4 := by rw [← sq]; exact Nat.pow_le_pow_right hp (by decide)
  rw [hk]
  refine ⟨?_,?_,?_,?_,dvd_mul_left ..⟩
  · change 64*(Forms.freq i*(a^4*B^127)) ≤ _
    calc
      _ = 64*Forms.freq i*a^4*B^127 := by ring
      _ ≤ B*B^127 := Nat.mul_le_mul_right _ h₁
      _ = _ := by ring
  · unfold Forms.limit
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h₂
  · exact Nat.le_mul_of_pos_left _ (by positivity)
  · rw [pow_succ' B 127]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hp (by decide : 4 ≤ 8)).trans hb.ge)

theorem choose_length {f : ℕ → ℕ} (hstore : A.Stores (Grid.size D) f) (hd : 2000000 ≤ d) (hD : D = 2^d) :
    ∃ n : ℕ, 8 ≤ n ∧ A.Sized (D^(8*n)) ∧ 2^128 ∣ D^(8*n) := by
  obtain ⟨l,hl⟩ := hstore.dyadic
  let n := 8+l+A.T
  have h₁ : 8 ≤ n := by unfold n; omega
  have h₂ : l ≤ n := by unfold n; omega
  have h₃ : A.T ≤ n := by unfold n; omega
  have h₄ : 8*n ≤ d*(8*n) := Nat.le_mul_of_pos_left _ (by omega)
  have h₅ : 128 ≤ d*(8*n) := by nlinarith
  rw [hD]
  refine ⟨n,h₁,?_⟩
  rw [← pow_mul]
  refine ⟨⟨by positivity,?_,?_⟩,pow_dvd_pow _ h₅⟩
  · rw [hl]
    exact pow_dvd_pow _ (by omega)
  · exact h₃.trans ((Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide)
      (by omega)))



theorem package {f : ℕ → ℕ} (hf : Grid.Table D f)
    (hA : A.Stores (Grid.size D) f) (hs : A.Sized B)
    (hb : 2^128 ≤ B) (hr : D^32 ≤ B) (hl : 16 ≤ D)
    (hu : Well A B k i) (hv : Well A B k j) (hw : Well A B (B^128) i) :
    ∃ M : Device, M.B = B ∧ Fast M D ∧ Kit M A k i j := by
  let L := library A B k i j
  let M : Device := ⟨B,1,alphabet D B L,Grid.size D,f⟩
  have H : Fast M D := ⟨hl,hr,subset_union_left,le_rfl,hf⟩
  have G : Config M A := by
    refine ⟨hA,hs,hb,zero_lt_one,?_,?_⟩
    · intro u hm
      have hu' := alphabet_le H (L:=L) rfl hm
      simp only [Device.Fits,Nat.abs_cast]
      exact_mod_cast hu'.trans H.room_sq
    · exact H.consts (by simp [constants])
  refine ⟨M,rfl,H,G,alphabet_card library_card,hu,hv,hw,?_⟩
  exact fun _ hm hm' => alphabet_load (D:=D) (L:=L) G.large rfl hm hm'

theorem plan_of_radix (hd : 2000000 ≤ d) (hp : p*rateCost+1 ≤ d) (hD : D = 2^d) :
    ∃ (M : Device) (A : Archive) (k n : ℕ), Plan M A D k n p := by
  have hlarge : 2^128 ≤ D := hD ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hl : 16 ≤ D := le_trans (by decide) hlarge
  have hpos : 0 < D := by omega
  obtain ⟨f,hf⟩ := Grid.exists_table hl
  obtain ⟨A,hA⟩ := Archive.exists_stores (Grid.size D) (by unfold Grid.size; positivity) f
  obtain ⟨n,hn,hs,h₂⟩ := choose_length hA hd hD
  let a := D^n
  let B := D^(8*n)
  let k := a^4*B^127
  have hn' : 0 < n := by omega
  have ha : D ≤ a := by simpa using Nat.pow_le_pow_right hpos (show 1 ≤ n by omega)
  have hb : B = a^8 := by unfold B a; rw [← pow_mul,Nat.mul_comm]
  have ha' : 0 < a := by positivity
  have hu : a ≤ B := by rw [hb]; simpa using Nat.pow_le_pow_right ha' (show 1 ≤ 8 by decide)
  have hc : Forms.freq (opening n) ≤ a := fit_clock hn' hd (by rw [← hD])
  obtain ⟨hhead,hspare,hspace,hk,hdvd⟩ := separate
    (le_trans (by decide) (hlarge.trans ha)) hb (k:=k) rfl hc
  have hbig : 2^128 ≤ B := hlarge.trans (ha.trans hu)
  have hbp : 0 < B := hs.pos
  have hkp : 0 < k := by unfold k; positivity
  have hh := well h₂ hs.dvd (hc.trans hu) hdvd hkp hk
  have hh' := hh.short (show middle n ≤ opening n by rw [opening_eq]; omega)
  have hh'' := well h₂ hs.dvd (hc.trans hu)
    (pow_dvd_pow B (by decide : 127 ≤ 128)) (by positivity) le_rfl
  obtain ⟨M,hM,F,G⟩ := package hf hA hs hbig
    (Nat.pow_le_pow_right hpos (by omega)) hl hh hh' hh''
  refine ⟨M,A,k,n,G,F,hM.symm,hn',?_,?_,?_,?_,?_⟩
  · rw [hM]
    exact dvd_trans (dvd_pow_self 2 (by decide : (128:ℕ) ≠ 0)) h₂
  · rw [hM]; exact hhead
  · rw [hM]; exact hspace
  · rw [hM]; exact hspare
  · rw [hM]
    exact enough_bits hn' hp (by rw [← hD])

/-- One width supports every target rate. -/
theorem blocks (p : ℕ) : Block fullWidth p := by
  let d := 2000000+p*rateCost+1
  obtain ⟨_,_,_,_,P⟩ := plan_of_radix (p:=p) (d:=d) (D:=2^d)
    (by unfold d; omega) (by unfold d; omega) rfl
  exact P.block

/-- The new second coordinate is exactly the positive real remainder of the old
first coordinate by the new one. All three parameters are fixed before the inputs. -/
theorem exact_blocks (p : ℕ) :
    ∃ (L c : ℕ) (S : ℝ → ℝ → Finset ℝ),
    ∀ x y : ℝ, 0 < y → y < x → Irrational (y/x) →
      x ∈ S x y ∧ #(S x y) ≤ fullWidth ∧
      (∀ z ∈ S x y, ∃ a b : ℕ, a ≤ L ∧ b ≤ L ∧ 0 < a+b ∧ z = a*x+b*y) ∧
      ∃ w : ℝ, 0 < w ∧ w * 2^(p*c+1) ≤ x ∧ Irrational (w/x) ∧
        let z := x-⌊x/w⌋*w
        0 < z ∧ z < w ∧ Irrational (z/w) ∧ Path fullWidth (S x y) c (S w z) := by
  let d := 2000000+p*rateCost+1
  obtain ⟨M,A,k,n,P⟩ := plan_of_radix (p:=p) (d:=d) (D:=2^d)
    (by unfold d; omega) (by unfold d; omega) rfl
  refine ⟨magnitude M.B,expense n,live M A k n,?_⟩
  intro x y hy hlt hir
  have hx := hy.trans hlt
  refine ⟨by simp [live,state,pending], P.initial_size, fun _ h => P.initial_forms hx h, ?_⟩
  have hk := P.kit.main.pos
  have ha : Active (M.atScale (k*x)) A k (opening n) (middle n) x y :=
    ⟨P.kit.atScale (by positivity),rfl,hx,hy,hlt,hir,P.space,P.spare⟩
  obtain ⟨w,z,hw,hz,hl,hi,rfl,hwi,hs,hp⟩ :=
    ha.transition (P.fast.atScale _) P.pow P.pos P.even P.head
  refine ⟨w,hw,?_,hwi,hz,hl,hi,hp⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast P.gain : (2:ℝ)^(p*expense n+1) ≤
    (M.B:ℝ)^64) hw.le).trans hs.le

end ShortGCD.FixedRegister.Pulses
