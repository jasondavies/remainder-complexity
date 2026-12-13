module

public import ShortGCD.Deterministic.Verify

@[expose] public section

/-! # Lifting real initializations to guarded finite computations

A fixed path valid at the limiting irrational input can be replayed
on nearby integer pairs. Each divisor stays above a fixed positive
fraction of the first input. The individual paths can therefore be
found by a search that excludes smaller positive divisors.
-/

noncomputable section

namespace ShortGCD.Deterministic

open FixedRegister Finset Filter
open scoped Topology
open TailProgram (inputs)

variable {t x y : ℝ} {a b z r : ℕ → ℕ}

structure Approach (t : ℝ) (a b z r : ℕ → ℕ) : Prop where
  irr : Irrational t
  pos : ∀ n, 0 < a n
  slope : Tendsto (fun n => (b n:ℝ)/a n) atTop (𝓝 t)
  small : Tendsto (fun n => (z n:ℝ)/a n) atTop (𝓝 0)
  high : Tendsto r atTop atTop

def liftVal (t : ℝ) (a b : ℕ) (x : ℝ) := (a:ℝ) * vary t x ((b:ℝ)/a)

namespace Approach

variable (A : Approach t a b z r)
include A

theorem cont (x : ℝ) :
    Tendsto (fun n => vary t x ((b n:ℝ)/a n)) atTop (𝓝 x) := by
  simpa [Function.comp_def] using ((continuous_vary t x).tendsto t).comp A.slope

theorem large (hx : 0 < x) :
    ∀ᶠ n in atTop, (z n:ℝ) < liftVal t (a n) (b n) x := by
  filter_upwards [A.small.eventually_lt (A.cont x) hx] with n hn
  have ha : (0:ℝ) < a n := by exact_mod_cast A.pos n
  rw [liftVal, mul_comm]
  exact (div_lt_iff₀ ha).mp hn

theorem guarded {S T : Finset ℝ} {k : ℕ} (h : Path 22 S k T)
    (hs : ∀ x ∈ S, Row t x) :
    ∀ᶠ n in atTop, ∀ (s : Store), Holds s (S.image (liftVal t (a n) (b n))) →
      ∃ w : Code, w.length ≤ k ∧ Guard (z n) s w ∧
        Holds (run s w) (T.image (liftVal t (a n) (b n))) := by
  classical
  induction h with
  | drop h =>
    exact .of_forall fun _ s hr => ⟨[],le_rfl,trivial,fun _ hx => hr _ (image_mono _ h hx)⟩
  | @rem S x y u hw hx hy q he hn hl =>
    have hu : ∀ᶠ n in atTop, 0 ≤ vary t u ((b n:ℝ)/a n) := by
      rcases hn.eq_or_lt with h0|hp
      · rw [← h0]
        exact .of_forall (fun n => (vary_zero t _ A.irr).ge)
      · exact ((A.cont u).eventually (lt_mem_nhds hp)).mono (fun _ h => h.le)
    filter_upwards [hu, (A.cont u).eventually_lt (A.cont y) hl,
      A.large (hn.trans_lt hl)] with n hu hlu hz
    let V := liftVal t (a n) (b n)
    intro s hr
    choose f hf using (show ∀ v : S, ∃ i, (s i:ℝ) = V v from
      fun v => hr _ (mem_image_of_mem _ v.property))
    have hc : #(univ.image f) < #(univ : Finset Slot) := by
      refine lt_of_le_of_lt card_image_le ?_
      simpa [Slot] using hw
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hc
    let i := f ⟨x,hx⟩
    let j := f ⟨y,hy⟩
    have hi : (s i : ℝ) = V x := hf _
    have hj : (s j : ℝ) = V y := hf _
    have ha : (0:ℝ) < a n := by exact_mod_cast A.pos n
    have hg : z n ≤ s j := by
      exact_mod_cast (show (z n : ℝ) ≤ s j by rw [hj]; exact hz.le)
    refine ⟨[(i,j,d)], le_rfl, ⟨.inr hg,trivial⟩, ?_⟩
    intro v hv
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp hw' with rfl | hm
    · refine ⟨d, ?_⟩
      change (Function.update s d (s i % s j) d : ℝ) = V w
      rw [Function.update_self]
      apply casts_rem (q:=q)
      · rw [hi,hj]
        unfold V liftVal
        rw [he,vary_sub_mul A.irr (hs _ hx) (hs _ hy)]
        ring
      · exact mul_nonneg ha.le hu
      · rw [hj]
        exact mul_lt_mul_of_pos_left hlu ha
    · have hne : f ⟨w,hm⟩ ≠ d := fun e => hd (mem_image.mpr ⟨⟨w,hm⟩,mem_univ _,e⟩)
      refine ⟨f ⟨w,hm⟩, ?_⟩
      change (Function.update s d (s i % s j) (f ⟨w,hm⟩) : ℝ) = V w
      rw [Function.update_of_ne hne]
      exact hf _
  | trans h _ ih ik =>
    filter_upwards [ih hs, ik (h.stable A.irr hs).1] with n hf hg
    intro s hr
    obtain ⟨w,hw,hg₁,hr₁⟩ := hf s hr
    obtain ⟨v,hv,hg₂,hr₂⟩ := hg _ hr₁
    exact ⟨w++v, by rw [List.length_append]; exact Nat.add_le_add hw hv,
      (guard_append ..).mpr ⟨hg₁,hg₂⟩,by rw [run_append]; exact hr₂⟩
  | cost _ h ih =>
    filter_upwards [ih hs] with n hn
    intro s hr
    obtain ⟨w,hw,hg,hr'⟩ := hn s hr
    exact ⟨w,hw.trans h,hg,hr'⟩


omit A in
private theorem rows (t : ℝ) : ∀ x ∈ ({1,t} : Finset ℝ), Row t x := by
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨1,0,by simp⟩
  · exact ⟨0,1,by simp⟩

theorem supply {k : ℕ} (h : Path 22 {1,t} k {x}) :
    Row t x ∧ ∀ᶠ n in atTop, ∃ u : ℕ, (u:ℝ) = liftVal t (a n) (b n) x ∧
      Available (a n) (b n) (z n) (r n) u := by
  refine ⟨(h.stable A.irr (rows t)).1 _ (mem_singleton_self _),?_⟩
  filter_upwards [A.guarded h (rows t), A.high.eventually (eventually_ge_atTop k)] with n hn hk
  have ha : (0:ℝ) < a n := by exact_mod_cast A.pos n
  have hs : Holds (inputs 22 (a n) (b n)) (({1,t} : Finset ℝ).image (liftVal t (a n) (b n))) := by
    rw [image_insert,image_singleton]
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨0,by simp [inputs,liftVal,vary_one _ _ A.irr]⟩
    · exact ⟨1,by simp [inputs,liftVal,vary_input _ _ A.irr]; field_simp⟩
  obtain ⟨w,hw,hg,hr⟩ := hn _ hs
  obtain ⟨i,hi⟩ := hr _ (mem_image_of_mem _ (mem_singleton_self _))
  exact ⟨_,hi,w,i,hw.trans hk,hg,rfl⟩

theorem mixed (hx : Row t x) (hy : Row t y) (n i j : ℕ) :
    let V := liftVal t (a n) (b n)
    V (i*x+j*y) = i * V x + j * V y := by
  obtain ⟨u,v,rfl⟩ := hx
  obtain ⟨w,d,rfl⟩ := hy
  have h : (i:ℝ)*(u+v*t)+j*(w+d*t) =
      ((i*u+j*w : ℤ) : ℝ) + ((i*v+j*d : ℤ):ℝ)*t := by push_cast; ring
  dsimp [liftVal]
  rw [h,vary_eq A.irr,vary_eq A.irr,vary_eq A.irr]
  push_cast
  ring

theorem linear (hx : Row t x) : ∃ H, ∀ n (u : ℕ),
    (u:ℝ) = liftVal t (a n) (b n) x → Linear (a n) (b n) H u := by
  obtain ⟨i,j,rfl⟩ := hx
  refine ⟨max i.natAbs j.natAbs,fun n u hu => ⟨i,j,le_max_left ..,le_max_right ..,?_⟩⟩
  have ha : (0:ℝ) < a n := by exact_mod_cast A.pos n
  rw [liftVal,vary_eq A.irr] at hu
  have he : (u:ℝ) = i*a n+j*b n := by rw [hu]; field_simp
  exact_mod_cast he


/-- At an irrational limiting ratio, the reduced denominator eventually
exceeds each fixed bound. We use the reciprocal to bound the smaller term. -/
theorem independent (hx : 0 < x) (hy : 0 < y) (irr : Irrational (y/x)) (H : ℕ) :
    ∀ᶠ n in atTop, ∀ u v : ℕ, 0 < v →
      (u:ℝ) = liftVal t (a n) (b n) x → (v:ℝ) = liftVal t (a n) (b n) y →
        Nat.gcd u v * H < v := by
  let D := Set.range ((↑) : ℕ → ℝ)
  have hc : IsClosed D := Nat.isClosedEmbedding_coe_real.isClosed_range
  have hn (j : ℕ) (hj : j ∈ Icc 1 H) : (j:ℝ)*x/y ∉ D := by
    rintro ⟨i,hi⟩
    have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    have hi' : (0:ℝ) < i := by rw [hi]; positivity
    apply irr.ne_rational j i
    push_cast
    rw [div_eq_div_iff hx.ne' hi'.ne']
    linarith [(eq_div_iff hy.ne').mp hi]
  have he : ∀ᶠ n in atTop, ∀ j ∈ Icc 1 H,
      (j:ℝ) * vary t x ((b n:ℝ)/a n) / vary t y ((b n:ℝ)/a n) ∉ D :=
    (eventually_all_finset _).mpr fun j hj =>
      (((A.cont x).const_mul (j:ℝ)).div (A.cont y) hy.ne').eventually
        (hc.isOpen_compl.eventually_mem (hn j hj))
  filter_upwards [he] with n h
  intro u v hv hu' hv'
  by_contra! hle
  let g := Nat.gcd u v
  have hp : 0 < g := Nat.gcd_pos_of_pos_right u hv
  obtain ⟨i,hi⟩ := Nat.gcd_dvd_left u v
  obtain ⟨j,hj⟩ := Nat.gcd_dvd_right u v
  change u = g*i at hi
  change v = g*j at hj
  have hj' : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ hv : 0 < g*j)
  have hH : j ≤ H := Nat.le_of_mul_le_mul_left (hj.ge.trans hle) hp
  refine h j (mem_Icc.mpr ⟨hj',hH⟩) ⟨i,?_⟩
  have ha : (0:ℝ) < a n := by exact_mod_cast A.pos n
  have hvv : (0:ℝ) < v := by exact_mod_cast hv
  rw [hv',liftVal] at hvv
  rw [eq_div_iff (pos_of_mul_pos_right hvv ha.le).ne']
  apply mul_left_cancel₀ ha.ne'
  rw [mul_left_comm, mul_left_comm (a n:ℝ) (j:ℝ)]
  unfold liftVal at hu' hv'
  rw [← hv',← hu',hi,hj]
  push_cast
  ring

end Approach


open TotalGuess (divisions)

/-- The coefficient bound can be arbitrary, fixed independently of
the window. A short Euclidean test on `x,y` can be followed by two
short ordinary descents, with no arithmetic engine required. -/
def Seeds (a b z r K : ℕ) : Prop :=
  ∃ x y : ℕ, z ≤ y ∧ 0 < y ∧ y < x ∧
    (let m := Nat.gcd x y
     Nat.gcd b (Nat.gcd a m) = Nat.gcd a b ∧
       divisions a m + divisions b (Nat.gcd a m) ≤ 8*testBits r+6) ∧
    ∀ i j : ℕ, i ≤ K → j ≤ K → 0 < i+j → Available a b z r (i*x+j*y)

theorem Approach.seeds (A : Approach t a b z r) (hs : Setup 22 t) (K : ℕ) :
    ∀ᶠ n in atTop, Seeds (a n) (b n) (z n) (r n) K := by
  obtain ⟨x,y,⟨hx,hy,hxy⟩,hlt,h⟩ := hs (K+1)
  obtain ⟨kx,hkx⟩ := h 1 0 (by omega) (by omega) (by omega)
  obtain ⟨ky,hky⟩ := h 0 1 (by omega) (by omega) (by omega)
  simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,add_zero,zero_add] at hkx hky
  obtain ⟨hx',hsx⟩ := A.supply hkx
  obtain ⟨hy',hsy⟩ := A.supply hky
  obtain ⟨I,hI⟩ := A.linear hx'
  obtain ⟨J,hJ⟩ := A.linear hy'
  let H := max I J
  have hs' : ∀ᶠ n in atTop, ∀ i ∈ range (K+1), ∀ j ∈ range (K+1), 0 < i+j →
      ∃ u : ℕ, (u:ℝ) = liftVal t (a n) (b n) (i*x+j*y) ∧
        Available (a n) (b n) (z n) (r n) u := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases hp : 0 < i+j
    · obtain ⟨k,hk⟩ := h i j (mem_range.mp hi).le (mem_range.mp hj).le hp
      exact (A.supply hk).2.mono fun _ hn _ => hn
    · exact .of_forall fun _ h => (hp h).elim
  filter_upwards [A.large hy, (A.cont y).eventually_lt (A.cont x) hlt,
    hsx,hsy,hs', A.independent hx hy hxy H, A.high.eventually (eventually_ge_atTop H)]
    with n hy₀ h₀ ⟨u,hu,_⟩ ⟨v,hv,_⟩ hsup hind hh
  have ha : (0:ℝ) < a n := by exact_mod_cast A.pos n
  have h₁ : z n < v := by exact_mod_cast (show (z n:ℝ) < v by rwa [hv])
  have h₂ : v < u := by
    exact_mod_cast (show (v:ℝ) < u by rw [hu,hv]; exact mul_lt_mul_of_pos_left h₀ ha)
  have hp : 0 < v := by omega
  refine ⟨u,v,h₁.le,hp,h₂,?_,?_⟩
  · have hl := (hI n u hu).mono (le_max_left I J)
    have hr := (hJ n v hv).mono (le_max_right I J)
    have hd := hl.cleanup hr (hp.trans h₂) (hind u v hp hu hv)
    have hB : H ≤ 2^testBits (r n) := by
      apply (hh.trans Nat.lt_two_pow_self.le).trans
      apply Nat.pow_le_pow_right (by decide)
      unfold testBits
      exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
    have hb := hd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hB 2)))
    rw [← pow_mul,mul_comm (testBits (r n)),← pow_succ'] at hb
    have hf := finish_cost (A.pos n) (Nat.gcd_pos_of_pos_right u hp)
      (Nat.dvd_gcd hl.dvd hr.dvd) hb
    exact ⟨hf.1,hf.2.trans (by omega)⟩
  · intro i j hi hj hpos
    obtain ⟨w,hw,havail⟩ := hsup i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) hpos
    rw [A.mixed hx' hy',← hu,← hv] at hw
    have hw' : w = i*u+j*v := by exact_mod_cast hw
    rwa [← hw']

end ShortGCD.Deterministic
