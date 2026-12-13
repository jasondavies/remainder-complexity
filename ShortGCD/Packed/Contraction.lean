module

public import ShortGCD.Packed.Coefficients
public import ShortGCD.Packed.Bits
public import ShortGCD.Packed.Mixture

@[expose] public section

/-! # A single contraction, including both kinds of slope

The current modulus w need only be a multiple of the starting gcd.
At each round either x or y supplies a long enough denominator.
All nonterminal states retain both initial operands.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

def sources (U x y : ℕ) := signals (ratio U x 0) x ∪ signals (ratio U x 0) y
def row (U x y w i : ℕ) := sources U x y ∪ signals (ratio U x i) w

structure Current (U x y w i : ℕ) : Prop where
  pos : 0 < w
  le : w ≤ x
  multiple : x.gcd y ∣ w
  normal : Normal U x w i

variable {M : Device} {L : Menu} {S : Finset Item}
    {U x y T H J d i w v m z e a b : ℕ}

theorem sources_card : #(sources U x y) ≤ 4 :=
  (card_union_le ..).trans (Nat.add_le_add (signals_card ..) (signals_card ..))

theorem row_card : #(row U x y w i) ≤ 6 :=
  (card_union_le ..).trans (Nat.add_le_add sources_card (signals_card ..))

lemma dist_dvd {g : ℕ} (ha : g ∣ a) (hb : g ∣ b) : g ∣ Nat.dist a b := by
  rw [Nat.dist]
  exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

/-- One output row from a dual calculation. -/
theorem pack_row (h : Dual M L S e (ratio U x i) z) (hs : sources U x y ⊆ S)
    (he : e ≤ depthLimit) : Layers M L S e (row U x y z i) := by
  refine Layers.block he (row_card.trans (by decide)) ?_
  intro u hu
  rcases mem_union.mp hu with hu|hu
  · exact .mem (hs hu)
  · exact h.out _ hu

theorem Arithmetic.prepare (O : Arithmetic M L U) (R : Room M U x) (hy : y ≤ x) (hw : Current U x y w i)
    (hl : (T*2^H)^2 * x.gcd y < w) :
    ∃ v, v < w ∧ x.gcd y ∣ v ∧ (∀ s : ℕ, 0 < s → s ≤ T*2^H → ¬ w ∣ s*v) ∧
      Dual M L (row U x y w i) 15000 (ratio U x i) v := by
  obtain ⟨c,hc,hh⟩ := long_denominator (Nat.gcd_pos_of_pos_left y R.pos) hl
  have hf : c ≤ x ∧ x.gcd y ∣ c ∧ signals (ratio U x 0) c ⊆ row U x y w i := by
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact ⟨le_rfl,Nat.gcd_dvd_left ..,subset_union_left.trans subset_union_left⟩
    · exact ⟨hy,Nat.gcd_dvd_right ..,subset_union_right.trans subset_union_left⟩
  have h : Division M L (row U x y w i) 0 U x c w i :=
    ⟨O,R,.get hf.2.2,.get subset_union_right,hw.normal,hf.1,hw.le⟩
  exact ⟨c%w,Nat.mod_lt _ hw.pos,Nat.dvd_mod_iff hw.multiple |>.mpr hf.2.1,hh,h.remainder⟩

namespace Scheme
variable (P : Scheme M L U T H J d)
include P

theorem shorten (R : Room M U x) (hy : y ≤ x) (hw : Current U x y w i)
    (hl : (T*2^H)^2 * x.gcd y < w) :
    ∃ z h t, 0 < z ∧ x.gcd y ∣ z ∧ 2^h*z ≤ w ∧ d ≤ h ∧ h ≤ H ∧
      t*d ≤ 16000*h ∧ Layers M L (row U x y w i) t (row U x y z i) := by
  obtain ⟨v,hv,hg,ha,h⟩ := P.ops.prepare R hy hw hl
  have hr := ratio_pos P.ops.pos R.pos i
  let S := row U x y w i
  have h' : Dual M L S 15000 (ratio U x i) w := .get subset_union_right
  have hn := hw.normal.high
  rcases P.cover v w hv with ⟨p,q,hq,he⟩|⟨r,hr',hr₀,hrt,hrg⟩
  · have hq' : q ≤ T*2^H := he.bound.trans (Nat.le_mul_of_pos_left _ P.pos)
    obtain ⟨hp,hb⟩ := shrink_close he (ha q he.pos hq')
    have hq'' := hq'.trans P.fit
    have h₁ := hq.trans_le P.short
    have h₂ : q ≤ M.B^2 := hq''.trans P.ops.word_bound
    let V := insert (word (q:ℝ)) (insert (word (p:ℝ)) S)
    have h₃ : Layers M L S (4*J) V :=
      pair_bits P.zero P.ops.one ((Nat.add_le_add_right row_card 2).trans (by decide))
        h₂ (he.top.trans h₂) h₁ (he.top.trans_lt h₁)
    have hs : S ⊆ V := (subset_insert ..).trans (subset_insert ..)
    have h₄ := Dual.diff_mul P.ops R hr.le (h.mono hs) (h'.mono hs) hv.le hw.le hn
      (.mem (mem_insert_self ..)) (.mem (mem_insert_of_mem (mem_insert_self ..)))
      hq'' (he.top.trans hq'')
    exact ⟨_,H,4*J+15002,hp,
      dist_dvd (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hw.multiple _),hb,
      P.span,le_rfl,by linarith [P.price,P.span],
      h₃.trans (pack_row h₄ (subset_union_left.trans hs) (by decide))⟩
  · have htr : T*r ≤ T*2^H := Nat.mul_le_mul_left _ hrt.le
    obtain ⟨ha',hb',hz,hs⟩ := shrink_hit P.pos (ha _ (Nat.mul_pos P.pos hr₀) htr)
      hw.pos hv hr₀ hrg
    obtain ⟨hc,hd⟩ := P.coefficients hr' hrt hr hw.pos hv hw.normal.low hn h h'
    have hk := Dual.diff_mul P.ops R hr.le (h.depth (by omega)) (h'.depth (by omega))
      hv.le hw.le hn hc hd (ha'.trans (P.input hrt)) (hb'.trans (P.input hrt))
    rw [Nat.dist_eq_sub_of_le_right hz.le] at hk
    exact ⟨_,d,15082,Nat.sub_pos_of_lt hz,
      Nat.dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hw.multiple _),
      hs.le,le_rfl,P.span,by omega,pack_row hk subset_union_left (by decide)⟩

end Scheme

/-- A shortening algorithm that works with any physical scale.
The rest of the reduction only uses its guaranteed gain and price. -/
structure Strategy (M : Device) (L : Menu) (U T H d : ℕ) : Prop where
  ops : Arithmetic M L U
  zero : 0 ∈ M.consts
  height : 2^H ≤ U
  rate : 0 < d
  span : d ≤ H
  step : ∀ {V : Device} {x y w i : ℕ}, Arithmetic V L U → 0 ∈ V.consts →
    Room V U x → y ≤ x → Current U x y w i → (T*2^H)^2 * x.gcd y < w →
    ∃ z h t, 0 < z ∧ x.gcd y ∣ z ∧ 2^h*z ≤ w ∧ d ≤ h ∧ h ≤ H ∧
      t*d ≤ 16000*h ∧ Layers V L (row U x y w i) t (row U x y z i)

theorem Scheme.strategy (P : Scheme M L U T H J d) : Strategy M L U T H d := by
  refine ⟨P.ops,P.zero,P.height,P.rate,P.span,?_⟩
  intro V x y w i O h₀
  have P' : Scheme V L U T H J d :=
    ⟨O,h₀,P.pos,P.member,P.fit,P.short,P.price,P.rate,P.span,P.recover,P.cover⟩
  exact P'.shorten

theorem advance (O : Arithmetic M L U)
    (R : Room M U x) (hw : Current U x y w i)
    (hp : 0 < z) (hg : x.gcd y ∣ z) (hz : z ≤ w) (hl : x ≤ M.B^64*z) :
    ∃ j, Current U x y z j ∧ Layers M L (row U x y z i) 1024 (row U x y z j) := by
  have hr := ratio_pos O.pos R.pos i
  have hn : ratio U x i * z ≤ U := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hz : (z:ℝ) ≤ w) hr.le).trans hw.normal.high
  obtain ⟨j,hj,h⟩ := new_index O R.pos hl hw.normal.steps hn
  have hh : Dual M L (row U x y z i) 0 (ratio U x i) z := .get subset_union_right
  have hd := rescale O hh hj h.high
  exact ⟨j,⟨hp,hz.trans hw.le,hg,h⟩,
    pack_row (hd.depth (by have := h.steps; omega)) subset_union_left (by decide)⟩

end ShortGCD.Packed
