module

public import ShortGCD.FixedHeight

@[expose] public section

/-! # Finding a repeated multiplier

Choose one of three older values at each move. Local bounds on the
Euclidean ratios control both quotients and prevent a jump over a
neighborhood with many small ratios. Infinitely many well-controlled
sites will imply that one multiplier occurs infinitely often.
-/

noncomputable section

namespace ShortGCD.FixedRegister

variable {V : ℕ → ℝ} {i j l k A : ℕ} {C T : ℝ}

namespace Descent

/-- A scale with three available values and a bound on nearby ratios. -/
structure Window (V : ℕ → ℝ) (C : ℝ) (i A : ℕ) : Prop where
  descent : Descent V
  large : 1 ≤ A
  lower : V (i+3) < C
  upper : C ≤ V (i+2)
  ratios : ∀ k, i ≤ k → k ≤ i+3+40*A → V k ≤ 2^A*V (k+1)

/-- The first remainder in a proposed move. -/
private structure First (V : ℕ → ℝ) (C : ℝ) (i j : ℕ) (T : ℝ) where
  lo : i ≤ j
  hi : j ≤ i+2
  q : ℕ
  hq : 0 < q
  bq : (q:ℝ) ≤ T^3
  H : ℝ
  eq : H = V j - q*C
  nonneg : 0 ≤ H
  small : H < C

private lemma divide {x y : ℝ} (hp : 0 < y) (hle : y ≤ x) :
    ∃ q : ℕ, 0 < q ∧ 0 ≤ x-q*y ∧ x-q*y < y := by
  have h : 1 ≤ x/y := (one_le_div hp).mpr hle
  have h' := (le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans h))
  have h'' := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x/y))
  exact ⟨⌊x/y⌋₊,Nat.floor_pos.mpr h,sub_nonneg.mpr h',by linarith⟩

private lemma either_big {C R F u v a b : ℝ} (hF : 0 ≤ F)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ R) (hB : b ≤ R) (h : C ≤ F * |a*u-b*v|) :
    C ≤ F*R*u ∨ C ≤ F*R*v := by
  rw [mul_assoc,mul_assoc]
  rcases le_total (b*v) (a*u) with h₁|h₁
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg hb hv)).trans (mul_le_mul_of_nonneg_right hA hu)) hF)
  · right
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg ha hu)).trans (mul_le_mul_of_nonneg_right hB hv)) hF)

namespace Window

variable (W : Window V C i A)
include W

private theorem scale_pos : 0 < C := (W.descent.pos _).trans W.lower

private theorem two : (2:ℝ) ≤ 2^A := by
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) W.large

private theorem first (hl : i ≤ j) (hu : j ≤ i+2) : Nonempty (First V C i j (2^A)) := by
  have h0 := W.ratios i le_rfl (by omega)
  have h1 := W.ratios (i+1) (by omega) (by omega)
  have h2 := W.ratios (i+2) (by omega) (by omega)
  have hp := W.scale_pos
  obtain ⟨q,hq,hq₁,hq₂⟩ := divide hp (W.upper.trans (W.descent.anti.antitone hu))
  refine ⟨⟨hl,hu,q,hq,?_,_,rfl,hq₁,hq₂⟩⟩
  have h3 : V i ≤ (2^A)^3*C := by
    calc V i
      _ ≤ 2^A*V (i+1) := h0
      _ ≤ 2^A*(2^A*V (i+2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2^A*(2^A*(2^A*V (i+3))) := by gcongr
      _ ≤ 2^A*(2^A*(2^A*C)) := by have := W.lower; gcongr
      _ = (2^A)^3*C := by ring
  exact (mul_le_mul_iff_left₀ hp).mp
    ((sub_nonneg.mp hq₁).trans ((W.descent.anti.antitone hl).trans h3))


private theorem sep {a b r : ℕ} (hr : r ≤ 20) (hij : i ≤ j) (hjl : j < l) (hli : l ≤ i+2)
    (ha : 0 < a) (hb : (b:ℝ) ≤ (2^A)^r) :
    C ≤ (2^A)^(r+2) * |(a:ℝ)*V j - b*V l| := by
  rw [← pow_mul] at hb
  rw [pow_add,← pow_mul]
  refine W.descent.separation (by linarith [W.two]) W.lower W.upper ?_ hij hjl hli ha hb
  intro k hlo hhi
  apply W.ratios k hlo
  nlinarith

private theorem good_first (x : First V C i j (2^A)) (y : First V C i l (2^A))
    (h : j < l) : C ≤ (2^A)^8*x.H ∨ C ≤ (2^A)^8*y.H := by
  have he := W.sep (by decide : 3 ≤ 20) x.lo h y.hi y.hq x.bq
  rw [show (y.q:ℝ)*V j-x.q*V l = y.q*x.H-x.q*y.H by rw [x.eq,y.eq]; ring] at he
  have hh := either_big (by positivity) x.nonneg y.nonneg (by positivity) (by positivity)
    y.bq x.bq he
  rw [← pow_add] at hh
  exact hh

end Window

private structure Second {i j : ℕ} {V : ℕ → ℝ} {C T : ℝ} (x : First V C i j T) where
  pos : 0 < x.H
  h : ℕ
  hh : 0 < h
  bh : (h:ℝ) ≤ T^8
  z : ℝ
  eq : z = C - h*x.H
  nonneg : 0 ≤ z
  small : z < x.H

namespace Window

variable (W : Window V C i A)
include W

private theorem second {x : First V C i j (2^A)}
    (hx : C ≤ (2^A)^8*x.H) : Nonempty (Second x) := by
  have hp := W.scale_pos
  have hh : 0 < x.H := pos_of_mul_pos_right (hp.trans_le hx) (by positivity)
  obtain ⟨h,hh',h1,h2⟩ := divide hh x.small.le
  refine ⟨⟨hh,h,hh',?_,_,rfl,h1,h2⟩⟩
  exact le_of_mul_le_mul_right ((sub_nonneg.mp h1).trans hx) hh

private theorem bh {x : First V C i j (2^A)} (u : Second x) :
    ↑(x.q*u.h+1) ≤ (2^A:ℝ)^12 := by
  have hq := mul_le_mul x.bq u.bh (by positivity) (by positivity)
  push_cast
  rw [← pow_add,show 3+8 = 11 by rfl] at hq
  have ht : (1:ℝ) ≤ 2^A := by linarith [W.two]
  have h1 := one_le_pow₀ (n:=11) ht
  have h2 := mul_le_mul_of_nonneg_left W.two (by positivity : (0:ℝ) ≤ (2^A)^11)
  rw [show 12 = 11+1 by rfl,pow_succ]
  linarith


private theorem good_second {x : First V C i j (2^A)} {y : First V C i l (2^A)}
    (u : Second x) (v : Second y) (h : j < l) :
    C ≤ (2^A)^34*u.z ∨ C ≤ (2^A)^34*v.z := by
  let a := u.h*(y.q*v.h+1)
  let b := v.h*(x.q*u.h+1)
  have ha : 0 < a := Nat.mul_pos u.hh (Nat.succ_pos _)
  have hb : (b:ℝ) ≤ (2^A)^20 := by
    unfold b
    rw [Nat.cast_mul]
    have ht := mul_le_mul v.bh (W.bh u) (by positivity) (by positivity)
    rw [← pow_add] at ht
    exact ht
  have hs := W.sep (by decide : 20 ≤ 20) x.lo h y.hi ha hb
  have he : (a:ℝ)*V j-b*V l = ↑(x.q*u.h+1)*v.z - ↑(y.q*v.h+1)*u.z := by
    rw [u.eq,v.eq,x.eq,y.eq]
    unfold a b
    push_cast
    ring
  rw [he] at hs
  have hh := either_big (by positivity) v.nonneg u.nonneg (by positivity) (by positivity)
    (W.bh u) (W.bh v) hs
  rw [← pow_add] at hh
  exact hh.symm

private theorem best {x : First V C i j (2^A)} (u : Second x)
    (hu : C ≤ (2^A)^34*u.z) :
    ∃ (m : ℕ) (z : ℝ), Hop V C z m ∧ 0 < m ∧ m ≤ 2^(11*A) ∧
      2*z < C ∧ C ≤ 2^(34*A)*z := by
  have hp := W.scale_pos
  have hpos : 0 < u.z := pos_of_mul_pos_right (hp.trans_le hu) (by positivity)
  refine ⟨x.q*u.h,u.z,⟨j,x.q,u.h,x.H,rfl,x.eq,u.pos,x.small,u.eq,hpos,u.small⟩,
    Nat.mul_pos x.hq u.hh,?_,?_,?_⟩
  · have h := mul_le_mul x.bq u.bh (by positivity) (by positivity)
    rw [← pow_add,← pow_mul,Nat.mul_comm] at h
    exact_mod_cast h
  · have h1 : (1:ℝ) ≤ u.h := by exact_mod_cast u.hh
    linarith [u.small,u.eq,le_mul_of_one_le_left u.pos.le h1]
  · rwa [Nat.mul_comm,pow_mul]


private theorem choose_pair {x : First V C i j (2^A)} {y : First V C i l (2^A)}
    (h : j < l) (hx : C ≤ (2^A)^8*x.H) (hy : C ≤ (2^A)^8*y.H) :
    ∃ (m : ℕ) (z : ℝ), Hop V C z m ∧ 0 < m ∧ m ≤ 2^(11*A) ∧
      2*z < C ∧ C ≤ 2^(34*A)*z := by
  obtain ⟨u⟩ := W.second hx
  obtain ⟨v⟩ := W.second hy
  rcases W.good_second u v h with hu | hv
  · exact W.best u hu
  · exact W.best v hv

theorem move :
    ∃ (m : ℕ) (z : ℝ), Hop V C z m ∧ 0 < m ∧ m ≤ 2^(11*A) ∧
      2*z < C ∧ C ≤ 2^(34*A)*z := by
  obtain ⟨x⟩ := W.first (j:=i) le_rfl (by omega)
  obtain ⟨y⟩ := W.first (j:=i+1) (by omega) (by omega)
  obtain ⟨z⟩ := W.first (j:=i+2) (by omega) le_rfl
  rcases W.good_first x y (by omega) with hx | hy
  · rcases W.good_first y z (by omega) with hy | hz
    · exact W.choose_pair (by omega) hx hy
    · exact W.choose_pair (by omega) hx hz
  · rcases W.good_first x z (by omega) with hx | hz
    · exact W.choose_pair (by omega) hx hy
    · exact W.choose_pair (by omega) hy hz

end Window


/-- At such an index all log gaps admit a common linear envelope
whose slope is small enough for the next argument. -/
def Site (V : ℕ → ℝ) (K g : ℕ) : Prop :=
  ∀ j, V j ≤ 2^(K + ((g-j)+(j-g))/1000) * V (j+1)

def Sites (V : ℕ → ℝ) : Prop := ∃ K, ∀ n, ∃ g ≥ n, Site V K g

private def Move (V : ℕ → ℝ) (K : ℕ) (C z : ℝ) (m : ℕ) : Prop :=
  Hop V C z m ∧ 0 < m ∧ 2*z < C ∧
    ∀ g, Site V K g → V g ≤ C → z < V g → m ≤ 2^(100*(K+1))

variable {K g : ℕ} (D : Descent V)

include D in
private theorem window_at (h₀ : V (i+3) < C) (h₁ : C ≤ V (i+2))
    (h : Site V K g) (hig : i ≤ g) :
    Window V C i (2*(K+1)+(g-i)/500) := by
  refine ⟨D,by omega,h₀,h₁,?_⟩
  intro j hl hu
  refine (h j).trans (mul_le_mul_of_nonneg_right ?_ (D.pos (j+1)).le)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

include D in
private theorem make_move (hs : ∀ n, ∃ g ≥ n, Site V K g) (hp : 0 < C) (hu : C ≤ V 2) :
    ∃ (m : ℕ) (z : ℝ), Move V K C z m := by
  classical
  obtain ⟨i,hi,hc⟩ := D.locate hp hu
  let g := Nat.find (hs i)
  have hg : i ≤ g ∧ Site V K g := Nat.find_spec (hs i)
  let A := 2*(K+1)+(g-i)/500
  have W : Window V C i A := D.window_at hi hc hg.2 hg.1
  obtain ⟨m,z,hz,hm,hm',hl,hr⟩ := W.move
  refine ⟨m,z,hz,hm,hl,?_⟩
  intro l hsite hv hzl
  have hil : i ≤ l := by
    have h := D.anti.le_iff_ge.mp (hv.trans hc)
    omega
  have hgl : g ≤ l := Nat.find_min' (hs i) ⟨hil,hsite⟩
  have hlg : l < (i+3)+2*(34*A) := by
    apply D.anti.lt_iff_gt.mp
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^(34*A) by positivity)
    exact ((D.geometric (i+3) (34*A)).trans_lt hi).trans
      (hr.trans_lt (mul_lt_mul_of_pos_left hzl (by positivity)))
  refine hm'.trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold A at *
  omega

private theorem move_pos {z : ℝ} {m : ℕ} (h : Move V K C z m) : 0 < z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h.1
  exact hp


include D in
private theorem trajectory {α : ℝ} (hs : ∀ n, ∃ g ≥ n, Site V K g)
    (hp : 0 < α) (hle : α ≤ V 2) :
    ∃ (c : ℕ → ℝ) (d : ℕ → ℕ), c 0 = α ∧ ∀ i, Move V K (c i) (c (i+1)) (d i) := by
  let X := Set.Ioc (0:ℝ) (V 2)
  have hx : ∀ x : X, ∃ (m : ℕ) (y : X), Move V K x.val y.val m := by
    intro x
    obtain ⟨m,y,h⟩ := D.make_move hs x.property.1 x.property.2
    have hy := move_pos h
    exact ⟨m,⟨y,hy,(show y ≤ x.val by linarith [h.2.2.1]).trans x.property.2⟩,h⟩
  choose d f hf using hx
  let u n := f^[n] (⟨α,hp,hle⟩ : X)
  refine ⟨fun n => (u n).val,fun n => d (u n),rfl,?_⟩
  intro i
  change Move V K (u i).val (u (i+1)).val (d (u i))
  rw [show u (i+1) = f (u i) from Function.iterate_succ_apply' ..]
  exact hf _

private theorem cross {c : ℕ → ℝ} {d : ℕ → ℕ} (h : ∀ i, Move V K (c i) (c (i+1)) (d i))
    {z : ℝ} (hz : 0 < z) {i : ℕ} (hi : z ≤ c i) :
    ∃ l ≥ i, z ≤ c l ∧ c (l+1) < z := by
  have bound (n : ℕ) : 2^n*c (i+n) ≤ c i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ,pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h (i+n)).2.2.1.le (by positivity)).trans ih
  have hex : ∃ n, c (i+n+1) < z := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (c i / z) (by norm_num : (1:ℝ) < 2)
    have hlt : c (i+n) < z := lt_of_mul_lt_mul_left
      ((bound n).trans_lt ((div_lt_iff₀ hz).mp hn)) (by positivity)
    exact ⟨n,by linarith [(h (i+n)).2.2.1]⟩
  refine ⟨i+Nat.find hex,by omega,?_,Nat.find_spec hex⟩
  cases he : Nat.find hex with
  | zero => simpa using hi
  | succ n => exact le_of_not_gt (Nat.find_min hex (m:=n) (by omega))

include D in
private theorem frequent {c : ℕ → ℝ} {d : ℕ → ℕ}
    (hs : ∀ n, ∃ g ≥ n, Site V K g)
    (h : ∀ i, Move V K (c i) (c (i+1)) (d i)) (i : ℕ) :
    ∃ j ≥ i, d j ≤ 2^(100*(K+1)) := by
  have hpc : 0 < c i := by linarith [move_pos (h i),(h i).2.2.1]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (V 0 / c i) (by norm_num : (1:ℝ)<2)
  obtain ⟨g,hg,hsite⟩ := hs (0+2*n)
  have h₁ : V g ≤ c i := (D.anti.antitone hg).trans (le_of_mul_le_mul_left
    ((D.geometric 0 n).trans ((div_lt_iff₀ hpc).mp hn).le) (by positivity))
  obtain ⟨l,hl,hl₁,hl₂⟩ := cross h (D.pos g) h₁
  exact ⟨l,hl,(h l).2.2.2 g hsite hl₁ hl₂⟩

open Filter Finset

private theorem infinite_pigeonhole {f : ℕ → ℕ} {N : ℕ}
    (h : ∀ i, ∃ j ≥ i, f j ≤ N) : ∃ m, ∀ i, ∃ j ≥ i, f j = m := by
  by_contra! hn
  have he : ∀ᶠ j in atTop, ∀ k ∈ range (N+1), f j ≠ k := by
    apply (eventually_all_finset _).mpr
    intro k _
    obtain ⟨i,hi⟩ := hn k
    exact eventually_atTop.mpr ⟨i,hi⟩
  obtain ⟨i,hi⟩ := eventually_atTop.mp he
  obtain ⟨j,hj,hm⟩ := h i
  exact hi j hj (f j) (mem_range.mpr (by omega)) rfl

include D in
/-- Every controlled forward sequence has moves with a repeated multiplier
starting at any positive center below the third term. -/
theorem returns {α : ℝ} (hs : Sites V) (hp : 0 < α) (hle : α ≤ V 2) : Returns V α := by
  obtain ⟨K,hs⟩ := hs
  obtain ⟨c,d,hc,h⟩ := D.trajectory hs hp hle
  obtain ⟨m,hm⟩ := infinite_pigeonhole (D.frequent hs h)
  obtain ⟨j,_,rfl⟩ := hm 0
  exact ⟨c,d,d j,hc,(h j).2.1,fun i => (h i).1,hm⟩

end Descent

end ShortGCD.FixedRegister
