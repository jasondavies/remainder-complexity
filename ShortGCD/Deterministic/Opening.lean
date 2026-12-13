module

public import ShortGCD.Deterministic.Normalize

@[expose] public section

/-! # Preparing a block

All constant multipliers needed by the main and reader clocks are
indexed by fixed names. A fresh set of words can be made by multiplying
the two new units by the existing letter values. Only the units and
the clock coefficients need long multiplication.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses FixedRegister.Pulses.Seed

variable {X : Type} {A : Encoding X} {p : X → Stage} {n a : X → ℕ}
  {i j d : ℕ}

theorem place_eq (B a j : ℕ) :
    B*(a/B^(j+1)) + (a/B^j)%B = a/B^j := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.add_comm,Nat.mod_add_div]

theorem horner (h : Data A p 0 n) (H : Power A p d) (m : ℕ) (hd : 2*m ≤ d)
    (ha : ∀ x, a x < (p x).P.B^m)
    (hn : ∀ x, 2*((p x).P.B:ℝ)^16*|(n x:ℝ)| ≤ (p x).Z)
    (hs : ∀ x, ((a x*n x:ℕ):ℝ) ≤ (p x).Z)
    (hw : ∀ j < m, N A p 0 (fun x => (a x/(p x).P.B^j)%(p x).P.B)) :
    Data A p (2*m) (fun x => a x*n x) := by
  let v := fun (j : ℕ) (x : X) => a x/(p x).P.B^j
  let e := fun (j : ℕ) (x : X) => (v j x)%(p x).P.B
  have step (j : ℕ) (x : X) : (p x).P.B*v (j+1) x+e j x = v j x := place_eq ..
  have he (x : X) (j : ℕ) (k : ℕ) (hk : k ≤ v j x) :
      |(k:ℝ)*n x| ≤ (p x).Z := by
    rw [← Nat.cast_mul,Nat.abs_cast]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_right _
      (hk.trans (Nat.div_le_self ..)))).trans (hs x)
  have go (t j : ℕ) (ht : t+j=m) : Data A p (2*t) (fun x => v j x*n x) := by
    induction t generalizing j with
    | zero =>
      apply (H.zero 0 (by omega)).asNat
      intro x
      have hj : j = m := by omega
      simp [v,hj,Nat.div_eq_of_lt (ha x)]
    | succ t ih =>
      have h₁ := ih (j+1) (by omega)
      have h₂ := h₁.timesB H (by omega) (fun x => by
        rw [Nat.cast_mul,← mul_assoc,← Nat.cast_mul]
        exact he x j _ ((Nat.le_add_right _ _).trans (step j x).le))
      have h₃ := ((hw j (by omega)).delay H (2*t) (by omega) (by omega)).timesR
        (h.delay H (2*t) (by omega) (by omega)) H (by omega) hn
        (fun x => he x j _ ((Nat.le_add_left _ _).trans (step j x).le))
      have hid (x : X) :
          (p x).P.B*↑(v (j+1) x*n x) + (e j x:ℝ)*n x = ↑(v j x*n x) := by
        rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,← Nat.mul_assoc,← Nat.add_mul,step]
      have h₄ := h₂.plus h₃ H (by omega) (fun x => by
        change |(p x).P.B*↑(v (j+1) x*n x) + (e j x:ℝ)*n x| ≤ _
        rw [hid,Nat.cast_mul]
        exact he x j _ le_rfl)
      rw [show 2*(t+1) = 2*t+1+1 by omega]
      exact h₄.asNat hid
  exact (go m 0 rfl).asNat (fun x => by simp [v])

theorem Package.long_bound (P : Package) {k : ℕ} (h : k ≤ P.B^160) : k < P.B^180 :=
  h.trans_lt (Nat.pow_lt_pow_right P.twice (by decide))

theorem Raw.byCoeff (h : Data A p 0 n) (H : Power A p d) (hd : 360 ≤ d)
    (k : Coeff) (hk : ∀ x, (p x).P.val k ≤ (p x).P.B^160)
    (hn : ∀ x, 2*((p x).P.B:ℝ)^16*|(n x:ℝ)| ≤ (p x).Z)
    (hs : ∀ x, (((p x).P.val k*n x:ℕ):ℝ) ≤ (p x).Z) :
    Data A p 360 (fun x => (p x).P.val k*n x) :=
  horner h H 180 hd (fun x => (p x).P.long_bound (hk x)) hn hs
    (fun j hj => H.letter (.inr (.inr (k,⟨j,hj⟩))))

namespace Package

variable (P : Package) (b : Bool) (x : ℕ) (hx : 0 < x)

theorem equipped : Well P.A P.B (P.unitScale b) P.index := by
  cases b
  · exact P.main
  · exact P.reader

def openStage : Stage where
  P := P
  Z := (P.unitScale b:ℝ)*x
  pos := mul_pos (by exact_mod_cast (P.equipped b).pos) (by exact_mod_cast hx)
  ticks := P.ticks

theorem center_value :
    base ((P.openStage b x hx).site 0).E = (P.val (Coeff.center b):ℝ)*x :=
  center_eq _ _ _

theorem weight_value (v : Bool) :
    weight ((P.openStage b x hx).site 0) v = (P.val (Coeff.unit b v):ℝ)*x := by
  cases v
  · exact quantum_eq (P.equipped b).pulse P.bpos P.index x
  · exact quantum_eq (P.equipped b).pulse P.bpos (P.index+1) x

theorem clock_value (j : TrackId) (v : Bool) :
    clock ((P.openStage b x hx).site 0) j v = (P.val (Coeff.clock b j v):ℝ)*x := by
  cases j with
  | none => exact carrier_eq (P.equipped b).scale (P.index+v.toNat) x
  | some j =>
      exact plain_eq (P.equipped b).grid P.stores.den_pos (P.index+v.toNat) (label P.A P.B j) x

theorem middle_value (v : Bool) :
    weight ((P.openStage false x hx).site 400) v = (P.val (Coeff.mid v):ℝ)*x := by
  have hl : ((P.openStage false x hx).site 400).idx = P.middle := rfl
  have hz : ((P.openStage false x hx).site 400).Z = (P.K:ℝ)*x := rfl
  have hb : ((P.openStage false x hx).site 400).B = P.B := rfl
  cases v <;> simp only [weight,Site.lane,Bool.false_eq_true,ite_false,ite_true,Site.E,
    Site.J,hl,hz,hb,Coeff.mid,Specs.val,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  · exact quantum_eq P.mid.pulse P.bpos P.middle x
  · exact quantum_eq P.mid.pulse P.bpos (P.middle+1) x


theorem seeded_bound {k : ℕ} (hk : k ∈ Seed.list P.A P.B (P.unitScale b) P.index) :
    0 < k ∧ k ≤ P.B^156 :=
  (P.equipped b).fits (P.cfg 1 zero_lt_one) rfl hk

theorem clock_bound (j : TrackId) (v : Bool) : P.val (Coeff.clock b j v) ≤ P.B^156 := by
  have hc (i : ℕ) :
      SpecTrack P.toSpecs (P.unitScale b) i j ∈ coefficients P.A P.B (P.unitScale b) i := by
    cases j with
    | none => exact Finset.mem_insert_self ..
    | some j => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,label_mem _ _ j,rfl⟩)
  apply (P.seeded_bound b _).2
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  cases v
  · exact Finset.mem_union_left _ (hc _)
  · exact Finset.mem_union_right _ (hc _)

theorem center_bound : P.val (Coeff.center b) ≤ P.B^156 :=
  (P.seeded_bound b (Finset.mem_insert_self ..)).2

theorem unit_bound (v : Bool) : P.val (Coeff.unit b v) ≤ P.B^156 := by
  apply (P.seeded_bound b _).2
  apply Finset.mem_insert_of_mem
  cases v
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

theorem mid_bound (v : Bool) : P.val (Coeff.mid v) ≤ P.K := by
  change Nat.fib (P.middle+v.toNat+512)*(P.K/(256*P.B^24)) ≤ P.K
  have hl : Nat.fib (P.middle+v.toNat+512) ≤ P.B :=
    (Nat.fib_mono (by have := Bool.toNat_le v; omega)).trans P.mid.length
  have hq : P.B ≤ 256*P.B^24 :=
    (Nat.le_self_pow (by decide) P.B).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact (Nat.mul_le_mul_right _ (hl.trans hq)).trans (Nat.mul_div_le ..)

theorem base160 : P.K ≤ P.B^160 :=
  P.spare.2.2.2.1.trans (Nat.pow_le_pow_right P.bpos (by decide))

end Package

/-- The input slots are fixed, including the two displaced integers. -/
abbrev SlotName := (TrackId × Bool) ⊕ (Letter × Bool) ⊕ Bool

def Specs.initial (s : Specs) : SlotName → ℕ
  | .inl (j,v) => s.val (Coeff.clock false j v)
  | .inr (.inl (j,v)) => s.val (Coeff.center false)+s.word j*s.val (Coeff.unit false v)
  | .inr (.inr false) => s.val (Coeff.center false)+1
  | .inr (.inr true) => s.val (Coeff.center false)

structure Start where
  P : Package
  x : ℕ
  y : ℕ
  pos : 0 < x
  le : y ≤ x

namespace Start

variable (u : Start)

def s := u.P.openStage false u.x u.pos

def input := tray s ![fun u => u.x,fun u => u.y] (J:=Empty) Empty.elim

def value : SlotName → ℕ
  | .inr (.inr true) => u.P.val (Coeff.center false)*u.x+u.y
  | i => u.P.initial i*u.x

def slots := Encoding.mkPair (fun i : SlotName => fun u : Start => (u.value i:ℝ))
  (J:=Empty) Empty.elim

theorem raw_size {v : ℕ} (h : v ≤ u.x) : |(v:ℝ)| ≤ u.s.Z := by
  rw [Nat.abs_cast]; exact u.P.within (by omega)

theorem from_slots : Maps slots input id := by
  have h (i : SlotName) : Natural slots (fun u => u.value i) := Read.get (k:=.data) slots i
  refine tray_maps ?_ ?_ (fun i => i.elim)
  · refine ⟨fun j v => ?_,fun j => ?_⟩
    · refine (h (.inl (j,v))).congr ?_
      intro u
      change ((u.P.val (Coeff.clock false j v)*u.x:ℕ):ℝ) = _
      rw [Nat.cast_mul]
      exact (u.P.clock_value false u.x u.pos j v).symm
    · refine ⟨?_,fun v => ?_⟩
      · intro u
        rw [Nat.abs_cast]
        change (u.P.word j:ℝ) ≤ (u.P.B:ℝ)^2
        exact_mod_cast (u.P.word_size j).trans u.P.square
      · refine (h (.inr (.inl (j,v)))).congr ?_
        intro u
        change ↑(u.P.initial (.inr (.inl (j,v)))*u.x) =
          base (u.s.site 0).E + (u.P.word j:ℝ)*weight (u.s.site 0) v
        rw [Specs.initial,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,s,
          u.P.center_value,u.P.weight_value,add_mul,mul_assoc]
  · intro i
    fin_cases i
    · refine ⟨fun u => u.raw_size le_rfl,(h (.inr (.inr false))).congr ?_⟩
      intro u
      change ↑((u.P.val (Coeff.center false)+1)*u.x) = base (u.s.site 0).E+(u.x:ℝ)
      rw [s,u.P.center_value,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    · refine ⟨fun u => u.raw_size u.le,(h (.inr (.inr true))).congr ?_⟩
      intro u
      change ↑(u.P.val (Coeff.center false)*u.x+u.y) = base (u.s.site 0).E+(u.y:ℝ)
      rw [s,u.P.center_value,Nat.cast_add,Nat.cast_mul]


theorem real_pos : (0:ℝ) < u.x := by exact_mod_cast u.pos

theorem start_value : (u.P.D:ℝ)^0/u.x*u.x = 1 := by
  rw [pow_zero,div_mul_cancel₀ _ u.real_pos.ne']

def first : Round where
  P := u.P
  x := u.x
  u := u.x
  v := u.y
  e := 0
  ticks := u.P.ticks-400
  up := u.pos
  vl := u.le
  ul := le_rfl
  el := Nat.zero_le _
  lo := u.start_value.ge
  hi := u.start_value.le.trans u.P.realD.le
  left := by unfold Specs.ticks; have := u.P.length; omega

theorem enough : 400 ≤ u.s.ticks := le_trans (by decide) u.P.long

theorem power : Power input s 400 := ⟨tray_shelf (Maps.id input),enough⟩

theorem left : Data input s 0 Start.x := tray_raw (Maps.id input) 0 (fun u => u.raw_size le_rfl)
theorem right : Data input s 0 Start.y := tray_raw (Maps.id input) 1 (fun u => u.raw_size u.le)

theorem convert (v : Bool) : Data input s 400 (fun u => u.P.val (Coeff.mid v)*u.y) := by
  have h := right.byCoeff power (by decide) (Coeff.mid v)
    (fun u => (u.P.mid_bound v).trans u.P.base160)
    (fun u => u.P.small (by have := u.le; omega))
    (fun u => by
      change ((u.P.val (Coeff.mid v)*u.y:ℕ):ℝ) ≤ (u.P.K:ℝ)*u.x
      exact_mod_cast Nat.mul_le_mul (u.P.mid_bound v) u.le)
  exact h.delay power 400 (by decide) le_rfl

theorem ratio : W input s 400 (fun u => u.first.bot) := by
  refine ⟨fun u => u.first.bot_size,fun v => (convert v).here.congr ?_⟩
  intro u
  change ((u.P.val (Coeff.mid v)*u.y:ℕ):ℝ) =
    ((u.P.D:ℝ)^0/u.x*u.y)*weight (u.s.site 400) v
  rw [pow_zero,s,u.P.middle_value,Nat.cast_mul]
  have := u.real_pos
  field_simp

theorem begin_block : Maps input Round.input first :=
  Round.in_maps (power.atTime 400 le_rfl).advanced
    (left.delay power 400 (by decide) le_rfl).advanced
    (left.delay power 400 (by decide) le_rfl).advanced
    (right.delay power 400 (by decide) le_rfl).advanced
    ((Word.one power 400 le_rfl).advanced.congr (fun u => u.start_value.symm))
    ratio.advanced

def last := u.first.endRound

theorem block : Computed input (fun u => u.P.n) (Round.rows.pull last) :=
  (Round.block.pull first).before begin_block

end Start
end ShortGCD.Deterministic.Words
