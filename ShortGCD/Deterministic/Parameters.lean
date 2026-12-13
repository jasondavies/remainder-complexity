module

public import ShortGCD.Deterministic.Table
public import ShortGCD.Deterministic.Gates
public import ShortGCD.WordRate

@[expose] public section

/-! # Fixed operating parameters

The test on parameters uses only bounded integer calculations.
The number of digits can be chosen after the radix and the table
have been fixed. No computation of their required sizes is needed.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses FixedRegister.Pulses.Seed

/-- All members of a package are unbounded integers in the analysis. -/
structure Specs where
  d : ℕ
  n : ℕ
  A : Archive

namespace Specs

def D (s : Specs) := 2^s.d
def B (s : Specs) := s.D^(8*s.n)
def K (s : Specs) := (s.D^s.n)^4*s.B^127
def J (s : Specs) := s.B^128
def ticks (s : Specs) := 2^30*s.n
def index (s : Specs) := 1+64*s.ticks
def middle (s : Specs) := 1+64*(s.ticks-400)
def entry (s : Specs) (i : ℕ) := s.A.T % s.A.modulus i - 8*s.A.r

def Valid (s : Specs) : Prop :=
  2^60 ≤ s.d ∧ 8 ≤ s.n ∧ 0 < s.A.r ∧ (∃ l ≤ s.n, s.A.den = 2^l) ∧
  s.A.P ≤ s.A.den ∧ s.A.c ≤ s.A.den ∧ 0 < s.A.T ∧ s.A.T ≤ 2^s.n ∧
  (∀ j < Table.cap s.D,
    64*(s.A.c+s.A.P*j) ≤ s.A.den ∧ 16*(s.entry j+2)^2 ≤ s.A.r ∧
    65536*s.entry j ≤ s.A.den ∧ s.A.T % s.A.modulus j = 8*s.A.r+s.entry j) ∧
  Table.Check s.D s.entry

def lengthBound (d : ℕ) : ℕ :=
  let D := 2^d
  let l := Archive.bits (Table.cap D) (D^12+1)
  8+l+(2*2^l)^Table.cap D

theorem valid_bounded (d : ℕ) (hd : 2^60 ≤ d) :
    ∃ s : Specs, s.d = d ∧ s.n ≤ lengthBound d ∧ s.Valid := by
  let D := 2^d
  have hh : 16 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ d)
  obtain ⟨f,hf,hg⟩ := Table.bounded_check hh
  let l := Archive.bits (Table.cap D) (D^12+1)
  obtain ⟨A,hA,hl,hT⟩ := Archive.bounded_stores (Table.cap D)
    (by unfold Table.cap; positivity) f (D^12+1) (fun j _ => hg j)
  rw [hl] at hT
  let s : Specs := ⟨d,8+l+A.T,A⟩
  have he (j : ℕ) (hj : j < Table.cap D) : s.entry j = f j := by
    change A.T % A.modulus j - 8*A.r = f j
    rw [hA.crt _ hj,Nat.add_sub_cancel_left]
  refine ⟨s,rfl,Nat.add_le_add_left hT (8+l),hd,by dsimp [s]; omega,hA.pos,⟨l,by dsimp [s]; omega,hl⟩,
    hA.stride,hA.offset,hA.dividend,le_trans (by dsimp [s]; omega : A.T ≤ s.n) Nat.lt_two_pow_self.le,?_,?_⟩
  · intro j hj
    rw [he j hj]
    exact ⟨hA.address j hj,hA.small j hj,hA.tiny j hj,hA.crt j hj⟩
  · change Table.Check D s.entry
    intro a ha b hb hl hu hv
    have hi (i : ℕ) (h : i < 5) : Table.cell D a b+i < Table.cap D := by
      have h₁ := Nat.mul_le_mul_right (D^12) ha
      rw [Nat.succ_mul,← pow_add] at h₁
      change _ ≤ D^24 at h₁
      unfold Table.cap Table.cell
      omega
    dsimp only
    rw [he _ (by simpa using hi 0 (by decide)),he _ (hi 1 (by decide)),
      he _ (hi 2 (by decide)),he _ (hi 3 (by decide)),he _ (hi 4 (by decide))]
    exact hf a ha b hb hl hu hv

theorem valid_at (d : ℕ) (hd : 2^60 ≤ d) : ∃ s : Specs, s.d = d ∧ s.Valid := by
  obtain ⟨s,he,_,hv⟩ := valid_bounded d hd
  exact ⟨s,he,hv⟩

end Specs


structure Package extends Specs where
  valid : toSpecs.Valid

namespace Package

variable (P : Package)

theorem speed : 2^60 ≤ P.d := P.valid.1
theorem length : 8 ≤ P.n := P.valid.2.1
theorem npos : 0 < P.n := Nat.zero_lt_of_lt P.length
theorem dpos : 0 < P.d := Nat.zero_lt_of_lt P.speed
theorem large : 2^128 ≤ P.D :=
  Nat.pow_le_pow_right (by decide) (by have := P.speed; omega)
theorem radix : 16 ≤ P.D := le_trans (by decide) P.large
theorem d_positive : 0 < P.D := Nat.zero_lt_of_lt P.radix
theorem bpos : 0 < P.B := pow_pos P.d_positive _
theorem kpos : 0 < P.K := Nat.mul_pos (pow_pos (pow_pos P.d_positive _) _) (pow_pos P.bpos _)
theorem jpos : 0 < P.J := pow_pos P.bpos _
theorem bpow : P.B = 2^(P.d*(8*P.n)) := (pow_mul _ _ _).symm

theorem power {j : ℕ} (h : j ≤ 32) : P.D^j ≤ P.B :=
  Nat.pow_le_pow_right P.d_positive (by have := P.length; omega)

theorem dle : P.D ≤ P.B := by simpa using P.power (j:=1) (by decide)
theorem big : 2^128 ≤ P.B := P.large.trans P.dle
theorem bits : 2^128 ∣ P.B := by
  rw [P.bpow]
  exact pow_dvd_pow _ (by nlinarith [P.speed,P.length])

theorem even : 2 ∣ P.B := dvd_trans (by decide : 2 ∣ 2^128) P.bits

theorem long : 2^30 ≤ P.ticks := Nat.le_mul_of_pos_right _ P.npos

theorem stores : P.A.Stores (Table.cap P.D) P.entry := by
  obtain ⟨_,_,h₀,⟨l,_,hl⟩,h₁,h₂,h₃,_,hs,_⟩ := P.valid
  exact ⟨h₀,⟨l,hl⟩,h₁,h₂,h₃,fun j h => (hs j h).1,fun j h => (hs j h).2.1,
    fun j h => (hs j h).2.2.1,fun j h => (hs j h).2.2.2⟩

theorem sized : P.A.Sized P.B := by
  obtain ⟨_,_,_,⟨l,hl,he⟩,_,_,_,hT,_⟩ := P.valid
  have h : P.n ≤ P.d*(8*P.n) := (show P.n ≤ 8*P.n by omega).trans
    (Nat.le_mul_of_pos_left _ P.dpos)
  rw [P.bpow]
  exact ⟨by positivity,he ▸ pow_dvd_pow _ (hl.trans h),
    hT.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem table : Grid.IntegralTable P.D P.entry :=
  Table.Check.correct P.radix P.valid.2.2.2.2.2.2.2.2.2

theorem freq : Forms.freq P.index ≤ P.D^P.n := by
  have h : P.index+1+512 ≤ 2^60*P.n := by
    unfold Specs.index Specs.ticks
    have := P.length
    omega
  unfold Specs.D
  rw [← pow_mul]
  exact (fib_bound _).trans (Nat.pow_le_pow_right (by decide)
    (h.trans (Nat.mul_le_mul_right _ P.speed)))

theorem spare :
    64*center P.K P.index ≤ P.J ∧ 2*Forms.limit P.B P.index ≤ P.K ∧
    P.B^127 ≤ P.K ∧ P.K ≤ P.J ∧ P.B^127 ∣ P.K := by
  have hD : P.D ≤ P.D^P.n := by simpa using Nat.pow_le_pow_right P.d_positive P.npos
  refine separate (le_trans (by decide) (P.large.trans hD)) ?_ rfl P.freq
  rw [← pow_mul,mul_comm P.n]
  rfl

theorem space : P.B^127 ≤ P.K := P.spare.2.2.1
theorem head : 64*center P.K P.index ≤ P.J := P.spare.1
theorem room : 2*Forms.limit P.B P.index ≤ P.K := P.spare.2.1
theorem well_freq : Forms.freq P.index ≤ P.B :=
  P.freq.trans (Nat.pow_le_pow_right P.d_positive (by omega))

theorem main : Well P.A P.B P.K P.index :=
  well P.bits P.sized.dvd P.well_freq P.spare.2.2.2.2 P.kpos P.spare.2.2.2.1

theorem reader : Well P.A P.B P.J P.index :=
  well P.bits P.sized.dvd P.well_freq (pow_dvd_pow _ (by decide)) P.jpos le_rfl

theorem mid : Well P.A P.B P.K P.middle := by
  refine well P.bits P.sized.dvd (le_trans ?_ P.well_freq) P.spare.2.2.2.2 P.kpos P.spare.2.2.2.1
  apply Nat.fib_mono
  unfold Specs.middle Specs.index
  omega

def device (Z : ℝ) : Device := ⟨P.B,Z,{1},Table.cap P.D,P.entry⟩

theorem cfg (Z : ℝ) (h : 0 < Z) : Config (P.device Z) P.A := by
  refine ⟨P.stores,P.sized,P.big,h,?_,by simp [device]⟩
  intro n hn
  have he : n = 1 := by simpa [device] using hn
  change |(n:ℝ)| ≤ (P.B:ℝ)^2
  rw [Nat.abs_cast,he,Nat.cast_one]
  exact one_le_pow₀ (by exact_mod_cast P.bpos)

def site (Z : ℝ) (h : 0 < Z) (i : ℕ) : Site := ⟨P.device Z,P.A,P.cfg Z h,i,0⟩

end Package


/-! ## Constant words and named coefficients

Each coefficient index denotes a fixed arithmetic formula. The base-`B`
digits of the coefficients are included among the constant words.
Copying a digit to a new stage only uses the new center, the new
word unit and the old digit itself.
-/

/-- `false` selects the main stage, `true` the reader. -/
def Specs.unitScale (s : Specs) (b : Bool) := if b then s.J else s.K

abbrev Coeff := (Bool × TrackId × Bool) ⊕ (Bool × Option Bool) ⊕ Bool ⊕
  (Bool × Fin 128) ⊕ (Fin 9 × Fin 5) ⊕ Fin 6

namespace Coeff

def clock (b : Bool) (j : TrackId) (v : Bool) : Coeff := .inl (b,j,v)
def center (b : Bool) : Coeff := .inr (.inl (b,none))
def unit (b v : Bool) : Coeff := .inr (.inl (b,some v))
def mid (v : Bool) : Coeff := .inr (.inr (.inl v))
def power (b : Bool) (j : Fin 128) : Coeff := .inr (.inr (.inr (.inl (b,j))))
def mix (i : Fin 9) (j : Fin 5) : Coeff := .inr (.inr (.inr (.inr (.inl (i,j)))))
def bare (i : Fin 6) : Coeff := .inr (.inr (.inr (.inr (.inr i))))

end Coeff

def SpecTrack (s : Specs) (k i : ℕ) : TrackId → ℕ
  | none => carrier k i
  | some j => plain s.A k i (label s.A s.B j)

def Specs.shift (s : Specs) : Fin 5 → ℕ :=
  ![0,1,center s.K s.index,quantum s.B s.J s.index,quantum s.B s.J (s.index+1)]

def Specs.option (s : Specs) : Fin 9 → ℕ :=
  ![0,1,64,512,1024,1024*s.B,1024*s.B-1,1024*s.B+128,1024*s.B+127]

def Specs.val (s : Specs) : Coeff → ℕ
  | .inl (b,j,v) => SpecTrack s (s.unitScale b) (s.index+v.toNat) j
  | .inr (.inl (b,none)) => center (s.unitScale b) s.index
  | .inr (.inl (b,some v)) => quantum s.B (s.unitScale b) (s.index+v.toNat)
  | .inr (.inr (.inl v)) => quantum s.B s.K (s.middle+v.toNat)
  | .inr (.inr (.inr (.inl (b,j)))) => if b then Forms.coeff s.B s.index j.val else s.B^j.val
  | .inr (.inr (.inr (.inr (.inl (i,j))))) => s.option i*center s.J s.index+s.shift j
  | .inr (.inr (.inr (.inr (.inr i)))) =>
    ![1,s.J,s.J/2,s.J/4,3*s.J/4,center s.K s.index+1] i

abbrev Letter := Fin 6 ⊕ Fin 5 ⊕ (Coeff × Fin 180)

def Specs.word (s : Specs) : Letter → ℕ
  | .inl i => i.val
  | .inr (.inl j) => ![s.D,s.D^8,s.D^12,s.B,s.B/2] j
  | .inr (.inr (c,j)) => (s.val c/s.B^j.val)%s.B

theorem Package.word_size (P : Package) (i : Letter) : P.word i ≤ P.B := by
  rcases i with i|i|⟨c,j⟩
  · change i.val ≤ P.B
    have := P.big
    omega
  · fin_cases i
    · exact P.dle
    · exact P.power (j:=8) (by decide)
    · exact P.power (j:=12) (by decide)
    · exact le_rfl
    · exact Nat.div_le_self _ _
  · exact (Nat.mod_lt _ P.bpos).le

end ShortGCD.Deterministic.Words
