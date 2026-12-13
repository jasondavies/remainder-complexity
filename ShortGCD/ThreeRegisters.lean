module

public import ShortGCD.TwoRegisterOptimal
public import ShortGCD.CertificateGaps
public import ShortGCD.RecursiveCertificate

@[expose] public section

/-! # A three-register separation at every long Euclidean tail

At a,b compute r = a%b and s = a%r, then compute gcd(b,gcd(r,s))
in place. Whenever s is the gcd the program spends four remainder
calls including verification. A single choice of the initial
quotient makes this possible in front of any sufficiently long
Euclidean tail, and four is optimal even with unbounded space.
-/

namespace ShortGCD.ThreeRegisters

open Register TotalGuess

variable {a b c d r s g x y z : ℕ}

inductive Label
  | begin
  | first
  | guard
  | second
  | test (u : Bool) (i j : Fin 3)
  | step (u : Bool) (i j : Fin 3)
  | out (i : Fin 3)
  deriving Fintype

def exitAt (u : Bool) (i : Fin 3) : Label := if u then .out i else .step true 1 i

def line : Label → Line 3 Label
  | .begin => .cmds [.branch (.eq0 1) (.out 0) .first]
  | .first => .cmds [.assign 2 (.rem 0 1) .guard]
  | .guard => .cmds [.branch (.eq0 2) (.out 1) .second]
  | .second => .cmds [.assign 0 (.rem 0 2) (.test false 2 0)]
  | .test u i j => .cmds [.branch (.eq0 j) (exitAt u i) (.step u i j)]
  | .step u i j => .cmds [.assign i (.rem i j) (.test u j i)]
  | .out i => .halt (.reg i)

def loop (u : Bool) : Register.Euclid line where
  test := .test u
  step := .step u
  exit := exitAt u
  at_test _ _ := rfl
  at_step _ _ := rfl

lemma value (a b : ℕ) :
    Nat.gcd b (Nat.gcd (a%b) (a%(a%b))) = Nat.gcd a b := by
  rw [Nat.gcd_comm (a%b),← Nat.gcd_rec,← Nat.gcd_assoc,Nat.gcd_comm b (a%b),
    ← Nat.gcd_rec,Nat.gcd_comm b a]
  exact Nat.gcd_eq_left (Nat.gcd_dvd_left ..)

def cost (a b : ℕ) :=
  let r := a%b
  let s := a%r
  if b = 0 then 2 else if r = 0 then 4 else
    2*divisions r s + (2*divisions b (Nat.gcd r s)+1)+1+4

lemma tail (u : Fin 3 → ℕ) (hp : 0 < u 2) :
    All line (Nat.gcd (u 1) (Nat.gcd (u 2) (u 0)))
      (2*divisions (u 2) (u 0)+(2*divisions (u 1) (Nat.gcd (u 2) (u 0))+1)+1)
      (.test false 2 0,u) := by
  apply ((loop false).run u 2 0 (by decide) ?_).1
  intro v i hi hv he
  have hw := he 1 (by decide) (by decide)
  have hn : (1:Fin 3) ≠ i := by rcases hi with rfl|rfl <;> decide
  have hg : 0 < v i := hv.symm ▸ Nat.gcd_pos_of_pos_left _ hp
  rw [← hv,← hw]
  exact ((loop true).run v 1 i hn (m:=1) (fun _ _ _ he _ => All.halt rfl he)).2 hg.ne'

theorem executes (u : Fin 3 → ℕ) :
    All line (Nat.gcd (u 0) (u 1)) (cost (u 0) (u 1)) (.begin,u) := by
  unfold cost
  dsimp only
  by_cases hb : u 1 = 0
  · rw [ite_eq_left hb]
    apply All.test rfl
    rw [ite_eq_left hb]
    exact All.halt rfl (by rw [hb,Nat.gcd_zero_right])
  rw [ite_eq_right hb]
  let v := Function.update u 2 (u 0%u 1)
  have hv : v 2 = u 0%u 1 := Function.update_self ..
  have h₀ : v 0 = u 0 := Function.update_of_ne (by decide) ..
  have h₁ : v 1 = u 1 := Function.update_of_ne (by decide) ..
  by_cases hr : u 0%u 1 = 0
  · rw [ite_eq_left hr]
    apply All.test rfl
    rw [ite_eq_right hb]
    apply All.rem rfl hb
    change All line _ 2 (.guard,v)
    apply All.test rfl
    rw [ite_eq_left (hv.trans hr)]
    apply All.halt rfl
    rw [h₁,Nat.gcd_comm,Nat.gcd_rec,hr,Nat.gcd_zero_left]
  rw [ite_eq_right hr]
  apply All.test rfl
  rw [ite_eq_right hb]
  apply All.rem rfl hb
  change All line _ _ (.guard,v)
  apply All.test rfl
  rw [ite_eq_right (by rwa [hv] : v 2 ≠ 0)]
  apply All.rem rfl (by rwa [hv] : v 2 ≠ 0)
  have h := tail (Function.update v 0 (v 0%v 2)) (by
    rw [Function.update_of_ne (by decide : (2:Fin 3) ≠ 0),hv]
    exact Nat.pos_of_ne_zero hr)
  simp only [Function.update_self,Function.update_of_ne (by decide : (2:Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (1:Fin 3) ≠ 0),hv,h₀,h₁,value] at h
  simpa only [h₀,hv] using h

/-- One leading quotient suffices in front of any tail in which
the first remainder is still larger than the gcd. -/
theorem prepend (hb : r < b) (hr : 0 < r) (hl : Nat.gcd b r < b%r) :
    ∃ a < Nat.lcm b r, GapExample.Pattern a b r := by
  have hp := Nat.gcd_pos_of_pos_right b hr
  have hg := hl.trans (Nat.mod_lt b hr)
  have he : Nat.ModEq (Nat.gcd b r) r (Nat.gcd b r) :=
    (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b r)).trans (Nat.mod_self _).symm
  let a := Nat.chineseRemainder' he
  have h₁ : a.val%b = r := Eq.trans a.property.1 (Nat.mod_eq_of_lt hb)
  have h₂ : a.val%r = Nat.gcd b r := Eq.trans a.property.2 (Nat.mod_eq_of_lt hg)
  have h₃ : Nat.gcd a.val b = Nat.gcd b r := by
    rw [Nat.gcd_comm,Nat.gcd_rec,h₁,Nat.gcd_comm]
  have h₄ : b < a.val := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [h,Nat.mod_self] at h₁
      omega
    rw [Nat.mod_eq_of_lt h] at h₁
    rw [h₁,Nat.mod_self] at h₂
    omega
  refine ⟨_,Nat.chineseRemainder'_lt_lcm he (by omega) hr.ne',?_⟩
  exact ⟨by rwa [h₃],by rwa [h₃],hb,h₄,h₁,h₂.trans h₃.symm,by rwa [h₃]⟩

lemma cost_fast (hb : 0 < b) (hr : 0 < a%b) (hs : a%(a%b) = Nat.gcd a b) :
    cost a b = 10 := by
  have hp := Nat.gcd_pos_of_pos_right a hb
  have hg := Nat.gcd_dvd_right a b
  have hx : Nat.gcd a b ∣ a%b := (Nat.dvd_mod_iff hg).mpr (Nat.gcd_dvd_left ..)
  unfold cost
  dsimp only
  rw [ite_eq_right hb.ne',ite_eq_right hr.ne',hs,Nat.gcd_eq_right hx,
    divisions_step _ hp.ne',Nat.mod_eq_zero_of_dvd hx,divisions_zero,
    divisions_step _ hp.ne',Nat.mod_eq_zero_of_dvd hg,divisions_zero]

/-- Every pair of remainder calls has a test between them. -/
def credit : Label → ℕ
  | .step .. | .first | .second => 1
  | _ => 0

lemma spaced {s : Label × (Fin 3 → ℕ)} {n : ℕ} (h : Run line s n c d z) :
    2*c ≤ n + credit s.1 := by
  induction h with
  | @halt l u t z hl hv =>
    cases l <;> simp [line] at hl
    subst t
    simp [Term.calls]
  | @assign l u cs i t l' v n c d z hl hc hv hr ih =>
    have he : credit l = 1 ∧ credit l' = 0 := by
      cases l <;> simp [line] at hl <;> subst cs <;> simp at hc <;>
        rcases hc with ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
    have : t.calls ≤ 1 := by cases t <;> simp [Term.calls]
    simp only [he.1,he.2] at ih ⊢
    omega
  | @branch l u cs t l' l'' n c d z hl hc hr ih =>
    have hu (k : Label) : credit k ≤ 1 := by cases k <;> simp [credit]
    have := hu (cond (t.value u) l' l'')
    dsimp only at ih ⊢
    omega

noncomputable def program := ofLabels line .begin

theorem deterministic : program.Deterministic := by
  apply deterministic_labels
  intro l
  cases l <;> simp [line,Single]

theorem all (u : Fin 3 → ℕ) : All program.line (Nat.gcd (u 0) (u 1))
    (cost (u 0) (u 1)) (0,u) := (executes u).number

theorem correct (a b c z : ℕ) (_ : 0 < a) (_ : 0 < b)
    (h : program.Returns (TailProgram.inputs 3 a b) c z) : z = Nat.gcd a b :=
  ((all _).correct h).1

lemma fast (h : GapExample.Pattern a b r) :
    cost a b = 10 ∧ ∀ c z, program.Returns (TailProgram.inputs 3 a b) c z →
      c = 4 ∧ z = Nat.gcd a b := by
  have hp := h.hg
  have h₁ := h.hgr
  have h₂ := h.hrb
  have h₃ := h.hba
  have hc : cost a b = 10 := cost_fast (by omega) (by rw [h.hab]; omega)
    (by rw [h.hab,h.har])
  refine ⟨hc,?_⟩
  intro c z hr
  have hv := Evaluation.register_lower correct (by omega) (by omega) hr
  rw [Book.callsGcd_eq,GapExample.large_gap h,GapExample.cost h] at hv
  refine ⟨?_,correct _ _ _ _ (by omega) (by omega) hr⟩
  obtain ⟨n,d,ht⟩ := ((ofLabels_returns line Label.begin ..).mp hr).run
  have hu := ht.instructions (executes _)
  have hs := spaced ht
  change n+1 ≤ cost a b at hu
  change 2*c ≤ n+0 at hs
  omega

lemma long (hr : 0 < r) (hd : 3 ≤ divisions b r) : Nat.gcd b r < b%r := by
  have h := divisions_step b hr.ne'
  have hp : 0 < b%r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,divisions_zero] at h
    omega
  have hg : Nat.gcd b r ∣ b%r :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_right ..)).mpr (Nat.gcd_dvd_left ..)
  rcases (Nat.le_of_dvd hp hg).eq_or_lt with he|he
  · have hh : b%r ∣ r := he ▸ Nat.gcd_dvd_right b r
    rw [divisions_step _ hp.ne',Nat.mod_eq_zero_of_dvd hh,divisions_zero] at h
    omega
  exact he

def Gain (a b r : ℕ) :=
  b < a ∧ a%b = r ∧ Nat.gcd a b = Nat.gcd b r ∧
  divisions a b = divisions b r + 1 ∧ G a b = 2 ∧ Book.callsGcd a b = 4 ∧
  (∀ u : Fin 3 → ℕ, u 0 = a → u 1 = b →
    All program.line (Nat.gcd a b) 10 (0,u)) ∧
  (∀ c z, program.Returns (TailProgram.inputs 3 a b) c z → c = 4 ∧ z = Nat.gcd a b) ∧
  ∀ Q : Program 2,
    (∀ x y k w, 0 < y → y < x → Q.Returns (TailProgram.inputs 2 x y) k w → w = Nat.gcd x y) →
    ∀ k w, Q.Returns (TailProgram.inputs 2 a b) k w → divisions b r + 1 ≤ k

lemma gain (h : GapExample.Pattern a b r) : Gain a b r := by
  have hb : 0 < b := (h.hg.trans h.hgr).trans h.hrb
  have hd : divisions a b = divisions b r + 1 := by rw [divisions_step _ hb.ne',h.hab]
  obtain ⟨hc,hf⟩ := fast h
  refine ⟨h.hba,h.hab,?_,hd,GapExample.cost h,?_,?_,hf,?_⟩
  · rw [Nat.gcd_comm,Nat.gcd_rec,h.hab,Nat.gcd_comm]
  · rw [Book.callsGcd_eq,GapExample.large_gap h,GapExample.cost h]
  · intro u h₀ h₁
    simpa only [h₀,h₁,hc] using all u
  · intro Q hQ k w hq
    rw [← hd]
    exact TwoRegisters.lower Q hQ hb h.hba hq

/-- One fixed deterministic program on three registers is correct
on all inputs. A suitable leading quotient puts any Euclidean tail
of three or more divisions on a four-call path through this program.
No partially correct two-register program can skip a division. -/
theorem separation :
    program.Deterministic ∧
    (∀ u : Fin 3 → ℕ, ∃ n, All program.line (Nat.gcd (u 0) (u 1)) n (0,u)) ∧
    ∀ b r, 0 < r → r < b → 3 ≤ divisions b r → ∃ a < Nat.lcm b r, Gain a b r := by
  refine ⟨deterministic,fun u => ⟨_,all u⟩,?_⟩
  intro b r hr hb hd
  obtain ⟨a,ha,hp⟩ := prepend hb hr (long hr hd)
  exact ⟨a,ha,gain hp⟩

end ShortGCD.ThreeRegisters
