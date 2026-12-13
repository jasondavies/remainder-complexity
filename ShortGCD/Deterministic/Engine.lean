module

public import ShortGCD.Deterministic.Decode

@[expose] public section

/-! # A deterministic gcd routine at every certified speed

For one parameter package held fixed during a run, a block costs
`O(n)` and every renewal decreases the first argument by more than
`2^(d*n)`. The implicit constant is independent of the package. The
quotient bound used to count the blocks is absent from the input.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

/-- A stopped round of a block. -/
structure EndBlock extends Round where
  gap : toRound.stop

namespace EndBlock

variable (u : EndBlock)

def view := Round.rows.pull toRound
def done := u.z = 0
def g := Nat.gcd u.u u.v
def small (q : ℕ) := u.x ≤ 2^(u.P.d*q)*u.g

theorem to_rows : Maps view Round.rows toRound := .pull _ _

theorem current : Shelf view (fun u => u.nextSite) 0 :=
  tray_shelf to_rows

theorem zraw : Data view (fun u => u.nextSite) 0 (fun u => u.z) :=
  tray_raw to_rows 1 (fun u => u.size u.zsize)

theorem craw : Data view (fun u => u.nextSite) 0 (fun u => u.c) :=
  tray_raw to_rows 2 (fun u => u.size u.csize)

theorem guard : Test view done :=
  (zraw.bare (show Power view (fun u => u.nextSite) 0 from
    ⟨current,fun _ => Nat.zero_le _⟩) le_rfl).eq_zero

theorem answer : Natural view (fun u => u.c) :=
  craw.bare (show Power view (fun u => u.nextSite) 0 from
    ⟨current,fun _ => Nat.zero_le _⟩) le_rfl

theorem value (h : u.done) : u.c = u.g := by
  change u.z = 0 at h
  simpa only [h,Nat.gcd_zero_left,g] using u.gcd

end EndBlock

namespace Start

variable (u : Start)

def endBlock : EndBlock := ⟨u.last,u.first.ended.1⟩

theorem same_package : u.endBlock.P = u.P := u.first.ended.2.1
theorem same_x : u.endBlock.x = u.x := u.first.ended.2.2.1
theorem same_gcd : u.endBlock.g = Nat.gcd u.x u.y := u.first.ended.2.2.2.1

theorem reach : Computed input (fun u => u.P.n) (EndBlock.view.pull endBlock) := block

end Start

/-- The case in which a stopped block initiates a new one. -/
structure Repeat extends EndBlock where
  active : ¬toEndBlock.done

namespace Repeat

variable (u : Repeat)

theorem pos : 0 < u.z := Nat.pos_of_ne_zero u.active

def relay : Relay where
  P := u.P
  x := u.x
  w := u.z
  c := u.c
  ticks := u.ticks-128
  pos := u.pos
  gap := u.gap
  cap := u.csize
  time := by
    have h : 768 ≤ u.ticks := u.time
    omega

def view := EndBlock.view.pull toEndBlock
def next := u.relay.next.endBlock

theorem same_package : u.next.P = u.P := u.relay.next.same_package
theorem smaller : u.next.x = u.z := u.relay.next.same_x
theorem same_gcd : u.next.g = u.g := u.relay.next.same_gcd.trans u.reduce

theorem prepare : Maps view Relay.input relay := by
  have hp := Maps.pull EndBlock.view toEndBlock
  refine tray_maps (EndBlock.current.comp hp) ?_ (fun i => i.elim)
  intro i
  fin_cases i
  · exact EndBlock.zraw.comp hp
  · exact EndBlock.craw.comp hp

theorem compute : Computed view (fun u => u.P.n) (EndBlock.view.pull next) := by
  have a : Computed view (fun u => u.P.n) (Start.input.pull (fun u => u.relay.next)) :=
    (Relay.return_main.pull relay).before prepare
  exact a.seq (Start.reach.pull _)

theorem saved : 2^(u.P.d*u.P.n)*u.next.x < u.x := by
  rw [u.smaller]
  have h : 2^(u.P.d*u.P.n) ≤ u.P.B := by
    rw [u.P.bpow]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.mul_le_mul_right _ (h.trans (Nat.le_self_pow (by decide) _))).trans_lt u.gap

theorem smaller_budget {q : ℕ} (h : u.small q) :
    u.P.n < q ∧ u.next.small (q-u.P.n) := by
  have hg : u.g ≤ u.next.x := by
    rw [u.smaller,EndBlock.g,← u.gcd]
    exact Nat.le_of_dvd u.pos (Nat.gcd_dvd_left _ _)
  have he := u.saved.trans_le h
  have hh : u.P.n < q := by
    by_contra! hl
    exact he.not_ge (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl)) hg)
  refine ⟨hh,?_⟩
  rw [EndBlock.small,u.same_package,u.same_gcd]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(u.P.d*u.P.n) by positivity)
  rw [← Nat.mul_assoc,← pow_add,← Nat.left_distrib,Nat.add_sub_of_le hh.le]
  exact he.le

end Repeat

namespace EndBlock

def transition (u : EndBlock) (n : ℕ) (v : EndBlock) :=
  ∃ w : Repeat, w.toEndBlock = u ∧ w.P.n = n ∧ w.next = v

theorem body : Implements view view transition := by
  obtain ⟨m,K,hK,hm⟩ := Repeat.compute.run
  refine ⟨m,K,hK,?_⟩
  rintro _ _ _ ⟨w,rfl,rfl,rfl⟩
  exact hm w

theorem cost (u : EndBlock) (q : ℕ) (h : u.small q) :
    ∃ v : EndBlock, v.c = u.g ∧ ∃ i ≤ 2*q, Until done transition u i v := by
  by_cases hd : u.done
  · exact ⟨u,u.value hd,_,Nat.zero_le _,.stop hd⟩
  let w : Repeat := ⟨u,hd⟩
  have hp : 0 < u.P.n := u.P.npos
  obtain ⟨hn,hs⟩ := w.smaller_budget h
  change u.P.n < q at hn
  obtain ⟨v,hv,j,hj,ht⟩ := cost w.next (q-u.P.n) hs
  exact ⟨v,hv.trans w.same_gcd,u.P.n+1+j,by omega,.more hd ⟨w,rfl,rfl,rfl⟩ ht⟩
termination_by q

def finish (u : EndBlock) (n y : ℕ) :=
  ∃ q, u.small q ∧ 2*q ≤ n ∧ u.g = y

theorem engine : Implements view (.natural id) finish := by
  have hm : Maps view (.natural id) (fun u => u.c) := Maps.natural answer
  have h := (body.loop guard).after (Q:=fun u n y => ∃ v, Until done transition u n v ∧ v.c=y)
    hm (fun _ _ _ e => e)
  apply h.weaken
  rintro u n _ ⟨q,hq,hl,rfl⟩
  obtain ⟨v,hv,i,hi,ht⟩ := cost u q hq
  exact ⟨i,hi.trans hl,v,ht,hv⟩

end EndBlock

namespace Start

/-- `q` can be any upper bound in speed units for the logarithm of
the larger reduced argument, and need never be computed. -/
def solves (u : Start) (t g : ℕ) :=
  ∃ q, u.x ≤ 2^(u.P.d*q)*u.x.gcd u.y ∧ u.P.n+2*q ≤ t ∧ u.x.gcd u.y = g

theorem engine : Implements input (.natural id) solves := by
  have h : Implements input EndBlock.view (fun u t v => u.P.n ≤ t ∧ u.endBlock = v) := by
    obtain ⟨m,K,hK,hm⟩ := reach.run
    refine ⟨m,K,hK,?_⟩
    rintro u t _ ⟨hl,rfl⟩
    exact (hm u).mono (Nat.mul_le_mul_left _ hl)
  apply h.seq EndBlock.engine
  rintro u t _ ⟨q,hq,ht,rfl⟩
  refine ⟨u.endBlock,_,_,ht,⟨le_rfl,rfl⟩,q,?_,le_rfl,u.same_gcd⟩
  rwa [EndBlock.small,u.same_package,u.same_x,u.same_gcd]

theorem engine_slots : Implements slots (.natural id) solves :=
  engine.before from_slots (fun _ _ _ h => h)

end Start
end ShortGCD.Deterministic.Words
