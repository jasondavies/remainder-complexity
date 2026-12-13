module

public import ShortGCD.Deterministic.Stages
public import ShortGCD.Deterministic.Compile

@[expose] public section

/-! # Doubling the time horizon

Begin at height zero. After an unsuccessful stage, increment the
height and double the power of two. There is no input for the rate,
the first productive stage, or the search bounds.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe

namespace Job

def raiseHeight (w : Job) : Job := ⟨w.a,w.b,w.h+1⟩

theorem grow : Computed view size (view.pull raiseHeight) := by
  have h := width.times 2
  let A := Encoding.unary (fun w => 2*size w)
  have l : Count (A.pair view) (fun w => 2*w.size) :=
    (Count.unary (fun w => 2*size w)).comp (.left A view)
  have r := Maps.right A view
  have a : Maps (A.pair view) Euclidean.pair pair := operands.comp r
  have b : Count (A.pair view) (fun w => w.h+1) := height.inc.comp r
  have c : Count (A.pair view) (fun w => w.raiseHeight.size) :=
    l.congr (fun w => (pow_succ' _ _).symm)
  exact h.retain.yields (supply (u:=raiseHeight) a b c)

end Job

structure Race where
  job : Job
  out : ℕ

namespace Race

variable (s : Stages)

def view := (Job.view.pull job).pair (.natural out)
def cost (z : Race) := z.job.size
def stop (z : Race) := z.out ≠ 0
def step (z : Race) : Race := ⟨z.job.raiseHeight,s.result z.job⟩
def body (z : Race) (n : ℕ) (y : Race) := n = z.cost ∧ step s z = y

theorem exit_value : Natural view out := (Natural.input _).comp (.right _ _)

theorem move : Computed view cost (view.pull (step s)) := by
  have h := (Job.grow.pull job).before (A:=view) (Maps.left _ _)
  have g := (s.computed.pull job).before (A:=view) (Maps.left _ _)
  let B := (Job.view.pull Job.raiseHeight).pull job
  let C := (Encoding.natural s.result).pull job
  have hu : Maps B Job.view (fun z : Race => z.job.raiseHeight) := Maps.pull _ _
  have hv : Natural C (fun z : Race => s.result z.job) := (Natural.input s.result).pull job
  exact (h.pair g).yields (Maps.both (Maps.unpull (hu.comp (.left B C)))
    (.natural (hv.comp (.right B C))))

theorem loop : Implements view view (Until stop (body s)) := by
  have h : Implements view view (body s) :=
    Implements.after (move s) (Maps.pull _ _) (fun x _ _ e => ⟨x,⟨e.1.ge,rfl⟩,e.2⟩)
  exact h.loop (Natural.eq_zero exit_value).not

def start (a b h : ℕ) : Race := ⟨⟨a,b,h⟩,0⟩

theorem reaches (a b H : ℕ) (hp : 0 < a)
    (h : s.result ⟨a,b,H⟩ = a.gcd b) (j : ℕ) (hj : j ≤ H) :
    ∃ n y, Until stop (body s) (start a b j) n y ∧
      n+2*2^j ≤ 4*2^H ∧ y.out = a.gcd b := by
  have hg := Nat.gcd_pos_of_pos_left b hp
  have hl : ¬(start a b j).stop := not_not.mpr rfl
  by_cases hz : s.result ⟨a,b,j⟩ = 0
  · have hk : j+1 ≤ H := by
      rcases hj.lt_or_eq with he|he
      · exact he
      · rw [he,h] at hz
        exact (hg.ne' hz).elim
    obtain ⟨n,y,hu,ht,he⟩ := reaches a b H hp h (j+1) hk
    have hm : step s (start a b j) = start a b (j+1) := by
      change Race.mk _ (s.result ⟨a,b,j⟩) = _
      rw [hz]
      rfl
    refine ⟨2^j+1+n,y,.more hl ⟨rfl,hm⟩ hu,?_,he⟩
    rw [pow_succ] at ht
    have hpos : 0 < 2^j := by positivity
    omega
  · have he : s.result ⟨a,b,j⟩ = a.gcd b := (s.valid _).resolve_left hz
    have hu : 2^j ≤ 2^H := Nat.pow_le_pow_right (by decide) hj
    have hpos : 0 < 2^j := by positivity
    exact ⟨2^j+1+0,step s (start a b j),.more hl ⟨rfl,rfl⟩ (.stop hz),by omega,he⟩
termination_by H-j

/-- One preliminary division makes the size bound depend only on the
smaller reduced input. -/
def initial (x : ℕ × ℕ) := start x.2 (x.1%x.2) 0

theorem entry : Maps operands view initial := by
  have h : Maps operands Job.view (fun x => (initial x).job) :=
    Job.supply (Euclidean.maps_pair right_operand (Natural.mod left_operand right_operand))
      (.const _ 0) (.const _ 1)
  exact Maps.both (Maps.unpull h) (.natural (.zero _))

def solves (x : ℕ × ℕ) (n g : ℕ) :=
  0 < x.2 ∧ Nat.gcd x.1 x.2 = g ∧
  ∃ H, 2^H ≤ n ∧ s.result ⟨x.2,x.1%x.2,H⟩ = g

theorem algorithm : Implements operands answer (solves s) := by
  have h := (loop s).before (Q:=fun x n y => Until stop (body s) (initial x) n y)
    entry (fun _ _ _ e => e)
  have hu : Implements operands answer (fun x n g =>
      ∃ y, Until stop (body s) (initial x) n y ∧ y.out = g) :=
    h.after (Maps.natural (n:=id) (f:=out) exit_value) (fun _ _ _ e => e)
  apply hu.rescale 4
  rintro ⟨a,b⟩ n _ ⟨hb,rfl,H,hl,he⟩
  have he' : s.result ⟨b,a%b,H⟩ = b.gcd (a%b) := by
    rw [Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm]
    exact he
  obtain ⟨k,y,hy,hk,ho⟩ := reaches s _ _ _ hb he' 0 (Nat.zero_le _)
  rw [Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm] at ho
  exact ⟨k,by omega,y,hy,ho⟩

end Race
end ShortGCD.Deterministic
