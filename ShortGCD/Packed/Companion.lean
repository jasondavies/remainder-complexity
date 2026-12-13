module

public import ShortGCD.Packed.Schedule

@[expose] public section

/-! # Using a companion at a change of scale

With the original operands still present one can choose a companion
c = x + a y with a < N. Constructing the bits of a is charged.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {p : Schedule}
    {x y a w c i n : ℕ}

def transfer (x w c : ℕ) := insert (raw c) (pairValues x w)

def changeCost (L : Menu) :=
  2^90*refillCost+readerCost+#L.items*2*refillCost

def near (H x y z : ℕ) :=
  0 < z ∧ x.gcd y ∣ z ∧ z ≤ 2^(4*H)*x.gcd y

theorem companion_size (hy : y ≤ x) (ha : a < n) : x+a*y ≤ n*x := by
  calc
    x+a*y ≤ x+a*x := Nat.add_le_add_left (Nat.mul_le_mul_left a hy) _
    _ = (a+1)*x := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem mix_near (hw : 0 < w) (hw' : w ≤ 2^n) (hn : 0 < n)
    (hg : 0 < x.gcd y) (hd : x.gcd y ∣ w) {H : ℕ} (hh : 0 < H) (hs : n ≤ 2^H) :
    ∃ a < n, near H x y (w.gcd ((x+a*y)%w)) := by
  obtain ⟨a,ha,hl⟩ := mixture hw hw' hn hg hd
  refine ⟨a,ha,?_⟩
  rw [Nat.gcd_comm,←Nat.gcd_rec]
  refine ⟨Nat.gcd_pos_of_pos_left _ hw,Nat.dvd_gcd hd
    (dvd_add (Nat.gcd_dvd_left ..) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) a)),?_⟩
  have he : 2*n ≤ 2^(4*H) := calc
    _ ≤ 2*2^H := Nat.mul_le_mul_left _ hs
    _ = 2^(H+1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_comm (2^(4*H))]
  exact hl.trans (Nat.mul_le_mul_left _ he)

namespace Setup

variable (P : Setup M A L p)
include P

theorem mix (R : Room M p.U x) (hy : y ≤ x) (ha : a < p.N) :
    Layers M L (row p.U x y w i) (2*p.H+2) (transfer x w (x+a*y)) := by
  have hb := ha.le.trans (P.bound.trans (P.word.trans P.read.sq))
  have h₁ : Layers M L (row p.U x y w i) (2*p.H)
      (insert (Item.word a) (row p.U x y w i)) :=
    bits_layers P.ops.zero P.kit.cfg.one
      ((Nat.add_le_add_right row_card 1).trans (by decide)) hb (ha.trans_le P.input)
  refine h₁.trans (Layers.block (by decide) (cons_card pair_size |>.trans (by decide)) ?_)
  intro z hz
  have hx : raw x ∈ row p.U x y w i := by simp [row,sources,signals]
  rcases mem_insert.mp hz with rfl|hz
  · have h₂ : Circuit M L (insert (Item.word a) (row p.U x y w i)) 0 (Item.word a) :=
      .mem (mem_insert_self ..)
    have h₃ := h₂.mulR (.mem (mem_insert_of_mem (by simp [row,sources,signals])))
      (R.tiny hy) (R.times (ha.le.trans P.bound) hy)
    rw [Nat.cast_add,Nat.cast_mul]
    apply Circuit.addR (.mem (mem_insert_of_mem hx)) h₃
    rw [abs_of_nonneg (by positivity),←Nat.cast_mul,←Nat.cast_add]
    exact (show (↑(x+a*y:ℕ):ℝ) ≤ (p.U:ℝ)*x by
      exact_mod_cast (companion_size hy ha).trans (Nat.mul_le_mul_right _ P.bound)).trans R.large
  · apply Circuit.mem
    apply mem_insert_of_mem
    simp only [pairValues,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    · simp [row,signals]

theorem change (hz : M.Z = p.k*(x:ℝ)) (hx : 0 < x) (hw : 0 < w)
    (hl : M.B^64*w < x) (hc : 0 < c) (hc' : c ≤ p.N*x)
    (hs : M.Valid (transfer x w c)) :
    Route (snapshot M A L 330 (transfer x w c)) (changeCost L)
      (initial (M.atScale (p.k*(w:ℝ))) A L p.total w (c%w)) := by
  have Q := P.renew hx hw hc hz hl hc'
  have E := P.equip.short (by unfold Schedule.total; omega : 330 ≤ p.total)
  have h₁ := Q.build (mem_insert_self _ _) (subset_insert ..) E hs le_rfl
  have h₂ := restart P.kit P.read P.timed (by unfold Schedule.total; omega) hc hw P.center
  have h₃ := P.refill.build Q.old (subset_insert ..) E hs le_rfl
  exact (h₁.trans h₂).pair h₃

end Setup

end ShortGCD.Packed
