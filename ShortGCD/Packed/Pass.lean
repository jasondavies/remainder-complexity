module

public import ShortGCD.Packed.Companion
public import ShortGCD.Packed.Trim

@[expose] public section

/-! # One block up to a small multiple of the gcd -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {p : Schedule}
    {x y i w l : ℕ}

def passCost (p : Schedule) (L : Menu) (l : ℕ) :=
  perTick*330+(perTick*p.n+(changeCost L+1+l))

def shorter (M : Device) (A : Archive) (L : Menu) (p : Schedule) (x g l : ℕ) :=
  ∀ w b : ℕ, 0 < w → b < w → M.B^64*w < x → g ∣ w.gcd b →
    Route (initial (M.atScale (p.k*(w:ℝ))) A L p.total w b) l {↑(w.gcd b)}

private lemma terminal_size {T H g : ℕ} (ht : T ≤ 2^H) :
    (T*2^H)^2*g ≤ 2^(4*H)*g := by
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (2^H*2^H)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ht) _
    _ = 2^(4*H) := by rw [←pow_add,←pow_mul]; congr 1; omega

private lemma budget_terminal (a b c : ℕ) : a+1 ≤ a+(b+1+c) := by omega
private lemma budget_crossing (a b c : ℕ) : a+(b+c) ≤ a+(b+1+c) := by omega

namespace Setup

variable (P : Setup M A L p)
include P

theorem pass (hx : 0 < x) (hy : 0 < y) (hy' : y < x) (hu : x ≤ 2^p.N)
    (hz : M.Z = p.k*(x:ℝ)) (ih : shorter M A L p x (x.gcd y) l) :
    ∃ z, near p.H x y z ∧ Route (initial M A L p.total x y) (passCost p L l) {↑z} := by
  have O : Opening M A p.k (index p.total) (index p.n) x y :=
    ⟨P.kit,hz,by positivity,by positivity,by exact_mod_cast hy',P.space⟩
  obtain ⟨hs,hf⟩ := O.first (U:=p.U) P.equip P.timed
  have R := P.room hx hz
  obtain ⟨w,i,t,⟨hw,hd,hstop⟩,ht,hr⟩ := P.ops.reduction R hy'.le P.base
  have hh : t+(2*p.H+2)+330 ≤ p.n := by
    apply Nat.le_of_mul_le_mul_right _ P.ops.rate
    rw [add_assoc,add_mul]
    exact (Nat.add_le_add_right ht _).trans P.ticks
  have E := P.equip.short (by unfold Schedule.total; omega : 0+p.n ≤ p.total)
  rcases hstop with hsmall|hcross
  · refine ⟨w,⟨hw,hd,hsmall.trans (terminal_size P.modulus)⟩,hf.trans ?_⟩
    have h := hr.pad (row_card.trans (by decide)) (by omega : t ≤ p.n)
    obtain ⟨hv,h₁⟩ := h.run E hs
    rw [zero_add] at h₁
    have h₂ := unload (L:=L) (n:=0) P.kit.cfg hv
      (show raw w ∈ row p.U x y w i by simp [row,signals]) (by positivity)
    exact (h₁.trans h₂).cost (budget_terminal ..)
  have hw' := (Nat.le_mul_of_pos_left w (pow_pos P.read.pos 64)).trans hcross.le
  obtain ⟨a,ha,hnear⟩ := mix_near hw (hw'.trans hu) P.size
    (Nat.gcd_pos_of_pos_left _ hx) hd P.height P.input
  let c := x+a*y
  refine ⟨w.gcd (c%w),hnear,hf.trans ?_⟩
  have hc : 0 < c := by unfold c; positivity
  have h := hr.trans (P.mix R hy'.le ha)
  have h' := h.pad ((cons_card pair_size).trans (by decide))
    (by omega : t+(2*p.H+2) ≤ p.n-330)
  have he : 330+(p.n-330) = p.n := by omega
  have E' := P.equip.short (by rw [he]; unfold Schedule.total; omega : 330+(p.n-330) ≤ p.total)
  obtain ⟨hv,h₁⟩ := h'.run E' hs
  rw [he] at h₁
  have h₂ := P.change hz hx hw hcross hc (companion_size hy'.le ha) hv
  have h₃ := ih w (c%w) hw (Nat.mod_lt _ hw) hcross hnear.2.1
  exact ((h₁.cost (Nat.mul_le_mul_left _ (Nat.sub_le p.n 330))).trans (h₂.trans h₃)).cost
    (budget_crossing ..)

end Setup

end ShortGCD.Packed
