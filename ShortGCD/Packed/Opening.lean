module

public import ShortGCD.Packed.Block
public import ShortGCD.Packed.Install

@[expose] public section

/-! # The complete opening list as integer forms -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

open Acceleration.Packet

variable {M : Device} {A : Archive} {L : Menu} {p : Schedule} {q : Pair}
    {B W a b e : ℕ} {z : ℝ}

def installed (M : Device) (A : Archive) (L : Menu) (p : Schedule) (q : Pair) :=
  initial (M.atScale (p.k*(q.x:ℝ))) A L p.total q.x q.y

def installCount (L : Menu) := 2^86+#L.items*2

private lemma coeff_size (hb : 2^128 ≤ B) (hw : B = 2^W)
    (h : a ≤ B^156+B^156*B^2+1) : 64*a < 2^(160*W) := by
  have hp : 0 < B := by omega
  have h₁ := Nat.pow_le_pow_right hp (by decide : 156 ≤ 158)
  have h₂ : B^156*B^2 = B^158 := by rw [←pow_add]
  have h₃ : 256*B^158 ≤ B^160 := calc
    _ ≤ B^2*B^158 := Nat.mul_le_mul_right _ ((le_trans (by decide : 256 ≤ 2^128) hb).trans
      (by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 2 by decide)))
    _ = _ := by rw [←pow_add]
  have h₄ : B ≤ B^158 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 158)
  rw [mul_comm 160,pow_mul,←hw]
  omega

namespace Setup
variable (P : Setup M A L p)
include P

theorem install_count (q : Pair) : #(installed M A L p q) ≤ installCount L := by
  let N := M.atScale (p.k*(q.x:ℝ))
  have h : #(pending N A (index p.total) q.x) ≤ 2^85 := pending_size P.kit.bound
  exact (card_union_le ..).trans (Nat.add_le_add
    ((cons_card h).trans (by decide)) (stock_card ..))

theorem pure_form (ha : a ≤ M.B^156+M.B^156*M.B^2+1) :
    Printing.Form q (160*p.W) ((a:ℝ)*q.x) :=
  ⟨a,coeff_size P.read.large P.base ha,.inl rfl⟩

theorem sum_form (ha : a ≤ M.B^156) (hb : b ≤ M.B^156) (he : e ≤ M.B^2) :
    Printing.Form q (160*p.W) ((a:ℝ)*q.x+b*(e*q.x)) := by
  rw [←mul_assoc,←Nat.cast_mul b e,←add_mul,←Nat.cast_add]
  exact P.pure_form ((Nat.add_le_add ha (Nat.mul_le_mul hb he)).trans (Nat.le_succ _))

theorem install_form (hz : z ∈ installed M A L p q) : Printing.Form q (160*p.W) z := by
  let i := index p.total
  let N := M.atScale (p.k*(q.x:ℝ))
  have K := P.kit
  have hk := K.main.pos
  have hx := q.pos
  have hb := P.read.pos
  have cfg : Config N A := K.cfg.atScale (by positivity)
  have hh : Reader.high N i = (Seed.center p.k i:ℝ)*q.x := Seed.center_eq p.k i q.x
  have hc : Seed.center p.k i ∈ Seed.list A M.B p.k i := mem_insert_self ..
  obtain ⟨h₁,h₂⟩ := K.main.fits K.cfg rfl hc
  rcases mem_union.mp hz with hz|hz
  · change z ∈ insert (Reader.high N i+q.y)
      (insert (q.x:ℝ) (insert (Reader.high N i+q.x) (shelf N A i))) at hz
    simp only [mem_insert,hh] at hz
    rcases hz with rfl|rfl|rfl|hz
    · exact ⟨Seed.center p.k i,coeff_size P.read.large P.base (by omega),
        .inr ⟨h₁,rfl⟩⟩
    · simpa using P.pure_form (q:=q) (a:=1) (by omega)
    · rw [←add_one_mul,←Nat.cast_one,←Nat.cast_add]
      exact P.pure_form (by omega)
    · rcases K.main.of_shelf cfg rfl (x:=q.x) rfl hz with ⟨a,ha,rfl⟩|⟨a,ha,e,he,rfl⟩
      · have h := (K.main.fits K.cfg rfl ha).2
        exact P.pure_form (by omega)
      have h := K.cfg.consts e he
      simp only [Device.Fits,Nat.abs_cast] at h
      exact P.sum_form h₂ (K.main.fits K.cfg rfl ha).2 (by exact_mod_cast h)
  · obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
    have h₃ : L.phase*p.k ≤ M.B^156 := by
      have hδ : L.phase ≤ M.B^2 := P.refill.limit.trans
        (by rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) P.read.large))
      exact (Nat.mul_le_mul hδ K.main.head).trans
        (by rw [←pow_add]; exact Nat.pow_le_pow_right hb (by decide))
    have h₄ : unitCoeff M.B p.k ≤ M.B^156 :=
      ((Nat.div_le_self ..).trans K.main.head).trans (Nat.pow_le_pow_right hb (by decide))
    change z ∈ ({L.phase*(p.k*(q.x:ℝ)),L.phase*(p.k*(q.x:ℝ))+a*quantum N} : Finset ℝ) at hz
    rw [←mul_assoc,←Nat.cast_mul] at hz
    rcases mem_insert.mp hz with rfl|hz
    · exact P.pure_form (by omega)
    obtain rfl := mem_singleton.mp hz
    unfold N
    rw [quantum_at hb K.main.pulse,mul_left_comm (a:ℝ)]
    exact P.sum_form h₃ h₄ (P.equip.words _ ha)

end Setup

end ShortGCD.Packed
