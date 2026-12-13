module

public import ShortGCD.WordAccess

@[expose] public section

/-! # Rebuilding the full supply from two live displacements

An old parameter word e is copied by first making the raw multiple
e w. Horner's rule then applies just the common quantum coefficient
to this displacement. The list of required coefficient digits therefore
does not depend on the size of the alphabet being copied.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Seed Forms

def Device.atScale (M : Device) (Z : ℝ) : Device := { M with Z := Z }

variable {A : Archive} {k i j a b : ℕ} {M : Device} {x w : ℝ}

theorem Config.atScale (H : Config M A) {z : ℝ} (hz : 0 < z) :
    Config (M.atScale z) A :=
  ⟨H.stores,H.sized,H.large,hz,H.consts,H.one⟩

def batch (M : Device) (A : Archive) (k i : ℕ) (x w : ℝ) :=
  shelf (M.atScale (k*w)) A i ∪ shelf (M.atScale ((M.B^128:ℕ)*w)) A i ∪
    Forms.set M.B k i x w

structure Refresh (M : Device) (A : Archive) (k i j : ℕ) (x w : ℝ) : Prop where
  kit : Kit M A k i j
  scale : M.Z = k*x
  pos : 0 < x
  next : 0 < w
  shrink : (M.B:ℝ)^64*w < x
  space : M.B^127 ≤ k
  spare : 2*limit M.B i ≤ k

theorem small_scale (hb : 2^128 ≤ M.B) (hk : M.B^127 ≤ k) (hz : M.Z = k*x)
    (hx : 0 < x) : Small M x := by
  have hB : 2 ≤ M.B := le_trans (by decide) hb
  have ht : 2*M.B^16 ≤ k := calc
    _ ≤ M.B*M.B^16 := Nat.mul_le_mul_right _ hB
    _ = M.B^17 := by ring
    _ ≤ M.B^127 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := hk
  unfold Small
  rw [abs_of_pos hx,hz]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hx.le

theorem scale_room (hb : 2^128 ≤ M.B) (hk : M.B^127 ≤ k) (hz : M.Z = k*x)
    (hx : 0 < x) : x ≤ M.Z := by
  have hpos : 0 < k := lt_of_lt_of_le (pow_pos (by omega) _) hk
  rw [hz]
  exact le_mul_of_one_le_left hx.le (by exact_mod_cast hpos)

namespace Refresh
variable (P : Refresh M A k i j x w)
include P

theorem large : (2:ℝ)^128 ≤ M.B := by exact_mod_cast P.kit.cfg.large

theorem one : (1:ℝ) ≤ M.B := by linarith [P.large]

theorem smallX : Small M x := small_scale P.kit.cfg.large P.space P.scale P.pos

theorem balance : 2*(M.B:ℝ)^158*w ≤ M.Z := by
  have hp := P.next
  have h₁ : 2*(M.B:ℝ)^94 ≤ k := by
    calc
      _ ≤ (M.B:ℝ)*(M.B:ℝ)^94 := by gcongr; linarith [P.large]
      _ = (M.B:ℝ)^95 := by ring
      _ ≤ (M.B:ℝ)^127 := pow_le_pow_right₀ P.one (by decide)
      _ ≤ _ := by exact_mod_cast P.space
  calc
    _ = (2*(M.B:ℝ)^94)*((M.B:ℝ)^64*w) := by ring
    _ ≤ (k:ℝ)*x := mul_le_mul h₁ P.shrink.le (by positivity) (by positivity)
    _ = _ := P.scale.symm

theorem light (ha : a ≤ M.B^2) : Small M (a*w) := by
  have hp := P.next
  have ha' : (a:ℝ) ≤ (M.B:ℝ)^2 := by exact_mod_cast ha
  unfold Small
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2*(M.B:ℝ)^16*(M.B^2*w) := by gcongr
    _ = 2*(M.B:ℝ)^18*w := by ring
    _ ≤ 2*(M.B:ℝ)^158*w := by gcongr; exact P.one; decide
    _ ≤ _ := P.balance

theorem smallW : Small M w := by
  simpa using P.light (a:=1) (Nat.one_le_pow _ _ P.kit.cfg.sized.pos)


theorem half (ha : a ≤ M.B^158) : (a:ℝ)*w ≤ M.Z/2 := by
  have hp := P.next
  have h : (a:ℝ) ≤ (M.B:ℝ)^158 := by exact_mod_cast ha
  linarith [mul_le_mul_of_nonneg_right h hp.le, P.balance]

theorem writeX (ha : a ∈ alphas M.B i) :
    (a:ℝ)*x ≤ M.Z/2 ∧ M.Reach {raw x,raw w} 321 (raw (a*x)) := by
  have hx := P.pos
  have hh : 2*(a:ℝ) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (alpha_le P.kit.cfg.sized.pos ha)).trans P.spare
  have h : (a:ℝ)*x ≤ M.Z/2 := by
    rw [P.scale]
    linarith [mul_le_mul_of_nonneg_right hh hx.le]
  exact ⟨h, (Device.Reach.mem (d:=0) (show raw x ∈ ({raw x,raw w} : Finset Item) by simp)).horner
    P.kit.cfg.sized.pos P.smallX (P.kit.alpha ha)
    (by rw [abs_of_nonneg (by positivity)]; linarith [P.kit.cfg.pos])⟩

theorem writeW (hl : Loaded M 160 b) (hb : b ≤ M.B^156) :
    (b:ℝ)*w ≤ M.Z/2 ∧ M.Reach {raw x,raw w} 321 (raw (b*w)) := by
  have hp := P.next
  have h := P.half (hb.trans (Nat.pow_le_pow_right P.kit.cfg.sized.pos (by decide)))
  exact ⟨h,(Device.Reach.mem (d:=0) (show raw w ∈ ({raw x,raw w} : Finset Item) by simp)).horner
    P.kit.cfg.sized.pos P.smallW hl
    (by rw [abs_of_nonneg (by positivity)]; linarith [P.kit.cfg.pos])⟩

theorem write_parameter (ha : a ∈ M.consts) (hl : Loaded M 160 b) (hb : b ≤ M.B^156) :
    (b:ℝ)*(a*w) ≤ M.Z/2 ∧ M.Reach {raw x,raw w} 322 (raw (b*(a*w))) := by
  have hw := P.next
  have hpos := P.kit.cfg.pos
  have h := P.kit.cfg.consts a ha
  simp only [Device.Fits,Nat.abs_cast] at h
  have h' : a ≤ M.B^2 := by exact_mod_cast h
  have h₁ := P.half (h'.trans (Nat.pow_le_pow_right P.kit.cfg.sized.pos (by decide)))
  have h₂ := P.half (a:=b*a) ((Nat.mul_le_mul hb h').trans (by rw [← pow_add]))
  rw [Nat.cast_mul,mul_assoc] at h₂
  have h₃ : M.Reach {raw x,raw w} 1 (raw (a*w)) :=
    (Device.Reach.const ha).mulR (.mem (by simp)) P.smallW
      (by rw [abs_of_nonneg (by positivity)]; linarith)
  exact ⟨h₂,h₃.horner P.kit.cfg.sized.pos (P.light h') hl
    (by rw [abs_of_nonneg (by positivity)]; linarith)⟩


theorem rewrite_shelf {K : ℕ} (hs : Well A M.B K i)
    (load : ∀ n ∈ Seed.list A M.B K i, Loaded M 160 n) {z : ℝ}
    (hz : z ∈ shelf (M.atScale (K*w)) A i) :
    M.Reach {raw x,raw w} 330 (raw z) := by
  have hp := P.next
  have hK := hs.pos
  have ha := P.kit.cfg.atScale (by positivity : 0 < (K:ℝ)*w)
  rcases hs.of_shelf ha rfl (x:=w) rfl hz with ⟨a,ha,rfl⟩|⟨a,ha,e,he,rfl⟩
  · exact (P.writeW (load a ha) (hs.fits P.kit.cfg rfl ha).2).2.depth (by decide)
  have hh : center K i ∈ Seed.list A M.B K i := mem_insert_self ..
  obtain ⟨h₁,h₂⟩ := P.writeW (load _ hh) (hs.fits P.kit.cfg rfl hh).2
  obtain ⟨h₃,h₄⟩ := P.write_parameter (a:=e) he (load _ ha) (hs.fits P.kit.cfg rfl ha).2
  exact ((h₂.depth (by decide)).addR h₄ (by
    rw [abs_of_nonneg (by positivity)]; linarith)).depth (by decide)

theorem rewrite_set {z : ℝ} (hz : z ∈ Forms.set M.B k i x w) :
    M.Reach {raw x,raw w} 330 (raw z) := by
  have hp := P.next
  have hx := P.pos
  simp only [Forms.set,mem_biUnion,mem_image] at hz
  obtain ⟨a,ha,b,hb,rfl⟩ := hz
  have hs := beta_le P.kit.cfg.large P.kit.main.length P.kit.main.head hb
  obtain ⟨h₁,h₂⟩ := P.writeX ha
  obtain ⟨h₃,h₄⟩ := P.writeW (P.kit.beta hb) hs
  exact (h₂.addR h₄ (by rw [abs_of_nonneg (by positivity)]; linarith)).depth (by decide)

theorem size : #(batch M A k i x w) ≤ 2^90 := by
  have h₁ := shelf_card (i:=i) (M:=M.atScale (k*w)) (A:=A) (c:=2^80) P.kit.bound
  have h₂ := shelf_card (i:=i) (M:=M.atScale ((M.B^128:ℕ)*w)) (A:=A) (c:=2^80) P.kit.bound
  have h := (card_union_le ..).trans (Nat.add_le_add h₁ h₂)
  exact (card_union_le ..).trans ((Nat.add_le_add h set_card).trans (by decide))

set_option exponentiation.threshold 512 in
theorem refresh :
    M.Flow (2^450) {raw x,raw w} 330 ((batch M A k i x w).image raw) := by
  refine Device.bulk ?_ ?_
  · exact (Nat.mul_le_mul_right _ (card_image_le.trans P.size)).trans (by decide)
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · exact P.rewrite_shelf P.kit.main (fun _ h => P.kit.first h) hv
      · exact P.rewrite_shelf P.kit.read (fun _ h => P.kit.reader h) hv
    · exact P.rewrite_set hv

private theorem shelf_pos {K : ℕ} (hs : Well A M.B K i) {z : ℝ}
    (hz : z ∈ shelf (M.atScale (K*w)) A i) : 0 ≤ z := by
  have hp := P.next
  have hK := hs.pos
  have ha := P.kit.cfg.atScale (by positivity : 0 < (K:ℝ)*w)
  rcases hs.of_shelf ha rfl (x:=w) rfl hz with ⟨a,_,rfl⟩|⟨a,_,e,_,rfl⟩ <;> positivity

theorem nonnegative {z : ℝ} (hz : z ∈ batch M A k i x w) : 0 ≤ z := by
  rcases mem_union.mp hz with h|h
  · rcases mem_union.mp h with h|h
    · exact P.shelf_pos P.kit.main h
    · exact P.shelf_pos P.kit.read h
  · simp only [Forms.set,mem_biUnion,mem_image] at h
    obtain ⟨a,_,b,_,rfl⟩ := h
    have hx := P.pos
    have hp := P.next
    positivity

end Refresh

end ShortGCD.FixedRegister.Pulses
