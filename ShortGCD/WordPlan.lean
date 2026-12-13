module

public import ShortGCD.WordRenew

@[expose] public section

/-! # One fixed width for the renewable block

The state includes the unshifted first unit. Before the first step it
consists entirely of a bounded number of positive forms. All numerical
parameters are external to the register program.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Seed Reader

structure Plan (M : Device) (A : Archive) (D k n p : ℕ) : Prop where
  kit : Kit M A k (opening n) (middle n)
  fast : Fast M D
  pow : D^(8*n) = M.B
  pos : 0 < n
  even : 2 ∣ M.B
  head : 64*center k (opening n) ≤ M.B^128
  space : M.B^127 ≤ k
  spare : 2*Forms.limit M.B (opening n) ≤ k
  gain : 2^(p*expense n+1) ≤ M.B^64

def live (M : Device) (A : Archive) (k n : ℕ) (x y : ℝ) :=
  state (M.atScale (k*x)) A (opening n) x y

def ready (M : Device) (A : Archive) (k n : ℕ) (x : ℝ) (S : Finset ℝ) :=
  ∃ y : ℝ, Units y x ∧ y < x ∧ S = live M A k n x y

def magnitude (B : ℕ) := B^156 + B^156*B^2 + 1

variable {M : Device} {A : Archive} {D i j k n p : ℕ} {x y z : ℝ}

theorem Kit.atScale (P : Kit M A k i j) (hz : 0 < z) :
    Kit (M.atScale z) A k i j :=
  ⟨P.cfg.atScale hz,P.bound,P.main,P.later,P.read,P.loaded⟩

theorem Fast.atScale (P : Fast M D) (z : ℝ) : Fast (M.atScale z) D :=
  ⟨P.large,P.room,P.consts,P.cap,P.good⟩

namespace Plan

variable (P : Plan M A D k n p)
include P

theorem initial_size : #(live M A k n x y) ≤ fullWidth := by
  have h : #(pending (M.atScale (k*x)) A (opening n) x) ≤ 2^85 :=
    pending_size P.kit.bound
  have hw := spare_width
  exact (cons_card h).trans (by unfold fullWidth; omega)

theorem initial_forms (hx : 0 < x) (hz : z ∈ live M A k n x y) :
    ∃ a b : ℕ, a ≤ magnitude M.B ∧ b ≤ magnitude M.B ∧ 0 < a+b ∧ z = (a:ℝ)*x+b*y := by
  let i := opening n
  let N := M.atScale (k*x)
  have hk := P.kit.main.pos
  have cfg : Config N A := P.kit.cfg.atScale (by positivity)
  have hh : high N i = (center k i:ℝ)*x := center_eq k i x
  have hc : center k i ∈ Seed.list A M.B k i := mem_insert_self ..
  have ⟨h₁,h₂⟩ := P.kit.main.fits P.kit.cfg rfl hc
  have hmag : M.B^156+1 ≤ magnitude M.B := by unfold magnitude; omega
  have hu : 1 ≤ magnitude M.B := by omega
  change z ∈ insert (high N i+y) (insert x (insert (high N i+x) (shelf N A i))) at hz
  simp only [mem_insert,hh] at hz
  rcases hz with rfl|rfl|rfl|hz
  · exact ⟨center k i,1,by omega,hu,by omega,by simp⟩
  · exact ⟨1,0,hu,by omega,by decide,by simp⟩
  · exact ⟨center k i+1,0,by omega,by omega,by omega,by push_cast; ring⟩
  · rcases P.kit.main.of_shelf cfg rfl (x:=x) rfl hz with ⟨a,ha,rfl⟩|⟨a,ha,e,he,rfl⟩
    · have := P.kit.main.fits P.kit.cfg rfl ha
      exact ⟨a,0,by omega,by omega,by omega,by simp⟩
    · have hfit := P.kit.cfg.consts e he
      simp only [Device.Fits,Nat.abs_cast] at hfit
      have he' : e ≤ M.B^2 := by exact_mod_cast hfit
      have h₃ := Nat.mul_le_mul (P.kit.main.fits P.kit.cfg rfl ha).2 he'
      exact ⟨center k i+a*e,0,by unfold magnitude; omega,by omega,by omega,by push_cast; ring⟩


theorem block : Block fullWidth p := by
  refine ⟨magnitude M.B,expense n,ready M A k n,?_,?_⟩
  · intro y x hyx hlt
    refine ⟨live M A k n x y,?_,⟨y,hyx,hlt,rfl⟩⟩
    exact ⟨_,P.initial_size,fun _ h => P.initial_forms hyx.1 h,
      0,.drop (Subset.refl _)⟩
  · rintro x _ ⟨y,⟨hx,hy,hir⟩,hlt,rfl⟩
    have hk := P.kit.main.pos
    have ha : Active (M.atScale (k*x)) A k (opening n) (middle n) x y :=
      ⟨P.kit.atScale (by positivity),rfl,hx,hy,hlt,hir,P.space,P.spare⟩
    obtain ⟨w,z,hw,hz,hl,hi,_,_,hs,hp⟩ :=
      ha.transition (P.fast.atScale _) P.pow P.pos P.even P.head
    refine ⟨hx,by simp [live,state,pending],w,live M A k n w z,hp,⟨z,⟨hw,hz,hi⟩,hl,rfl⟩,?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast P.gain : (2:ℝ)^(p*expense n+1) ≤
      (M.B:ℝ)^64) hw.le).trans hs.le

end Plan

end ShortGCD.FixedRegister.Pulses
