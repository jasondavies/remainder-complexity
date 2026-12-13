module

public import ShortGCD.Acceleration.Sampling

@[expose] public section

/-! # The signed rows of consecutive Euclidean pairs

The map `restore e j` rewrites a row on the pair at index `j` on the
initial pair. It acts on the actual coefficients, including when the
input pair satisfies a short integer relation.
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}


/-- Evaluate the integer linear combination on a given pair. -/
def value (a b : ℕ) (u : ℤ × ℤ) : ℤ := u.1*a + u.2*b

def det (u v : ℤ × ℤ) : ℤ := u.1*v.2 - u.2*v.1

def submul (u v : ℤ × ℤ) (q : ℕ) : ℤ × ℤ := (u.1-q*v.1,u.2-q*v.2)

def small (u : ℤ × ℤ) (H : ℕ) : Prop := u.1.natAbs ≤ H ∧ u.2.natAbs ≤ H

def back (q : ℕ) (u : ℤ × ℤ) : ℤ × ℤ := (u.2,u.1-q*u.2)

def restore (e : ℕ → ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, u => u
  | j+1, u => restore e j (back (digit e j) u)

def entry (e : ℕ → ℕ) (j : ℕ) := restore e j (1,0)

theorem restore_add (e : ℕ → ℕ) (j i : ℕ) (u : ℤ × ℤ) :
    restore e (j+i) u = restore e j (restore (Window.shift e j) i u) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,restore,restore,ih]
    simp only [digit,Window.shift,Nat.add_assoc]

theorem restore_submul (e : ℕ → ℕ) (j : ℕ) (u v : ℤ × ℤ) (q : ℕ) :
    restore e j (submul u v q) = submul (restore e j u) (restore e j v) q := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih =>
    rw [restore,restore,restore,← ih]
    congr 1
    ext <;> simp only [back,submul]
    ring

theorem restore_det (e : ℕ → ℕ) (j : ℕ) (u v : ℤ × ℤ) :
    det (restore e j u) (restore e j v) = (-1:ℤ)^j * det u v := by
  induction j generalizing u v with
  | zero => simp [restore]
  | succ j ih =>
    rw [restore,restore,ih,pow_succ]
    unfold det back
    dsimp
    ring

theorem entry_step (e : ℕ → ℕ) (i : ℕ) :
    entry e (i+2) = submul (entry e i) (entry e (i+1)) (digit e i) := by
  unfold entry
  rw [restore,restore,restore,← restore_submul]
  congr 1

theorem value_submul (a b : ℕ) (u v : ℤ × ℤ) (q : ℕ) :
    value a b (submul u v q) = value a b u - q*value a b v := by
  simp only [value,submul]
  ring

theorem entry_value (s : Segment e N) (hi : i ≤ N) :
    value (e 0) (e 1) (entry e i) = e i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [value,entry,restore]
  | one => simp [value,entry,restore,back]
  | more i ih ih' =>
    have he : (e (i+2):ℤ) + (digit e i : ℤ)*e (i+1) = e i := by
      exact_mod_cast (by rw [s.step i hi,mul_comm, digit, Nat.mod_add_div] :
        e (i+2) + digit e i * e (i+1) = e i)
    rw [entry_step,value_submul,ih (by omega),ih' (by omega)]
    omega

theorem small.mono (h : small u H) (hh : H ≤ q) : small u q :=
  ⟨h.1.trans hh,h.2.trans hh⟩

theorem small.submul (hu : small u H) (hv : small v H) (hq : q ≤ t) :
    small (submul u v q) ((t+1)*H) := by
  have step {x y : ℤ} (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
      (x-q*y).natAbs ≤ (t+1)*H := by
    apply le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_natCast,add_mul,one_mul,add_comm (t*H)]
    exact Nat.add_le_add hx (Nat.mul_le_mul hq hy)
  exact ⟨step hu.1 hv.1,step hu.2 hv.2⟩

theorem entry_pair (s : Segment e N) (hj : j+1 ≤ N) :
    ∃ H, H * e j ≤ 2^j * e 0 ∧ small (entry e j) H ∧ small (entry e (j+1)) H := by
  induction j with
  | zero => exact ⟨1,by simp,by simp [small,entry,restore],by simp [small,entry,restore,back]⟩
  | succ j ih =>
    obtain ⟨H,hH,hl,hr⟩ := ih (by omega)
    let q := digit e j
    have h₁ : (q+1)*e (j+1) ≤ 2*e j := by
      have hq : q*e (j+1) ≤ e j := Nat.div_mul_le_self ..
      have := s.desc j (by omega)
      rw [Nat.succ_mul]
      omega
    refine ⟨(q+1)*H,?_,hr.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),?_⟩
    · rw [mul_comm (q+1),mul_assoc,pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left H h₁).trans
        (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 hH)
    · rw [entry_step]
      exact hl.submul hr le_rfl

theorem entry_small (s : Segment e N) (hi : i ≤ j) (hj : j ≤ N)
    (ht : e 0 ≤ 2^t * e j) :
    small (entry e i) (2^(j+t)) := by
  cases i with
  | zero =>
    apply small.mono _ (Nat.one_le_pow _ 2 (by omega))
    simp [small,entry,restore]
  | succ i =>
    obtain ⟨H,hm,-,hh⟩ := entry_pair s (j:=i) (by omega)
    apply hh.mono
    apply Nat.le_of_mul_le_mul_right _ (s.pos _ hj)
    rw [pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left H (s.mono (by omega) hj)).trans
      (hm.trans (Nat.mul_le_mul (exp_le (by omega)) ht))

end ShortGCD.Acceleration.Formal
