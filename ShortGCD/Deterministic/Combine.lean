module

public import ShortGCD.Deterministic.Meters

@[expose] public section

/-! # Combining two partial searches

Run one pass of each circuit and check both proposed answers
on every pass. Either search can be arbitrary away from its
promised inputs. The combined circuit succeeds on the union.
-/

namespace ShortGCD.Deterministic

variable {I J : Type} {a b g n z : ℕ}

lemma Form.scale (s : I → ℕ) (hg : 0 < g) (f : Form I) :
    f.eval (fun i => g*s i) = g*f.eval s := by
  induction f with
  | get => rfl
  | mod a b ih ik => rw [eval,eval,ih,ik,Nat.mul_mod_mul_left]
  | mux t a b ht ha hb =>
    rw [eval,eval,ht,ha,hb]
    simp [hg.ne',mul_ite]

namespace Cycle

variable {P : Cycle I} {Q : Cycle J} {u : I → ℕ} {v : J → ℕ}

theorem Finishes.scale (hg : 0 < g) (h : P.Finishes u n z) :
    P.Finishes (fun i => g*u i) n (g*z) := by
  induction h with
  | stop h he => exact .stop (by rw [Form.scale _ hg,h,mul_zero]) (by rw [Form.scale _ hg,he])
  | @more u n z h _ ih =>
    apply Finishes.more (by rw [Form.scale _ hg]; exact mul_ne_zero hg.ne' h)
    rwa [show P.next (fun i => g*u i) = fun i => g * P.next u i from
      funext fun i => Form.scale u hg (P.step i)]

theorem Returns.scale (hg : 0 < g) (h : P.Returns a b n z) :
    P.Returns (g*a) (g*b) n (g*z) := by
  have he : input (g*a) (g*b) = fun i => g*input a b i := by ext i; cases i <;> rfl
  unfold Returns boot
  rw [he,show (fun i => (P.init i).eval (fun i => g*input a b i)) =
    fun i => g * P.boot a b i from funext fun i => Form.scale _ hg (P.init i)]
  exact Finishes.scale hg h

abbrev Joint (I J : Type) := Bool ⊕ I ⊕ J

namespace Joint

def left (i : I) : Joint I J := .inr (.inl i)
def right (j : J) : Joint I J := .inr (.inr j)

def pack {α : Type} (r : Bool → α) (x : I → α) (y : J → α) : Joint I J → α :=
  Sum.elim r (Sum.elim x y)

def read (P : Cycle I) (Q : Cycle J) : Form (Joint I J) :=
  let x := P.read.subst (fun i => .get (left i))
  let y := Q.read.subst (fun j => .get (right j))
  .mux (.mod (.get (.inl false)) x) (.mux (.mod (.get (.inl true)) x) x y) y

def check (x : Form (Joint I J)) : Form (Joint I J) :=
  let r := Form.mod (.get (.inl false)) x
  .mux r (.mod (.get (.inl true)) x) r

def pick (a b x y : ℕ) := if x ∣ a ∧ x ∣ b then x else y

lemma eval_read (P : Cycle I) (Q : Cycle J) (a b : ℕ) (u : I → ℕ) (v : J → ℕ) :
    (read P Q).eval (pack (input a b) u v) = pick a b (P.read.eval u) (Q.read.eval v) := by
  simp only [read,Form.eval,Form.eval_subst,pick,ite_and,Nat.dvd_iff_mod_eq_zero]
  rfl

lemma eval_check (x : Form (Joint I J)) (a b : ℕ) (u : I → ℕ) (v : J → ℕ) :
    (check x).eval (pack (input a b) u v) = 0 ↔
      x.eval (pack (input a b) u v) ∣ a ∧ x.eval (pack (input a b) u v) ∣ b := by
  simp only [check,Form.eval,Nat.dvd_iff_mod_eq_zero]
  change (if a % _ = 0 then b % _ else a % _) = 0 ↔ _
  split <;> simp_all

lemma choose {x y : ℕ} (hx : Nat.gcd a b ∣ x) (h : x = Nat.gcd a b ∨ y = Nat.gcd a b) :
    pick a b x y = Nat.gcd a b := by
  unfold pick
  split
  next h => exact Nat.dvd_antisymm (Nat.dvd_gcd h.1 h.2) hx
  next hf =>
    apply h.resolve_left
    rintro rfl
    exact hf ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩

end Joint

open Joint

def combine (P : Cycle I) (Q : Cycle J) : Cycle (Joint I J) where
  init := pack Form.get P.init Q.init
  done := check (Joint.read P Q)
  read := Joint.read P Q
  step := pack (fun i => .get (.inl i))
    (fun i => (P.step i).subst (fun l => .get (left l)))
    (fun j => (Q.step j).subst (fun l => .get (right l)))

lemma combine_boot (P : Cycle I) (Q : Cycle J) (a b : ℕ) :
    (combine P Q).boot a b = pack (input a b) (P.boot a b) (Q.boot a b) := by
  ext i
  rcases i with i | i | i <;> rfl

lemma combine_next (P : Cycle I) (Q : Cycle J) (a b : ℕ) (u : I → ℕ) (v : J → ℕ) :
    (combine P Q).next (pack (input a b) u v) =
      pack (input a b) (P.next u) (Q.next v) := by
  ext i
  rcases i with i | i | i
  · rfl
  · exact Form.eval_subst (pack (input a b) u v) (fun l => .get (left l)) (P.step i)
  · exact Form.eval_subst (pack (input a b) u v) (fun l => .get (right l)) (Q.step i)

/-- An unchecked candidate appears within the stated budget.
The halt test need never fire. -/
def Hit (P : Cycle I) (u : I → ℕ) (n z : ℕ) :=
  ∃ j ≤ n, P.read.eval (P.next^[j] u) = z

theorem Finishes.hit (h : P.Finishes u n z) : P.Hit u n z := by
  induction h with
  | stop _ he => exact ⟨0,Nat.zero_le _,he⟩
  | more _ _ ih =>
    obtain ⟨i,hi,he⟩ := ih
    exact ⟨i+1,Nat.succ_le_succ hi,by rw [Function.iterate_succ_apply,he]⟩

theorem Hit.offers (h : P.Hit u n z) :
    P.read.eval u = z ∨ ∃ t, n = t+1 ∧ P.Hit (P.next u) t z := by
  obtain ⟨_|i,hi,he⟩ := h
  · exact .inl he
  rw [Function.iterate_succ_apply] at he
  exact .inr ⟨n-1,by omega,i,by omega,he⟩

lemma Finishes.combine {n : ℕ} {u : I → ℕ} {v : J → ℕ}
    (hu : ∀ i, Nat.gcd a b ∣ u i) (hv : ∀ i, Nat.gcd a b ∣ v i)
    (h : P.Hit u n (Nat.gcd a b) ∨ Q.Hit v n (Nat.gcd a b)) :
    (P.combine Q).Finishes (pack (input a b) u v) n (Nat.gcd a b) := by
  let r := pack (input a b) u v
  have hall : ∀ i, Nat.gcd a b ∣ r i := by
    rintro (i|i|i)
    · cases i
      · exact Nat.gcd_dvd_left ..
      · exact Nat.gcd_dvd_right ..
    · exact hu i
    · exact hv i
  by_cases hd : (P.combine Q).done.eval r = 0
  · have hx := (eval_check (Joint.read P Q) a b u v).mp hd
    exact .stop hd (Nat.dvd_antisymm (Nat.dvd_gcd hx.1 hx.2) (Form.dvd hall _))
  have hf : ¬ (P.read.eval u = Nat.gcd a b ∨ Q.read.eval v = Nat.gcd a b) := by
    intro he
    apply hd
    apply (eval_check (Joint.read P Q) a b u v).mpr
    rw [eval_read,Joint.choose (Form.dvd hu _) he]
    exact ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩
  have ht := h.imp Hit.offers Hit.offers
  rw [not_or] at hf
  have hh : ∃ t, n = t+1 ∧
      (P.Hit (P.next u) t (Nat.gcd a b) ∨ Q.Hit (Q.next v) t (Nat.gcd a b)) := by
    rcases ht with ht|ht
    · obtain ⟨t,he,hr⟩ := ht.resolve_left hf.1
      exact ⟨t,he,.inl hr⟩
    · obtain ⟨t,he,hr⟩ := ht.resolve_left hf.2
      exact ⟨t,he,.inr hr⟩
  obtain ⟨t,rfl,hr⟩ := hh
  apply Finishes.more hd
  rw [combine_next]
  exact Finishes.combine (fun i => Form.dvd hu _) (fun j => Form.dvd hv _) hr
termination_by n

theorem Returns.combine (h : P.Hit (P.boot a b) n (Nat.gcd a b) ∨
    Q.Hit (Q.boot a b) n (Nat.gcd a b)) :
    (P.combine Q).Returns a b n (Nat.gcd a b) := by
  have hi : ∀ i, Nat.gcd a b ∣ input a b i := by
    rintro (_|_)
    · exact Nat.gcd_dvd_left ..
    · exact Nat.gcd_dvd_right ..
  rw [Returns,combine_boot]
  exact Finishes.combine (fun i => Form.dvd hi _) (fun j => Form.dvd hi _) h

end Cycle
end ShortGCD.Deterministic
