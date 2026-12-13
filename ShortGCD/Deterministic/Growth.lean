module

public import Mathlib

@[expose] public section

/-! # Bounds by towers of twos

An elementary bound adds a constant number of levels to any tower
majorizing its argument. We use it to account for the work done
at one search level. The other estimate below allows a number of
levels linear in the index. That index will be the bit length of
the desired speed.
-/

namespace ShortGCD.Deterministic

def tower : ℕ → ℕ
  | 0 => 1
  | n+1 => 2^tower n

namespace tower

variable {n a b : ℕ}

lemma strict : StrictMono tower :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_two_pow_self

lemma mono : Monotone tower := strict.monotone

lemma pos (n : ℕ) : 0 < tower n := mono (Nat.zero_le n)

lemma large (n : ℕ) : n < tower n := by
  induction n with
  | zero => exact pos _
  | succ n ih => exact lt_of_le_of_lt ih (strict n.lt_succ_self)

lemma add (ha : a ≤ tower n) (hb : b ≤ tower n) : a+b ≤ tower (n+2) := by
  have h := Nat.lt_two_pow_self (n:=tower n)
  calc
    a+b ≤ 2*tower n := by omega
    _ ≤ 2*2^tower n := Nat.mul_le_mul_left _ h.le
    _ = 2^(tower n+1) := (pow_succ' ..).symm
    _ ≤ 2^tower (n+1) := Nat.pow_le_pow_right (by decide) h

lemma mul (ha : a ≤ tower n) (hb : b ≤ tower n) : a*b ≤ tower (n+3) := by
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (add ha hb)
  rw [pow_add] at h
  exact le_trans (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le) h

lemma pow (ha : a ≤ tower n) (hb : b ≤ tower n) : a^b ≤ tower (n+4) := by
  refine le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : a ≤ 2^a) b) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (mul ha hb)

lemma fib (n : ℕ) : n.fib ≤ 2^n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h h' =>
    rw [Nat.fib_add_two,pow_succ]
    have h₀ : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) n.le_succ
    omega

end tower

/-- A majorant whose tower height overhead is constant. -/
def Elementary (f : ℕ → ℕ) : Prop :=
  ∃ k, ∀ n x, x ≤ tower n → f x ≤ tower (n+k)

variable {f g : ℕ → ℕ}

namespace Elementary

lemma identity : Elementary id := ⟨0,fun _ _ h => h⟩

lemma const (c : ℕ) : Elementary (fun _ => c) :=
  ⟨c,fun n _ _ => (tower.large c).le.trans (tower.mono (Nat.le_add_left c n))⟩

lemma of_le (h : Elementary f) (hl : ∀ x, g x ≤ f x) : Elementary g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun n x hx => (hl x).trans (hk n x hx)⟩

lemma comp (h : Elementary f) (h' : Elementary g) : Elementary (fun n => f (g n)) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨l+k,fun n x hx => by rw [← Nat.add_assoc]; exact hk _ _ (hl n x hx)⟩

lemma both (h : Elementary f) (h' : Elementary g) {op : ℕ → ℕ → ℕ} {C : ℕ}
    (ho : ∀ {n a b}, a ≤ tower n → b ≤ tower n → op a b ≤ tower (n+C)) :
    Elementary (fun x => op (f x) (g x)) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k+l+C,fun n x hx => ?_⟩
  rw [← Nat.add_assoc n (k+l)]
  exact ho ((hk n x hx).trans (tower.mono (by omega)))
    ((hl n x hx).trans (tower.mono (by omega)))

lemma add (h : Elementary f) (h' : Elementary g) : Elementary (fun x => f x+g x) :=
  h.both h' (C:=2) tower.add

lemma mul (h : Elementary f) (h' : Elementary g) : Elementary (fun x => f x*g x) :=
  h.both h' (C:=3) tower.mul

lemma pow (h : Elementary f) (h' : Elementary g) : Elementary (fun x => f x^g x) :=
  h.both h' (C:=4) tower.pow

lemma fib (h : Elementary f) : Elementary (fun x => Nat.fib (f x)) :=
  ((const 2).pow h).of_le fun _ => tower.fib _

lemma sup {ι : Type} {u : ι → ℕ → ℕ} (s : Finset ι) (h : ∀ i, Elementary (u i)) :
    Elementary (fun x => s.sup (fun i => u i x)) := by
  choose k hk using h
  refine ⟨s.sup k,fun n x hx => Finset.sup_le fun i hi => ?_⟩
  exact (hk i n x hx).trans (tower.mono (Nat.add_le_add_left (Finset.le_sup hi) _))

end Elementary

/-- The number of exponentiations may now grow linearly with the index. -/
def LinearHeight (f : ℕ → ℕ) : Prop :=
  ∃ k, ∀ n, f n ≤ tower (k*(n+1))

namespace LinearHeight

lemma identity : LinearHeight id := ⟨1,fun n => by
  rw [Nat.one_mul]
  exact (tower.large n).le.trans (tower.mono n.le_succ)⟩

lemma comp (h : LinearHeight f) (hg : Elementary g) :
    LinearHeight (fun n => g (f n)) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,fun n => (hl _ _ (hk n)).trans (tower.mono ?_)⟩
  rw [Nat.add_mul,Nat.mul_succ l]
  omega

lemma const (c : ℕ) : LinearHeight (fun _ => c) := identity.comp (.const _)

lemma of_le (h : LinearHeight f) (hl : ∀ n, g n ≤ f n) : LinearHeight g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun n => (hl n).trans (hk n)⟩

lemma both (h : LinearHeight f) (h' : LinearHeight g) {op : ℕ → ℕ → ℕ} {C : ℕ}
    (ho : ∀ {n a b}, a ≤ tower n → b ≤ tower n → op a b ≤ tower (n+C)) :
    LinearHeight (fun x => op (f x) (g x)) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k+l+C,fun n => ?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  refine (ho (n:=k*(n+1)+l*(n+1))
    ((hk n).trans (tower.mono (Nat.le_add_right ..)))
    ((hl n).trans (tower.mono (Nat.le_add_left ..)))).trans (tower.mono ?_)
  rw [Nat.mul_succ C]
  omega

lemma add (h : LinearHeight f) (h' : LinearHeight g) : LinearHeight (fun x => f x+g x) :=
  h.both h' (C:=2) tower.add

lemma mul (h : LinearHeight f) (h' : LinearHeight g) : LinearHeight (fun x => f x*g x) :=
  h.both h' (C:=3) tower.mul

lemma pow (h : LinearHeight f) (h' : LinearHeight g) : LinearHeight (fun x => f x^g x) :=
  h.both h' (C:=4) tower.pow

lemma sup {ι : Type} {u : ι → ℕ → ℕ} (s : Finset ι) (h : ∀ i, LinearHeight (u i)) :
    LinearHeight (fun x => s.sup (fun i => u i x)) := by
  choose k hk using h
  refine ⟨s.sup k,fun n => Finset.sup_le fun i hi => ?_⟩
  exact (hk i n).trans (tower.mono (Nat.mul_le_mul_right _ (Finset.le_sup hi)))

lemma iterate (h : LinearHeight f) (hg : Elementary g) (C : ℕ) :
    LinearHeight (fun n => g^[C*(n+1)] (f n)) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l*C,fun n => ?_⟩
  rw [Nat.add_mul,Nat.mul_assoc l]
  dsimp only
  generalize C*(n+1) = i
  induction i with
  | zero => simpa using hk n
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.mul_succ l,← Nat.add_assoc]
    exact hl _ _ ih

end LinearHeight

end ShortGCD.Deterministic
