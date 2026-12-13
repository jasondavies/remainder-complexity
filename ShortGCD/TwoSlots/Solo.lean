module

public import ShortGCD.TailSource

@[expose] public section

/-! # Two work registers without reloads

The normalized search characterizes generation of one. A family with
alternating quotients forces the Euclidean path in this model, without
any assumption of uniform correctness. The proof includes a simulation of
the four-register source that reserves the inputs for final verification.
-/

namespace ShortGCD.TwoSlots

open Finset

namespace Solo

open ShortGCD.TailProgram

inductive Reach : Nat → Nat → Nat → Prop where
  | done {k a b} : a = 1 ∨ b = 1 → Reach k a b
  | small {k a b} : 0 < b → b < a → 0 < a % b →
      Reach k b (a % b) → Reach (k + 1) a b
  | large {k a b} : 0 < b → b < a → 0 < a % b →
      Reach k a (a % b) → Reach (k + 1) a b

def reachable : Nat → Nat → Nat → Bool
  | 0, a, b => decide (a = 1 ∨ b = 1)
  | k + 1, a, b => decide (a = 1 ∨ b = 1) ||
      (decide (0 < b ∧ b < a ∧ 0 < a % b) &&
        (reachable k b (a % b) || reachable k a (a % b)))

theorem reachable_iff (k a b) : reachable k a b = true ↔ Reach k a b := by
  induction k generalizing a b with
  | zero =>
    simp only [reachable, decide_eq_true_eq]
    constructor
    · exact Reach.done
    · intro h; cases h with | done h => exact h
  | succ k ih =>
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨⟨hb, hab, hr⟩, h | h⟩)
      · exact .done h
      · exact .small hb hab hr h
      · exact .large hb hab hr h
    · intro h
      cases h with
      | done h => exact Or.inl h
      | small hb hab hr h => exact Or.inr ⟨⟨hb, hab, hr⟩, Or.inl h⟩
      | large hb hab hr h => exact Or.inr ⟨⟨hb, hab, hr⟩, Or.inr h⟩

private theorem upd_left (a b : Nat) :
    Function.update (![a,b] : Fin 2 → Nat) 0 (a % b) = ![a % b,b] := by
  funext i; fin_cases i <;> simp

private theorem upd_right (a b : Nat) :
    Function.update (![a,b] : Fin 2 → Nat) 1 (a % b) = ![a,a % b] := by
  funext i; fin_cases i <;> simp

private theorem swap_pair (a b : Nat) :
    (![a,b] : Fin 2 → Nat) ∘ ![1,0] = ![b,a] := by
  funext i; fin_cases i <;> simp

theorem Reach.run {k a b} (h : Reach k a b) :
    ∃ n, n ≤ k ∧ Run (![a,b] : Fin 2 → Nat) n 1 := by
  induction h with
  | @done k a b h =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rcases h with h | h
    · simpa [h] using (Run.ret (![a,b] : Fin 2 → Nat) 0)
    · simpa [h] using (Run.ret (![a,b] : Fin 2 → Nat) 1)
  | @small k a b hb hab hr h ih =>
    obtain ⟨n, hn, run⟩ := ih
    refine ⟨n+1, by omega, ?_⟩
    apply Run.mod 0 1 0 (by simpa using hb)
    rw [show (![a,b] : Fin 2 → Nat) 0 % ![a,b] 1 = a % b by simp, upd_left]
    apply Run.route ![1,0]
    simpa only [swap_pair] using run
  | @large k a b hb hab hr h ih =>
    obtain ⟨n, hn, run⟩ := ih
    refine ⟨n+1, by omega, ?_⟩
    apply Run.mod 0 1 1 (by simpa using hb)
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, upd_right] using run

theorem inputs_pair (a b : Nat) : inputs 2 a b = ![a,b] := by
  funext i; fin_cases i <;> simp [inputs]

/-- A successful normal-form search gives a real computation of the fixed
four-register program, including its two remainder calls for verification. -/
theorem Reach.executes {k a b} (hb : 0 < b) (h : Reach k a b) :
    ∃ c, c ≤ k + 2 ∧ ShortGCD.TailSource.Executes 2 a b c 1 := by
  obtain ⟨n, hn, run⟩ := h.run
  refine ⟨n+2, by omega, (ShortGCD.TailSource.executes_iff _ _ _ _ _).mpr ?_⟩
  exact Accepts.checked hb (by simpa only [inputs_pair] using run)
    (by decide) (Nat.mod_one a) (Nat.mod_one b)

/- This bound is verified by kernel evaluation, with no native-decide axiom. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem hard_pair_upper : Reach 12 11992 6507 := by
  apply (reachable_iff _ _ _).mp
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem hard_pair_lower : ¬ Reach 11 11992 6507 := by
  rw [← reachable_iff]
  decide

theorem hard_pair_four_register :
    ∃ c, c ≤ 14 ∧ ShortGCD.TailSource.Executes 2 11992 6507 c 1 :=
  hard_pair_upper.executes (by decide)

/-! Completeness: every two-register generator run returning 1 has a
normal-form path of no greater cost. -/
theorem Reach.mono {k a b} (h : Reach k a b) : ∀ l, k ≤ l → Reach l a b := by
  induction h with
  | done h => intro l hl; exact .done h
  | @small k a b hb hab hr h ih =>
    intro l hl
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    exact .small hb hab hr (ih j (by omega))
  | @large k a b hb hab hr h ih =>
    intro l hl
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    exact .large hb hab hr (ih j (by omega))

theorem Reach.common_divisor {k a b d} (h : Reach k a b)
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  obtain ⟨n, hn, run⟩ := h.run
  apply run.dvd
  intro i; fin_cases i
  · simpa using ha
  · simpa using hb

def Normal (k a b : Nat) : Prop := Reach k (max a b) (min a b)

theorem Normal.symm {k a b} (h : Normal k a b) : Normal k b a := by
  simpa only [Normal, max_comm, min_comm] using h

theorem Normal.mono {k a b} (h : Normal k a b) : Normal (k+1) a b :=
  Reach.mono h _ (by omega)

theorem Normal.done {k a b} (h : a = 1 ∨ b = 1) : Normal k a b := by
  unfold Normal
  by_cases hab : a ≤ b
  · rw [max_eq_right hab, min_eq_left hab]; exact .done h.symm
  · rw [max_eq_left (by omega), min_eq_right (by omega)]; exact .done h

theorem Normal.common_divisor {k a b d} (h : Normal k a b)
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  apply Reach.common_divisor h
  · rcases le_total a b with hab | hab
    · simpa [max_eq_right hab] using hb
    · simpa [max_eq_left hab] using ha
  · rcases le_total a b with hab | hab
    · simpa [min_eq_left hab] using ha
    · simpa [min_eq_right hab] using hb

theorem Normal.zero_left {k a} (h : Normal k 0 a) : a = 1 :=
  Nat.dvd_one.mp (h.common_divisor (dvd_zero a) (dvd_refl a))

theorem Normal.diag {k a} (h : Normal k a a) : a = 1 :=
  Nat.dvd_one.mp (h.common_divisor (dvd_refl a) (dvd_refl a))

theorem Normal.mod_left {k a b} (hb : 0 < b)
    (h : Normal k (a % b) b) : Normal (k+1) a b := by
  by_cases hab : a < b
  · rw [Nat.mod_eq_of_lt hab] at h; exact h.mono
  by_cases hr : a % b = 0
  · rw [hr] at h; exact Normal.done (Or.inr h.zero_left)
  have hrb := Nat.mod_lt a hb
  have hba : b < a := by
    by_contra hc
    have : a = b := by omega
    simp [this] at hr
  simp only [Normal, max_eq_left (Nat.le_of_lt hba), min_eq_right (Nat.le_of_lt hba)]
  apply Reach.small hb hba (by omega)
  simpa only [Normal, max_eq_right (Nat.le_of_lt hrb), min_eq_left (Nat.le_of_lt hrb)] using h

theorem Normal.mod_right {k a b} (hb : 0 < b)
    (h : Normal k a (a % b)) : Normal (k+1) a b := by
  by_cases hab : a < b
  · rw [Nat.mod_eq_of_lt hab] at h; exact Normal.done (Or.inl h.diag)
  by_cases hr : a % b = 0
  · rw [hr] at h; exact Normal.done (Or.inl h.symm.zero_left)
  have hrb := Nat.mod_lt a hb
  have hba : b < a := by
    by_contra hc
    have : a = b := by omega
    simp [this] at hr
  simp only [Normal, max_eq_left (Nat.le_of_lt hba), min_eq_right (Nat.le_of_lt hba)]
  apply Reach.large hb hba (by omega)
  simpa only [Normal, max_eq_left (by omega : a % b ≤ a), min_eq_right (by omega : a % b ≤ a)] using h

theorem run_normal_general {r : Fin 2 → Nat} {n z : Nat} (h : Run r n z) :
    z = 1 → Normal n (r 0) (r 1) := by
  induction h with
  | ret r i =>
    intro hz
    fin_cases i
    · exact Normal.done (Or.inl hz)
    · exact Normal.done (Or.inr hz)
  | @mod r i j dest hp n z h ih =>
    intro hz
    specialize ih hz
    fin_cases i <;> fin_cases j <;> fin_cases dest <;> simp only [Nat.mod_self] at ih
    · exact Normal.done (Or.inr ih.zero_left)
    · exact Normal.done (Or.inl ih.symm.zero_left)
    · exact ih.mod_left hp
    · exact ih.mod_right hp
    · exact (ih.symm.mod_right hp).symm
    · exact (ih.symm.mod_left hp).symm
    · exact Normal.done (Or.inr ih.zero_left)
    · exact Normal.done (Or.inl ih.symm.zero_left)
  | @route r f n z h ih =>
    intro hz
    specialize ih hz
    have hf0 : f 0 = 0 ∨ f 0 = 1 := by omega
    have hf1 : f 1 = 0 ∨ f 1 = 1 := by omega
    simp only [Function.comp_apply] at ih
    rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> rw [h0, h1] at ih
    · exact Normal.done (Or.inl ih.diag)
    · exact ih
    · exact ih.symm
    · exact Normal.done (Or.inr ih.diag)

theorem run_normal {r : Fin 2 → Nat} {n : Nat} (h : Run r n 1) :
    Normal n (r 0) (r 1) := run_normal_general h rfl

theorem normal_iff_run (k a b : Nat) :
    Normal k a b ↔ ∃ n, n ≤ k ∧ Run (![a,b] : Fin 2 → Nat) n 1 := by
  constructor
  · intro h
    obtain ⟨n, hn, run⟩ := h.run
    refine ⟨n, hn, ?_⟩
    by_cases hab : b ≤ a
    · simpa [max_eq_left hab, min_eq_right hab] using run
    · apply Run.route ![1,0]
      simpa [swap_pair, max_eq_right (by omega : a ≤ b), min_eq_left (by omega : a ≤ b)] using run
  · rintro ⟨n, hn, run⟩
    have h := run_normal run
    exact Reach.mono (by simpa [Normal] using h) k hn

/-! An explicit family that forces every successful two-register trace to
follow the Euclidean positive remainders. -/
def hardPair : Nat → Nat × Nat
  | 0 => (2,3)
  | n+1 => let (e,o) := hardPair n; let e' := 2*o+e; (e',3*e'+o)

def E (n : Nat) := (hardPair n).1
def O (n : Nat) := (hardPair n).2

@[simp] theorem E_zero : E 0 = 2 := rfl
@[simp] theorem O_zero : O 0 = 3 := rfl
theorem E_succ (n) : E (n+1) = 2*O n+E n := rfl
theorem O_succ (n) : O (n+1) = 3*E (n+1)+O n := rfl

theorem hard_properties (n) :
    1 < E n ∧ E n < O n ∧ 2 ∣ E n ∧ 3 ∣ O n ∧ Nat.Coprime (E n) (O n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨he, heo, h2, h3, hcop⟩
    have h2' : 2 ∣ E (n+1) := by
      rw [E_succ]; exact dvd_add (dvd_mul_right 2 _) h2
    have h3' : 3 ∣ O (n+1) := by
      rw [O_succ]; exact dvd_add (dvd_mul_right 3 _) h3
    refine ⟨?_, ?_, h2', h3', ?_⟩
    · rw [E_succ]; omega
    · rw [O_succ]
      have ho : 0 < O n := by omega
      omega
    · rw [O_succ, Nat.coprime_mul_right_add_right, E_succ,
        Nat.coprime_mul_right_add_left]
      exact hcop

theorem E_mod_O (n) : E (n+1) % O n = E n := by
  rw [E_succ]
  simp [Nat.add_mod, Nat.mod_eq_of_lt (hard_properties n).2.1]

theorem O_mod_E (n) : O (n+1) % E (n+1) = O n := by
  have ho : O n < E (n+1) := by rw [E_succ]; have := hard_properties n; omega
  rw [O_succ]
  simp [Nat.add_mod, Nat.mod_eq_of_lt ho]

theorem no_even_shortcut {k n} : ¬ Reach k (E (n+1)) (E n) := by
  intro h
  have hd := h.common_divisor (hard_properties (n+1)).2.2.1 (hard_properties n).2.2.1
  norm_num at hd

theorem no_odd_shortcut {k n} : ¬ Reach k (O (n+1)) (O n) := by
  intro h
  have hd := h.common_divisor (hard_properties (n+1)).2.2.2.1 (hard_properties n).2.2.2.1
  norm_num at hd

theorem hard_lower (n) :
    (∀ k, Reach k (O n) (E n) → 2*n+1 ≤ k) ∧
    (∀ k, Reach k (E (n+1)) (O n) → 2*n+2 ≤ k) := by
  induction n with
  | zero =>
    have hbase : ∀ k, Reach k (O 0) (E 0) → 1 ≤ k := by
      intro k h
      cases h with
      | done h => simp at h
      | small => omega
      | large => omega
    refine ⟨by simpa using hbase, ?_⟩
    intro k h
    cases h with
    | done h => norm_num [E_succ] at h
    | @small j _ _ hb hab hr h =>
      rw [E_mod_O] at h
      have := hbase j h
      omega
    | @large j _ _ hb hab hr h =>
      rw [E_mod_O] at h
      exact (no_even_shortcut h).elim
  | succ n ih =>
    have hodd : ∀ k, Reach k (O (n+1)) (E (n+1)) → 2*(n+1)+1 ≤ k := by
      intro k h
      cases h with
      | done h => have := hard_properties (n+1); omega
      | @small j _ _ hb hab hr h =>
        rw [O_mod_E] at h
        have := ih.2 j h
        omega
      | @large j _ _ hb hab hr h =>
        rw [O_mod_E] at h
        exact (no_odd_shortcut h).elim
    refine ⟨hodd, ?_⟩
    intro k h
    cases h with
    | done h =>
      have := hard_properties (n+1)
      have := (hard_properties (n+1+1)).1
      omega
    | @small j _ _ hb hab hr h =>
      rw [E_mod_O] at h
      have := hodd j h
      omega
    | @large j _ _ hb hab hr h =>
      rw [E_mod_O] at h
      exact (no_even_shortcut h).elim

theorem hard_upper (n) : Reach (2*n+1) (O n) (E n) ∧
    Reach (2*n+2) (E (n+1)) (O n) := by
  have step (n k) (h : Reach k (O n) (E n)) :
      Reach (k+1) (E (n+1)) (O n) := by
    have hp := hard_properties n
    apply Reach.small (by omega) (by rw [E_succ]; omega)
      (by rw [E_mod_O]; omega)
    simpa only [E_mod_O] using h
  induction n with
  | zero =>
    have h : Reach 1 (O 0) (E 0) := by
      apply Reach.small (by decide) (by decide) (by decide)
      exact Reach.done (by decide)
    exact ⟨h, step 0 1 h⟩
  | succ n ih =>
    have hp := hard_properties n
    have h : Reach (2*(n+1)+1) (O (n+1)) (E (n+1)) := by
      have hnext : Reach ((2*n+2)+1) (O (n+1)) (E (n+1)) := by
        apply Reach.small (by have := hard_properties (n+1); omega)
          (hard_properties (n+1)).2.1 (by rw [O_mod_E]; omega)
        simpa only [O_mod_E] using ih.2
      simpa only [show 2*n+2+1 = 2*(n+1)+1 by omega] using hnext
    exact ⟨h, step (n+1) _ h⟩

/-- Exact lower bound for two-slot generation without reloads. -/
theorem hard_run_lower {n c} (h : Run (![E (n+1), O n] : Fin 2 → Nat) c 1) :
    2*n+2 ≤ c := by
  have ho : O n < E (n+1) := by rw [E_succ]; have := hard_properties n; omega
  have hn := run_normal h
  have hr : Reach c (E (n+1)) (O n) := by
    simpa [Normal, max_eq_left (Nat.le_of_lt ho), min_eq_right (Nat.le_of_lt ho)] using hn
  exact (hard_lower n).2 c hr

theorem E_growth (n) : E (n+2) < 8*E (n+1) := by
  rw [E_succ (n+1), O_succ]
  have h := E_succ n
  have := (hard_properties n).1
  omega

theorem E_le_pow (n) : E (n+1) ≤ 8^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      E (n+1+1) ≤ 8*E (n+1) := Nat.le_of_lt (E_growth n)
      _ ≤ 8*8^(n+1) := Nat.mul_le_mul_left _ ih
      _ = 8^(n+1+1) := by rw [Nat.pow_succ]; omega

theorem E_strictMono : StrictMono E := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [E_succ]
  have := hard_properties n
  omega

/-- An integer formulation of the logarithmic lower bound. The real version is proved below. -/
theorem hard_run_log_lower {n c}
    (h : Run (![E (n+1), O n] : Fin 2 → Nat) c 1) :
    2 * Nat.log 2 (E (n+1)) ≤ 3*c := by
  have hlo : Nat.log 2 (E (n+1)) ≤ 3*(n+1) := by
    calc
      Nat.log 2 (E (n+1)) ≤ Nat.log 2 (8^(n+1)) := Nat.log_mono_right (E_le_pow n)
      _ = 3*(n+1) := by
        rw [show (8 : Nat) = 2^3 by decide, ← Nat.pow_mul, Nat.log_pow (by decide)]
  have := hard_run_lower h
  omega

/-! Forget control flow in an actual primitive register-program computation.
This direction preserves cost exactly, including a remainder in the halt term. -/
open ShortGCD.Register

theorem term_run {w : Nat} {t : Term w} {r : Fin w → Nat} {z : Nat}
    (h : t.value r = some z) : Run r t.calls z := by
  cases t with
  | reg i =>
    simp only [Term.value, Option.some.injEq] at h
    subst z
    exact Run.ret r i
  | rem i j =>
    have hp : 0 < r j := by
      by_contra hc
      have hz : r j = 0 := by omega
      simp [Term.value, hz] at h
    have hz : r i % r j = z := by simpa [Term.value, Nat.ne_of_gt hp] using h
    subst z
    exact Run.mod i j i hp (by simpa using Run.ret (Function.update r i (r i % r j)) i)

theorem step_run {w : Nat} {ι : Type} {P : ι → Line w ι}
    {s t : ι × (Fin w → Nat)} {c n z : Nat}
    (h : Step P s c t) (hr : Run t.2 n z) : Run s.2 (c+n) z := by
  cases h with
  | @assign l r cs i term l' v hl hc hv =>
    cases term with
    | reg j =>
      simp only [Term.value, Option.some.injEq] at hv
      subst v
      change Run r (0+n) z
      simp only [Nat.zero_add]
      apply Run.route (Function.update id i j)
      convert hr using 1
      funext k
      by_cases hk : k = i <;> simp [hk]
    | rem j k =>
      have hp : 0 < r k := by
        by_contra hc
        have hz : r k = 0 := by omega
        simp [Term.value, hz] at hv
      have hv' : r j % r k = v := by simpa [Term.value, Nat.ne_of_gt hp] using hv
      subst v
      simpa only [Term.calls, Nat.add_comm] using Run.mod j k i hp hr
  | branch hl hc => simpa using hr

theorem trace_run {w : Nat} {ι : Type} {P : ι → Line w ι}
    {s t : ι × (Fin w → Nat)} {c n z : Nat}
    (h : Trace P s c t) (hr : Run t.2 n z) : Run s.2 (c+n) z := by
  induction h with
  | refl => simpa using hr
  | cons hs ht ih =>
    simpa only [Nat.add_assoc] using step_run hs (ih hr)

theorem returns_run {w : Nat} {P : Program w} {r : Fin w → Nat} {c z : Nat}
    (h : P.Returns r c z) : Run r c z := by
  obtain ⟨l, u, t, c', ht, hl, hv, rfl⟩ := h
  exact trace_run ht (term_run hv)

/-- Every successful computation of every primitive TWO-register program
returning the correct gcd on this input pays at least 2*n+2 remainders. -/
theorem hard_program_lower (P : Program 2) {n c : Nat}
    (h : P.Returns ![E (n+1), O n] c (Nat.gcd (E (n+1)) (O n))) :
    2*n+2 ≤ c := by
  have hcop : Nat.Coprime (E (n+1)) (O n) := by
    rw [E_succ, Nat.coprime_mul_right_add_left]
    exact (hard_properties n).2.2.2.2
  rw [hcop.gcd_eq_one] at h
  exact hard_run_lower (returns_run h)

theorem hard_program_log_lower (P : Program 2) {n c : Nat}
    (h : P.Returns ![E (n+1), O n] c (Nat.gcd (E (n+1)) (O n))) :
    2 * Nat.log 2 (E (n+1)) ≤ 3*c := by
  have hcop : Nat.Coprime (E (n+1)) (O n) := by
    rw [E_succ, Nat.coprime_mul_right_add_left]
    exact (hard_properties n).2.2.2.2
  rw [hcop.gcd_eq_one] at h
  exact hard_run_log_lower (returns_run h)

/-- Real logarithms: this is the stated coefficient 2/3, without rounding. -/
theorem hard_program_real_log_lower (P : Program 2) {n c : Nat}
    (h : P.Returns ![E (n+1), O n] c (Nat.gcd (E (n+1)) (O n))) :
    (2/3 : Real) * (Real.log (E (n+1)) / Real.log 2) ≤ c := by
  have hpow : (E (n+1) : Real) ≤ (8 : Real)^(n+1) := by
    exact_mod_cast E_le_pow n
  have hepos : (0 : Real) < E (n+1) := by
    exact_mod_cast (by have := (hard_properties (n+1)).1; omega : 0 < E (n+1))
  have hlog := Real.log_le_log hepos hpow
  rw [Real.log_pow] at hlog
  have hlog8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8 : Real) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [hlog8] at hlog
  have hc : (2 : Real)*(n+1) ≤ c := by exact_mod_cast hard_program_lower P h
  have hpos : (0 : Real) < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hpos)
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  push_cast at hlog hc hmul ⊢
  nlinarith

/-- The specific fixed four-register generator of `TailSource`
also has a logarithmic lower bound: its protected inputs are inaccessible
during generation. -/
theorem four_generator_lower {n c}
    (h : ShortGCD.TailSource.Executes 2 (E (n+1)) (O n) c 1) :
    2*n+4 ≤ c := by
  have ha := (ShortGCD.TailSource.executes_iff _ _ _ _ _).mp h
  generalize he : E (n+1) = a at ha
  generalize ho : O n = b at ha
  cases ha with
  | zero => have := hard_properties n; omega
  | checked hb run hg ha hbmod =>
    subst_vars
    rw [inputs_pair] at run
    have := hard_run_lower run
    omega

theorem four_generator_exact (n) :
    ShortGCD.TailSource.Executes 2 (E (n+1)) (O n) (2*n+4) 1 := by
  have hb : 0 < O n := by have := hard_properties n; omega
  obtain ⟨c, hc, h⟩ := ((hard_upper n).2).executes hb
  have hlo := four_generator_lower h
  have heq : c = 2*n+4 := by omega
  simpa only [heq] using h

end Solo
end ShortGCD.TwoSlots
