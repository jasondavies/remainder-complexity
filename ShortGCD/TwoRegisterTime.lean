module

public import ShortGCD.TwoRegisters
public import ShortGCD.Deterministic.Blocks

@[expose] public section

/-! # Sharp instruction count with two registers

A machine which must finish correctly on every branch must test
for zero after each productive remainder. After a division the same
program point can be reached with any strictly ordered pair, including
(1,0). A second division would be undefined there.
-/

namespace ShortGCD.TwoRegisters

open Register TotalGuess

variable {ι : Type} {P : ι → Line 2 ι} {l l' l'' : ι}
variable {i j : Fin 2} {a b c d n q r x y z : ℕ}
variable {cs : List (Cmd 2 ι)} {t : Term 2} {p : Test 2}

def Total (P : ι → Line 2 ι) (l : ι) (i : Fin 2) :=
  ∀ a b, 0 < b → b < a → ∃ n, All P (Nat.gcd a b) n (l,pair i a b)

def Boundary (P : ι → Line 2 ι) (l : ι) (i : Fin 2) :=
  ∃ n, All P 1 n (l,pair i 1 0)

lemma Total.sound (h : Total P l i) : Sound P l (pair i) := by
  intro a b c z hb ha hr
  obtain ⟨_,ht⟩ := h a b hb ha
  exact (ht.correct hr).1

lemma follow {u v : Fin 2 → ℕ} (h : ∃ n, All P z n (l,u)) (hs : Step P (l,u) c (l',v)) :
    ∃ n, All P z n (l',v) := by
  obtain ⟨_|n,ht⟩ := h
  · exact False.elim ht
  exact ⟨n,(ht.step hs).1⟩

lemma Total.legal (h : Total P l i) (hl : P l = .cmds cs)
    (hc : Cmd.assign j t l' ∈ cs) : Idles i j t ∨ Divides i j t := by
  obtain ⟨_|n,ht⟩ := h 5 3 (by decide) (by decide)
  · exact False.elim ht
  rw [All,hl] at ht
  obtain ⟨v,hv,hs⟩ := ht.2 _ hc
  obtain ⟨_,hr⟩ := hs.exists
  exact forced h.sound hl hc (by decide) (by decide) hv hr

lemma Idles.step (h : Idles i j t) (hl : P l = .cmds cs)
    (hc : Cmd.assign j t l' ∈ cs) (ha : b < a) :
    Step P (l,pair i a b) t.calls (l',pair i a b) := by
  have ht := Step.assign hl hc (h a b ha)
  rwa [Function.update_eq_self] at ht

lemma Idles.total (h : Idles i j t) (ht : Total P l i) (hl : P l = .cmds cs)
    (hc : Cmd.assign j t l' ∈ cs) : Total P l' i :=
  fun a b hb ha => follow (ht a b hb ha) (h.step hl hc ha)

lemma Divides.total (h : Divides i j t) (ht : Total P l i) (hl : P l = .cmds cs)
    (hc : Cmd.assign j t l' ∈ cs) : Total P l' (other i) ∧ Boundary P l' (other i) := by
  constructor
  · intro a b hb ha
    have hs := follow (ht (b+a) a (by omega) (by omega)) (h.step hl hc (by omega) ha)
    rwa [Nat.gcd_add_self_left,Nat.gcd_comm] at hs
  · have hv := h.2.2.1 2 1 (by decide)
    have hs := follow (ht 2 1 (by decide) (by decide)) (Step.assign hl hc hv)
    rw [h.update (by decide) hv] at hs
    exact hs

lemma Divides.no_boundary (h : Divides i j t) (hl : P l = .cmds cs)
    (hc : Cmd.assign j t l' ∈ cs) : ¬Boundary P l i := by
  rintro ⟨_|n,ht⟩
  · exact False.elim ht
  rw [All,hl] at ht
  obtain ⟨v,hv,_⟩ := ht.2 _ hc
  rw [h.2.2.2] at hv
  contradiction

lemma Total.branch (h : Total P l i) (hl : P l = .cmds cs)
    (hc : Cmd.branch p l' l'' ∈ cs) (ha : 0 < a) (hb : 0 < b) :
    Total P (cond (p.value (pair i a b)) l' l'') i := by
  intro x y hy hx
  rw [test_eq p ha hb (hy.trans hx) hy]
  exact follow (h x y hy hx) (.branch hl hc)

lemma constant_test (h : p.checks = 0) (u v : Fin 2 → ℕ) : p.value u = p.value v := by
  cases p <;> simp_all [Test.value,Test.checks]

/-- One test after every productive division, plus a test before the
first one if the computation is defined on (1,0) as well. -/
theorem tests {s : ι × (Fin 2 → ℕ)} (hr : Run P s n c d z)
    (he : s.2 = pair i a b) (ht : Total P s.1 i) (ha : b < a) :
    divisions a b ≤ d ∧ (Boundary P s.1 i → divisions a b+1 ≤ d) := by
  induction hr generalizing i a b with
  | halt hl => exact (cannot_halt ht.sound hl).elim
  | @assign l u cs j t l' v n c d z hl hc hv hr ih =>
    change u = _ at he
    subst u
    rcases ht.legal hl hc with h|h
    · have hf := ih (h.update ha hv) (h.total ht hl hc) ha
      exact ⟨hf.1,fun hz => hf.2 (follow hz (h.step hl hc (by decide)))⟩
    have hb : 0 < b := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,h.2.2.2] at hv
      contradiction
    obtain ⟨hg,hz⟩ := h.total ht hl hc
    rw [divisions_step a hb.ne']
    exact ⟨(ih (h.update hb hv) hg (Nat.mod_lt a hb)).2 hz,
      fun h₀ => (h.no_boundary hl hc h₀).elim⟩
  | @branch l u cs p l' l'' n c d z hl hc hr ih =>
    change u = _ at he
    subst u
    rcases p.checks.eq_zero_or_pos with h|h
    · have hg : Total P (cond (p.value (pair i a b)) l' l'') i := by
        rw [constant_test h _ (pair i 5 3)]
        exact ht.branch hl hc (by decide) (by decide)
      have hf := ih rfl hg ha
      rw [h,zero_add]
      refine ⟨hf.1,fun hz => hf.2 ?_⟩
      rw [constant_test h _ (pair i 1 0)]
      exact follow hz (.branch hl hc)
    rcases b.eq_zero_or_pos with rfl|hb
    · rw [divisions_zero]
      omega
    have hf := (ih rfl (ht.branch hl hc (by omega) hb) ha).1
    omega

theorem time (ht : Total P l i) (hb : 0 < b) (ha : b < a)
    (hr : Run P (l,pair i a b) n c d z) :
    divisions a b ≤ c ∧ divisions a b ≤ d ∧ 2*divisions a b ≤ n ∧
      (Boundary P l i → 2*divisions a b+1 ≤ n) := by
  obtain ⟨hc,hn⟩ := assignments hr rfl ht.sound hb ha
  obtain ⟨hd,he⟩ := tests hr rfl ht ha
  exact ⟨hc,hd,by omega,fun h => by have := he h; omega⟩

end ShortGCD.TwoRegisters
