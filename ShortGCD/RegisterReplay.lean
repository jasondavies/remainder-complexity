module

public import ShortGCD.TransitionCount

@[expose] public section

/-! # Replaying a run after changing the largest register

A computation from data bounded by M uses only values in [0,M].
Replace every occurrence of M by M plus any multiple of M!.
All zero tests and all remainders with defined operands still agree,
so every converging run can be replayed, even with nondeterminism.
-/

namespace ShortGCD.Register

variable {k : ℕ} {ι : Type} {P : ι → Line k ι}
variable {M n j c d x y z : ℕ} {l : ι} {u : Fin k → ℕ}

structure Preserves (M : ℕ) (f : ℕ → ℕ) : Prop where
  zero : ∀ x ≤ M, f x = 0 ↔ x = 0
  rem : ∀ x ≤ M, ∀ y ≤ M, 0 < y → f (x%y) = f x % f y

variable {f : ℕ → ℕ}

theorem Preserves.test (h : Preserves M f) (hu : ∀ i, u i ≤ M) (t : Test k) :
    t.value (f ∘ u) = t.value u := by
  cases t with
  | tt | ff => rfl
  | eq0 i => simp only [Test.value,Function.comp_apply,h.zero _ (hu i)]

theorem Preserves.term (h : Preserves M f) (hu : ∀ i, u i ≤ M)
    {t : Term k} (hv : t.value u = some x) : t.value (f ∘ u) = some (f x) ∧ x ≤ M := by
  cases t with
  | reg i =>
    simp only [Term.value,Option.some.injEq] at hv
    subst x
    exact ⟨rfl,hu i⟩
  | rem i j =>
    rw [Term.value] at hv
    split at hv
    · contradiction
    next hy =>
      obtain rfl := Option.some.inj hv
      simp only [Term.value,Function.comp_apply,h.zero _ (hu j),ite_eq_right hy,
        h.rem _ (hu i) _ (hu j) (Nat.pos_of_ne_zero hy),true_and]
      exact (Nat.mod_le ..).trans (hu i)

theorem Run.replay (h : Run P (l,u) j c d z) (hf : Preserves M f) (hu : ∀ i, u i ≤ M) :
    Run P (l,f ∘ u) j c d (f z) := by
  generalize he : (l,u) = s at h
  induction h generalizing l u with
  | halt hl hv =>
    cases he
    exact .halt hl (hf.term hu hv).1
  | @assign _ u _ i t _ v _ _ _ _ hl hc hv _ ih =>
    cases he
    obtain ⟨ht,hm⟩ := hf.term hu hv
    apply Run.assign hl hc ht
    have he : Function.update (f ∘ u) i (f v) = f ∘ Function.update u i v := by
      funext r
      by_cases h : r = i <;> simp [h]
    rw [he]
    exact ih (fun r => by by_cases h : r = i <;> simp [h,hu,hm]) rfl
  | branch hl hc _ ih =>
    cases he
    apply Run.branch hl hc
    rw [hf.test hu]
    exact ih hu rfl

theorem Halts.replay (h : Halts P (l,u) c z) (hf : Preserves M f) (hu : ∀ i, u i ≤ M) :
    Halts P (l,f ∘ u) c (f z) := by
  obtain ⟨_,_,hr⟩ := h.run
  exact (hr.replay hf hu).halts

theorem Halts.scale (h : Halts P (l,u) c z) (hn : 0 < n) :
    Halts P (l,fun i => n*u i) c (n*z) := by
  let M := Finset.univ.sup u
  have hu : ∀ i, u i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  apply h.replay (f:=fun x => n*x) _ hu
  exact ⟨fun x _ => by simp [hn.ne'],fun x _ y _ _ => (Nat.mul_mod_mul_left ..).symm⟩

def stretch (M n x : ℕ) := if x = M then M + n * M.factorial else x

theorem stretch_preserves (hM : 0 < M) (n : ℕ) : Preserves M (stretch M n) := by
  constructor
  · intro x _
    unfold stretch
    split <;> omega
  intro x hx y hy hp
  have ht := Nat.mod_lt x hp
  rw [stretch,ite_eq_right (by omega : x%y ≠ M)]
  rcases hx.eq_or_lt with rfl|hx
  · rcases hy.eq_or_lt with rfl|hy
    · simp
    have hd := Nat.dvd_factorial hp hy.le
    rw [stretch,ite_eq_left rfl,stretch,ite_eq_right hy.ne]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd n),Nat.add_zero,Nat.mod_mod]
  · rcases hy.eq_or_lt with rfl|hy
    · simp only [stretch,ite_eq_right hx.ne,ite_true,Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt (show x < y + n*y.factorial by omega)]
    simp only [stretch,ite_eq_right hx.ne,ite_eq_right hy.ne]

end ShortGCD.Register
