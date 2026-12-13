module

public import ShortGCD.Streaming.Prefix

@[expose] public section

/-! # A lower bound even when the final entry is 1

Fix any positive register count and any larger stream length.
For each n we give a single stream of this length requiring more
than n remainder calls before reading its last entry. The same
stream works for all correct deterministic programs.
-/

namespace ShortGCD.Streaming.Lower

open Primitive (Store)

variable {m k n B H d : ℕ}

variable {ι : Type} {P : ι → Instruction k ι} {l j : ι} {s v : Store k}
variable {xs ys : List ℕ} {t a b z : ℕ}

theorem unique (h₁ : run P n l s xs = some a) (h₂ : run P t l s xs = some b) : a = b := by
  induction n generalizing l s xs t with
  | zero => simp [run] at h₁
  | succ n ih =>
    cases t with
    | zero => simp [run] at h₂
    | succ t =>
      rw [run] at h₁ h₂
      cases hl : P l with
      | read i r l' =>
        cases xs with
        | nil => rw [hl] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)
        | cons => rw [hl] at h₁ h₂; exact ih h₁ h₂
      | branch i yes no =>
        cases hi : s i <;> simp only [hl,hi] at h₁ h₂
        · contradiction
        · exact ih h₁ h₂
      | rem r i j l' =>
        simp only [hl] at h₁ h₂
        split at h₁
        · split at h₁
          · contradiction
          next hx hy hz =>
            simp only [hx,hy,hz,ite_false] at h₂
            exact ih h₁ h₂
        · contradiction

theorem Front.resume (hf : Front P l s xs n j v)
    (h : ∃ t, run P t l s (xs ++ ys) = some z) :
    ∃ t, run P t j v ys = some z := by
  induction hf with
  | ready => exact h
  | read hl _ ih =>
    obtain ⟨_ | t,ht⟩ := h
    · simp [run] at ht
    exact ih ⟨t,by simpa only [run,hl,List.cons_append] using ht⟩
  | branch hl hi _ ih =>
    obtain ⟨_ | t,ht⟩ := h
    · simp [run] at ht
    exact ih ⟨t,by simpa only [run,hl,hi] using ht⟩
  | rem hl hi hb hz _ ih =>
    obtain ⟨_ | t,ht⟩ := h
    · simp [run] at ht
    exact ih ⟨t,by simpa only [run,hl,hi,hb,hz,ite_false] using ht⟩

theorem cut (h : run P t l s (xs ++ [z]) = some a) :
    ∃ c j v, Front P l s xs c j v ∧ c + xs.length + 2 ≤ t := by
  induction t generalizing l s xs with
  | zero => simp [run] at h
  | succ t ih =>
    rw [run] at h
    cases hl : P l with
    | read i r l' =>
      rw [hl] at h
      cases xs with
      | nil =>
        refine ⟨_,_,_,.ready hl,?_⟩
        cases t
        · simp [run] at h
        · simp
      | cons x xs =>
        obtain ⟨c,j,v,hf,hc⟩ := ih (l:=l') (s:=Function.update s r (some x)) (xs:=xs) h
        exact ⟨_,_,_,.read hl hf,by simp only [List.length_cons]; omega⟩
    | branch i yes no =>
      cases hi : s i <;> simp only [hl,hi] at h
      · contradiction
      · obtain ⟨c,j,v,hf,hc⟩ := ih h
        exact ⟨_,_,_,.branch hl hi hf,hc.trans (Nat.le_succ _)⟩
    | rem r i j l' =>
      simp only [hl] at h
      split at h
      · split at h
        · contradiction
        next hx hy hz =>
          obtain ⟨c,j,v,hf,hc⟩ := ih h
          exact ⟨_,_,_,.rem hl hx hy hz hf,by omega⟩
      · contradiction

/-- Correctness only on positive streams of the prescribed length. -/
def Correct (N : ℕ) (P : ι → Instruction k ι) (l : ι) : Prop :=
  ∀ (a : ℕ) (xs : List ℕ), xs.length + 1 = N → 0 < a → (∀ b ∈ xs, 0 < b) →
    ∃ t, run P t l (blank a) xs = some (xs.foldl Nat.gcd a)

lemma answer_eq (x : Point (m+1)) (z : ℕ) :
    answer x z = (rest x ++ [z]).foldl Nat.gcd (x 0) := by
  simp [answer,List.ofFn_succ,rest]

lemma positive_list {x : Point (m+1)} (hx : ∀ i, 0 < x i) (hz : 0 < z) :
    ∀ b ∈ rest x ++ [z], 0 < b := by
  intro b hb
  rcases List.mem_append.mp hb with hb|hb
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact hx _
  · exact (List.mem_singleton.mp hb).symm ▸ hz

lemma Correct.at_last (hc : Correct (m+2) P l) {x : Point (m+1)} (hx : ∀ i, 0 < x i)
    (hz : 0 < z) (hf : Front P l (blank (x 0)) (rest x) n j v)
    {i r l'} (hr : P j = .read i r l') :
    ∃ t, run P t l' (Function.update v r (some z)) [] = some (answer x z) := by
  obtain ⟨_ | t,ht⟩ := hf.resume (hc (x 0) (rest x ++ [z]) (by simp [rest]) (hx 0) (positive_list hx hz))
  · simp [run] at ht
  exact ⟨t,by simpa only [run,hr,answer_eq] using ht⟩

/-- For k+1 registers and any fixed length m+2 exceeding k+1,
one prefix forces more than n remainders before the final read,
even when that read supplies 1. -/
theorem last_one (hk : k ≤ m) (n : ℕ) :
    ∃ x : Point (m+1), (∀ i, 0 < x i ∧ x i ≤ cap (m+1) n) ∧
      answer x 1 = 1 ∧
      ∀ (ι : Type) (P : ι → Instruction (k+1) ι) l, Correct (m+2) P l →
        ∀ t z, run P t l (blank (x 0)) (rest x ++ [1]) = some z →
        ∃ c j v, Front P l (blank (x 0)) (rest x) c j v ∧ n < c ∧ c+m+2 ≤ t := by
  obtain ⟨x,d,hx,hd,_,h⟩ := overwrite hk n
  refine ⟨x,hx,by simp [answer],?_⟩
  intro ι P l hc t z ht
  obtain ⟨c,j,v,hf,hc'⟩ := cut ht
  refine ⟨c,j,v,hf,?_,by simpa [rest] using hc'⟩
  by_contra! hn
  obtain ⟨y,w,i,r,l',hy,hg,hr,he,ha⟩ := h ι P l j v c hn hf
  obtain ⟨_,h₁⟩ := hc.at_last (fun i => (hx i).1) hd hf hr
  obtain ⟨_,h₂⟩ := hc.at_last (fun i => (hy i).1) hd hg hr
  rw [he d] at h₁
  exact ha (unique h₁ h₂)

/-- Choosing depth from a prescribed bound on every input. -/
def base (m : ℕ) := (m+8)^(2*(m+1))

def depth (m A : ℕ) := Nat.log (12+4*m) (Nat.log (base m) A)

theorem cap_depth {A : ℕ} (h : base m ≤ A) : cap m (depth m A) ≤ A := by
  let n := depth m A
  let B := bound m n
  have hb : 2 ≤ B := le_trans (by omega) (bound_large m n)
  have he : B+2 ≤ B^2 := by nlinarith
  have hp : 1 ≤ Nat.log (base m) A :=
    Nat.le_log_of_pow_le (by unfold base; exact one_lt_pow₀ (by omega) (by positivity))
      (by simpa using h)
  have hA : 0 < A := lt_of_lt_of_le (by unfold base; positivity) h
  have ht : (12+4*m)^n ≤ Nat.log (base m) A := Nat.pow_log_le_self _ (by omega)
  calc
    _ ≤ (B^2)^m * B^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left he _) ((Nat.le_succ _).trans he)
    _ = base m ^ ((12+4*m)^n) := by
      rw [← pow_succ,← pow_mul]
      unfold B bound base
      rw [← pow_mul,← pow_mul,mul_comm ((12+4*m)^n)]
    _ ≤ A := Nat.pow_le_of_le_log hA.ne' ht

/-- For every sufficiently large input limit A, the worst cost before
a final 1 exceeds an explicit double logarithm of A. -/
theorem log_log (hk : k ≤ m) (A : ℕ) (h : base (m+1) ≤ A) :
    ∃ x : Point (m+1), (∀ i, 0 < x i ∧ x i ≤ A) ∧
      ∀ (ι : Type) (P : ι → Instruction (k+1) ι) l, Correct (m+2) P l →
        ∀ t z, run P t l (blank (x 0)) (rest x ++ [1]) = some z →
        ∃ c j v, Front P l (blank (x 0)) (rest x) c j v ∧ depth (m+1) A < c ∧ c+m+2 ≤ t := by
  obtain ⟨x,hx,_,ht⟩ := last_one hk (depth (m+1) A)
  exact ⟨x,fun i => ⟨(hx i).1,(hx i).2.trans (cap_depth h)⟩,ht⟩

end ShortGCD.Streaming.Lower
