module

public import ShortGCD.Lucas.Fold
public import ShortGCD.Lucas.Strides

@[expose] public section

/-! # A bounded-register search on consecutive Lucas inputs

A zero accumulator marks the outward part of the search. On the
way back the accumulator is a positive sequence entry. The finite
transition rules do not mention any indices or the quotient.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

abbrev Pair := ℕ × ℕ

def turn (a : Pair) : Pair := if a.2 = 0 then a else (a.2,a.1%a.2)

theorem turn_large (hc : 0 < c) (hn : 4 ≤ n) :
    turn (pair c n) = pair c (n-1) := by
  have hm := mod_step hc (show 2 ≤ n-2 by omega)
  rw [Nat.sub_add_cancel (by omega),show n-2+1 = n-1 by omega] at hm
  simp only [turn,pair,ite_eq_right (pos hc (show 0 < n-1 by omega)).ne',hm,Nat.sub_sub]

lemma skip (hc : 0 < c) (hi : i+3 ≤ n) :
    turn^[i] (pair c n) = pair c (n-i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',ih (by omega),turn_large hc (by omega),Nat.sub_sub]

lemma clear_small (hc : 0 < c) (hn : 0 < n) (hi : n ≤ i+1) :
    turn^[i] (pair c n) = (1,0) := by
  induction i generalizing n with
  | zero => simp [show n = 1 by omega,pair]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases hl : 4 ≤ n
    · rw [turn_large hc hl]; exact ih (by omega) (by omega)
    have ht : turn (pair c 1) = pair c 1 := by simp [turn,pair]
    have h₂ : turn (pair c 2) = pair c 1 := by simp [turn,pair,Nat.mod_one]
    interval_cases n
    · rw [ht]; exact ih (by decide) (by omega)
    · rw [h₂]; exact ih (by decide) (by omega)
    · have h₃ : turn (pair c 3) = pair c 2 ∨ turn (pair c 3) = pair c 1 := by
        rw [turn,ite_eq_right (by simpa [pair] using hc.ne')]
        simp only [pair,show 3-1 = 2 by decide,mod_first]
        rcases (show 1 ≤ c from hc).eq_or_lt with e|e
        · simp [← e]
        · simp [Nat.mod_eq_of_lt e]
      rcases h₃ with h|h <;> rw [h] <;> exact ih (by decide) (by omega)

def start (a : Pair) : Pair :=
  let p := turn^[10] a
  if p.2 = 0 then p else a

def reduce (a d : Pair) (z : ℕ) :=
  shrink a.1 a.2 d.1 d.2 z

def finish (a : Pair) (z : ℕ) :=
  reduce a (turn^[3] a) (reduce a (turn^[6] a) z)

/-- The register values are a, b, d, e and z. Each pair uses two
registers. The counter in the relation counts passes through the
circuit, excluding the output pass. -/
inductive Run : Pair → Pair → Pair → Pair → ℕ → ℕ → ℕ → Prop
  | early {a b d e : Pair} (ha : a.2 = 0) : Run a b d e 0 0 a.1
  | last {a b d e : Pair} {z : ℕ} (ha : a.2 ≠ 0) (hz : 0 < z)
      (hl : (turn^[4] a).1 = d.1) : Run a b d e z 0 (finish a (reduce a e z))
  | rise {a b d e : Pair} {z t g : ℕ} (ha : a.2 ≠ 0) (hz : 0 < z)
      (hl : (turn^[4] a).1 ≠ d.1)
      (hr : Run d b e (jump a d) (reduce a e z) t g) : Run a b d e z (t+1) g
  | pivot {a b d e : Pair} {t g : ℕ} (ha : a.2 ≠ 0) (hf : ¬ Advance a b d e)
      (hr : Run a b d e (jump b e).1 t g) : Run a b d e 0 (t+1) g
  | down {a b d e : Pair} {t g : ℕ} (ha : a.2 ≠ 0) (hf : Advance a b d e)
      (hr : Run a d e (jump b e) 0 t g) : Run a b d e 0 (t+1) g


variable {u v h : ℕ}

lemma pair_gcd (c : ℕ) (hn : 0 < n) :
    Nat.gcd (pair c n).1 (pair c n).2 = 1 := by
  obtain _|n := n
  · omega
  exact gcd c n

lemma turns_gcd (a : Pair) (i : ℕ) :
    Nat.gcd (turn^[i] a).1 (turn^[i] a).2 = Nat.gcd a.1 a.2 := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,ih]
    unfold turn
    split
    · rfl
    dsimp
    rw [Nat.gcd_comm a.1, Nat.gcd_rec a.2 a.1, Nat.gcd_comm]

lemma reduce_spec (hc : 0 < c) (hn : k+1 ≤ n) (he : Entry c s z) :
    Entry c (max 1 (max k (2*s-k)/2)) (reduce (pair c n) (pair c (n-k)) z) := by
  have hx := shrink_spec hc (n-k-1) k he
  unfold pairStep at hx
  rw [show n-k-1+k = n-1 by omega,Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega : 1 ≤ n-k)] at hx
  exact hx

lemma frame (hc : 0 < c) (hs : Stride u v h) (hn : 2*u+v+2 ≤ n)
    (he : Entry c (u+v+2) z) :
    Entry c (u+2) (reduce (pair c n) (pair c (n-(u+v))) z) := by
  have := hs.bounds.2.2.1
  exact (reduce_spec hc (by omega : u+v+1 ≤ n) he).le (by omega)

lemma finish_spec (hc : 0 < c) (hn : 12 ≤ n) (he : Entry c 6 z) :
    finish (pair c n) z = 1 := by
  rw [finish,skip hc (by omega : 3+3 ≤ n),skip hc (by omega : 6+3 ≤ n)]
  have h₃ : Entry c 3 _ := reduce_spec hc (by omega : 6+1 ≤ n) he
  have h₁ : Entry c 1 _ := reduce_spec hc (by omega : 3+1 ≤ n) h₃
  obtain ⟨i,hi,hl,he'⟩ := h₁
  rw [he',show i = 1 by omega]
  rfl

lemma Entry.pos (hc : 0 < c) (h : Entry c n x) : 0 < x := by
  obtain ⟨_,hi,_,rfl⟩ := h
  exact Lucas.pos hc hi

/-- After turning around, one pass per previous stride suffices. -/
theorem returning (hc : 0 < c) (hs : Stride u v h) (hn : 2*u+v+2 ≤ n)
    (b : Pair) (he : Entry c (u+v+2) z) :
    Run (pair c n) b (pair c (n-u)) (pair c (n-(u+v))) z h 1 := by
  induction hs generalizing n z with
  | base =>
    have hz := finish_spec hc (show 12 ≤ n by omega) (frame hc Stride.base hn he)
    rw [← hz]
    apply Run.last (pos hc (show 0 < n-1 by omega)).ne' (he.pos hc)
    rw [skip hc (by omega : 4+3 ≤ n)]
  | @grow u v h hs ih =>
    obtain ⟨_,hu,_,_,_,_,_⟩ := hs.bounds
    apply Run.rise (pos hc (show 0 < n-1 by omega)).ne' (he.pos hc)
    · rw [skip hc (by omega : 4+3 ≤ n)]
      exact (strict hc (show 3 ≤ n-4 by omega) (show n-(u+v) < n-4 by omega)).ne'
    rw [recover hc hs.grow hn,show n-(u+v+u) = n-(u+v)-u by omega]
    apply ih (by omega)
    rw [Nat.sub_sub n (u+v) u]
    exact frame hc hs.grow hn he

lemma height (hs : Stride u v h) (hn : 2*u+v+2 ≤ n) :
    h < 2*(Nat.log 2 n+1) := by
  have he := hs.bounds.2.2.2.2.2.2
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_contra! ht
  have hx := (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans he
  rw [Nat.mul_comm 2, pow_mul,pow_two] at hx
  exact hx.not_gt (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))

theorem outward {u v h : ℕ} (hc : 0 < c) (hs : Stride u v h) (hn : 2*u+v+2 ≤ n) :
    ∃ t, t+h ≤ 4*(Nat.log 2 n+1) ∧
      Run (pair c n) (pair c (n-v)) (pair c (n-u)) (pair c (n-(u+v))) 0 t 1 := by
  have ha := (pos hc (show 0 < n-1 by omega)).ne'
  by_cases hr : Ready c n u v
  · obtain ⟨hl,he⟩ := (boundary hc hs hn).1 hr
    obtain ⟨t,ht,hf⟩ := outward hc hs.grow hl
    refine ⟨t+1,by omega,Run.down ha hr ?_⟩
    rw [he]
    exact hf
  · have hg := (boundary hc hs hn).2 hr
    have hh := height hs hn
    refine ⟨h+1,by omega,Run.pivot ha hr ?_⟩
    rw [seed hc hs hn]
    exact returning hc hs hn _ ((Entry.self c (by omega : 0 < n-(2*u+v))).le (by omega))
termination_by n-u
decreasing_by have := hs.bounds.1; omega


theorem search (hc : 0 < c) (hn : 0 < n) :
    ∃ t, t ≤ 4*(Nat.log 2 n+1) ∧ Run (start (pair c n))
      (turn^[2] (pair c n)) (turn^[4] (pair c n)) (turn^[6] (pair c n)) 0 t 1 := by
  unfold start
  dsimp only
  by_cases ht : (turn^[10] (pair c n)).2 = 0
  · have hg := (turns_gcd (pair c n) 10).trans (pair_gcd c hn)
    rw [ht,Nat.gcd_zero_right] at hg
    rw [ite_eq_left ht,← hg]
    exact ⟨0,Nat.zero_le _,Run.early ht⟩
  have hl : 12 ≤ n := by
    by_contra! h
    exact ht (by rw [clear_small hc hn (by omega : n ≤ 10+1)])
  rw [ite_eq_right ht,skip hc (by omega : 2+3 ≤ n),skip hc (by omega : 4+3 ≤ n),
    skip hc (by omega : 6+3 ≤ n)]
  exact outward hc Stride.base (by omega : 2*4+2+2 ≤ n)

end ShortGCD.Lucas
