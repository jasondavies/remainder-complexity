module

public import ShortGCD.FixedSerial

@[expose] public section

/-! # Initialization and iteration in one fixed width

A constant number of positive forms suffices to start a block. Even if
the initial setup is very expensive it can be repeated for each required
form, then amortized over arbitrarily many blocks on a real input. The two
width bounds must be independent of the target rate.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset

variable {w v p k n : ℕ} {S T : Finset ℝ} {x y t : ℝ}

theorem Path.bound (h : Path w S k T) {a : ℝ} (hs : ∀ z ∈ S, z ≤ a) : ∀ z ∈ T, z ≤ a := by
  induction h with
  | drop ht => exact fun _ hz => hs _ (ht hz)
  | rem _ _ hy _ _ _ hl =>
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hl.le.trans (hs _ hy)
    · exact hs _ hz
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hs)
  | cost _ _ ih => exact ih hs

/-- Prepare any prescribed list of results by replaying the individual paths.
Keep the inputs and previously prepared results while preparing the next. -/
theorem Path.collect (hc : #S ≤ v) (ht : #T ≤ n)
    (h : ∀ z ∈ T, Path w S k {z}) :
    Path (w+v+n) S (#T * k) T := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty => simpa using (Path.drop (empty_subset S) (w := w+v+n))
  | @insert z T hz ih =>
    rw [card_insert_of_notMem hz] at ht ⊢
    rw [Nat.add_mul, one_mul]
    -- Prepare z first so that its one extra register can be charged to n.
    have hsmall : Path (w+v+#T) S (#T * k) T := by
      exact ih le_rfl (fun a ha => h a (mem_insert_of_mem ha))
    have h₁ := (h z (mem_insert_self ..)).retain S
    have h₂ := hsmall.retain {z}
    rw [Nat.add_comm (#T * k) k]
    refine ((h₁.width (v:=w+v+n) (by omega)).start (S:=S) (by simp)).trans
      (((h₂.width (by simp; omega)).start ?_).finish ?_)
    · rw [union_comm]
    · simp

theorem Path.collect_finite (hc : #S ≤ v) (ht : #T ≤ n)
    (h : ∀ z ∈ T, ∃ k, Path w S k {z}) :
    ∃ k, Path (w+v+n) S k T := by
  choose! f hf using h
  refine ⟨_,Path.collect (k := T.sup f) hc ht ?_⟩
  intro z hz
  exact (hf z hz).cost (le_sup (f := f) hz)

/-- An ordered pair of independent positive units. No upper bound on the ratio. -/
def Units (z x : ℝ) : Prop := 0 < x ∧ 0 < z ∧ Irrational (z/x)

/-- The setup for a given parameter, at a width independent of that parameter. -/
def Setup (w : ℕ) (t : ℝ) : Prop :=
  ∀ B : ℕ, ∃ x z : ℝ, Units z x ∧ z < x ∧
    ∀ a b : ℕ, a ≤ B → b ≤ B → 0 < a+b →
      ∃ k, Path w {1,t} k {(a:ℝ)*x+b*z}

/-- All the initial values are obtained from a bounded list of bounded forms.
The bounds on their coefficients and on the initial cost may be arbitrarily large. -/
def Starts (w B : ℕ) (z x : ℝ) (S : Finset ℝ) : Prop :=
  ∃ T : Finset ℝ, #T ≤ w ∧
    (∀ u ∈ T, ∃ a b : ℕ, a ≤ B ∧ b ≤ B ∧ 0 < a+b ∧ u = (a:ℝ)*x+b*z) ∧
    ∃ k, Path w T k S

/-- A state is a set of live register values with a distinguished positive unit.
The transition gives a new valid state with a much smaller unit. -/
def Block (w p : ℕ) : Prop :=
  ∃ (B k : ℕ) (ready : ℝ → Finset ℝ → Prop),
    (∀ z x, Units z x → z < x → ∃ S, Starts w B z x S ∧ ready x S) ∧
    (∀ x S, ready x S → 0 < x ∧ x ∈ S ∧
      ∃ y T, Path w S k T ∧ ready y T ∧ y * 2^(p*k+1) ≤ x)


private theorem iterate {ready : ℝ → Finset ℝ → Prop}
    (h : ∀ x S, ready x S → 0 < x ∧ x ∈ S ∧
      ∃ y T, Path w S k T ∧ ready y T ∧ y * 2^(p*k+1) ≤ x)
    (hr : ready x S) (m : ℕ) :
    ∃ z, Path w S (m*k) {z} ∧ 0 < z ∧ z * 2^(m*(p*k+1)) ≤ x := by
  induction m generalizing x S with
  | zero =>
    refine ⟨x,?_,(h _ _ hr).1,by simp⟩
    rw [zero_mul]
    exact .drop (singleton_subset_iff.mpr (h _ _ hr).2.1)
  | succ m ih =>
    obtain ⟨_,_,y,T,hy,hy',he⟩ := h _ _ hr
    obtain ⟨z,hz,hz',hzs⟩ := ih hy'
    refine ⟨z,?_,hz',?_⟩
    · rw [Nat.succ_mul,Nat.add_comm (m*k)]
      exact hy.trans hz
    · rw [Nat.succ_mul,pow_add,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hzs (by positivity)).trans he

/-- An arbitrarily costly finite setup plus a renewable block suffice.
The ability to produce just one requested form at a time is enough. -/
theorem Setup.efficient (hi : Setup v t) (ht : t ≤ 1) (hb : Block w p) :
    Efficient (v+2+w) p t := by
  obtain ⟨B,k,ready,start,step⟩ := hb
  obtain ⟨x,z,hzx,hl,hforms⟩ := hi B
  obtain ⟨S,⟨T,hT,hvalues,j,hstart⟩,hr⟩ := start z x hzx hl
  have hc : #({1,t} : Finset ℝ) ≤ 2 := by simpa using card_insert_le (1:ℝ) {t}
  obtain ⟨i,hi'⟩ := Path.collect_finite (w:=v) hc hT (by
    intro u hu
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hvalues u hu
    exact hforms a b ha hb hab)
  have h₀ := hi'.trans (hstart.width (by omega))
  have hx : x ≤ 1 := by
    refine h₀.bound ?_ _ (step _ _ hr).2.1
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact le_rfl
    · exact ht
  let m := p*(i+j+1)+1
  obtain ⟨u,hu,hup,hs⟩ := iterate step hr m
  refine ⟨_,u,h₀.trans (hu.width (by omega)),hup,lt_of_lt_of_le ?_ (hs.trans hx)⟩
  apply mul_lt_mul_of_pos_left _ hup
  apply pow_lt_pow_right₀ (by norm_num)
  dsimp [m]
  nlinarith

/-- A single source under the two real constructions. -/
theorem one_source_of_blocks (hi : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → Irrational t →
      UnboundedRate v t ∨ Setup v t)
    (hb : ∀ p : ℕ, Block w p) :
    ∃ W : ℕ, (∀ a b c z, TailSource.Executes W a b c z → z = Nat.gcd a b) ∧
      (∀ a b, ∃ c, TailSource.Executes W a b c (Nat.gcd a b)) ∧
      Sublogarithmic W := by
  apply one_source_of_reals (w:=v+2+w)
  intro t ht hir p
  rcases hi t ht hir with h | h
  · exact (h p).width (by omega)
  · exact h.efficient ht.2.le (hb p)

end ShortGCD.FixedRegister
