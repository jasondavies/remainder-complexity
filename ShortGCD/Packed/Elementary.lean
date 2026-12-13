module

public import ShortGCD.Packed.Factor

@[expose] public section

/-! # Fifteen elementary integer operations suffice

A wire denotes a function of the input. Reusing a wire is free.
Each step chooses its two operands once for the whole input interval.
All constants, inputs, outputs and intermediate values are bounded.
-/

namespace ShortGCD.Packed.Elementary

abbrev Wire := ℕ → ℕ

inductive Gate (R U : ℕ) (f g : Wire) : Wire → Prop
  | add (h : ∀ x ≤ R, f x + g x ≤ U) : Gate R U f g (fun x => f x + g x)
  | sub (h : ∀ x ≤ R, g x ≤ f x) : Gate R U f g (fun x => f x - g x)
  | mul (h : ∀ x ≤ R, f x * g x ≤ U) : Gate R U f g (fun x => f x * g x)
  | div (h : ∀ x ≤ R, 0 < g x) : Gate R U f g (fun x => f x / g x)

inductive Run (R U : ℕ) (A : Set Wire) : ℕ → Set Wire → Prop
  | start (h : ∀ f ∈ A, ∀ x ≤ R, f x ≤ U) : Run R U A 0 A
  | step {n B f g z} : Run R U A n B → f ∈ B → g ∈ B → Gate R U f g z →
      Run R U A (n+1) (insert z B)
  | drop {n B C} : Run R U A n B → C ⊆ B → Run R U A n C

variable {R U n T L : ℕ} {A B : Set Wire} {f g z : Wire} {q : Constants}

theorem Run.bound (h : Run R U A n B) : ∀ f ∈ B, ∀ x ≤ R, f x ≤ U := by
  induction h with
  | start h => exact h
  | drop _ sub ih => exact fun f hf => ih f (sub hf)
  | step _ hf _ hg ih =>
    rintro a (rfl|ha) x hx
    · cases hg with
      | add h | mul h => exact h x hx
      | sub => exact (Nat.sub_le ..).trans (ih _ hf x hx)
      | div => exact (Nat.div_le_self ..).trans (ih _ hf x hx)
    exact ih _ ha x hx

theorem Run.rem (h : Run R U A n B) (hf : f ∈ B) (hg : g ∈ B)
    (hp : ∀ x ≤ R, 0 < g x) :
    Run R U A (n+3) (insert (fun x => f x % g x) B) := by
  have h₁ := h.step hf hg (.div hp)
  have h₂ := h₁.step (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hg)
    (.mul (fun x hx => (Nat.div_mul_le_self ..).trans (h.bound _ hf x hx)))
  have h₃ := h₂.step (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))
    (Set.mem_insert _ _) (.sub (fun x _ => Nat.div_mul_le_self ..))
  apply h₃.drop
  refine Set.insert_subset ?_ (fun _ hh => Or.inr (Or.inr (Or.inr hh)))
  exact Or.inl (funext fun x => Nat.mod_eq_sub_div_mul ..)

def lit (a : ℕ) : Wire := fun _ => a

def inputs (q : Constants) : Set Wire :=
  insert id (lit '' (q.entries : Set ℕ))

def Computes (R U n : ℕ) (A : Set Wire) (g : Wire) :=
  ∃ B, Run R U A n B ∧ ∃ f ∈ B, ∀ x ≤ R, f x = g x

/-- Two subtractions and three remainders precede the final rounding.
Each remainder uses one division, one multiplication and one subtraction. -/
theorem factor (h : q.Valid T L U) :
    Computes (T*L) (3*U) 15 (inputs q) (Nat.gcd T) := by
  have hD := h.fit q.D (by simp [Constants.entries])
  have hB := h.fit q.B (by simp [Constants.entries])
  have hE := h.fit q.E (by simp [Constants.entries])
  have h₀ : Run (T*L) (3*U) (inputs q) 0 (inputs q) := by
    apply Run.start
    rintro f (rfl|⟨a,ha,rfl⟩) x hx
    · exact (hx.trans h.large.le).trans (by omega)
    exact (h.fit _ ha).trans (by omega)
  have avail (a : ℕ) (ha : a ∈ q.entries) : lit a ∈ inputs q := Or.inr ⟨a,ha,rfl⟩
  have hd := avail q.D (by simp [Constants.entries])
  have ha := avail q.A (by simp [Constants.entries])
  have hb := avail q.B (by simp [Constants.entries])
  have hs := avail q.S (by simp [Constants.entries])
  have he := avail q.E (by simp [Constants.entries])
  have h₁ := h₀.step hd (show id ∈ inputs q from Or.inl rfl)
    (.sub (fun _ hx => hx.trans h.large.le))
  have h₂ := h₁.rem (Set.mem_insert_of_mem _ ha) (Set.mem_insert _ _)
    (fun x hx => Nat.sub_pos_of_lt (hx.trans_lt h.large))
  have h₃ := h₂.rem (Set.mem_insert _ _) (by repeat' first | exact hs | apply Set.mem_insert_of_mem)
    (fun _ _ => h.pos)
  have hF (x : ℕ) : q.frac x < q.D := (Nat.mod_lt _ h.pos).trans_le h.multiple
  have h₄ := h₃.step (by repeat' first | exact hd | apply Set.mem_insert_of_mem) (Set.mem_insert _ _)
    (.sub (fun x _ => (hF x).le))
  have h₅ := h₄.rem (by repeat' first | exact hb | apply Set.mem_insert_of_mem) (Set.mem_insert _ _)
    (fun x _ => Nat.sub_pos_of_lt (hF x))
  have hn (x : ℕ) : q.numerator x ≤ U := (Nat.mod_le ..).trans hB
  have h₆ := h₅.step (Set.mem_insert _ _) (Set.mem_insert _ _)
    (.add (fun x _ => show q.numerator x + q.numerator x ≤ 3*U by have := hn x; omega))
  have h₇ := h₆.step (Set.mem_insert _ _)
    (by repeat' first | exact he | apply Set.mem_insert_of_mem)
    (.add (fun x _ => show q.numerator x + q.numerator x + q.E ≤ 3*U by have := hn x; omega))
  have h₈ := h₇.step
    (by repeat' first | exact he | apply Set.mem_insert_of_mem)
    (by repeat' first | exact he | apply Set.mem_insert_of_mem)
    (.add (fun _ _ => show q.E + q.E ≤ 3*U by omega))
  have h₉ := h₈.step (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _) (.div fun _ _ => show 0 < q.E+q.E by have := h.denom; omega)
  refine ⟨_,h₉,_,Set.mem_insert _ _,fun x hx => ?_⟩
  change (q.numerator x + q.numerator x + q.E)/(q.E+q.E) = _
  simpa only [Constants.recover,two_mul] using h.exact x hx

/-- The same five constants and the same operations work over the entire interval. -/
theorem fifteen {s : Finset ℕ} {P : ℕ} (h : Pool P s) (hp : 1024 ≤ P) :
    ∃ (q : Constants) (U : ℕ), U < 2^(P^20) ∧
      Computes (modulus s * 2^(P^4)) U 15 (inputs q) (Nat.gcd (modulus s)) := by
  obtain ⟨q,hq⟩ := h.packed_constants hp
  exact ⟨q,_,pack_room hp,factor hq⟩

end ShortGCD.Packed.Elementary
