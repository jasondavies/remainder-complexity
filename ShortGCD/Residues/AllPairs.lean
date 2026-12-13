module

public import ShortGCD.Residues.Rigidity

@[expose] public section

/-! # Exact formulas including zeros, ties and either input order -/

namespace ShortGCD

open TotalGuess

lemma Reach.swap {F : Finset RemFact} {a b z : ℕ} (h : Reach F a b z) : Reach F b a z := by
  induction h with
  | left => exact .right
  | right => exact .left
  | step e _ _ hx hy => exact .step e hx hy

lemma Cert.CertifiesGcd.swap {U : Cert} {a b : ℕ} (h : U.CertifiesGcd a b) :
    U.CertifiesGcd b a := by
  obtain ⟨hs,⟨hf,h0,h1⟩,hr,hm⟩ := h
  refine ⟨hs,⟨fun f e => ⟨(hf f e).1.swap,(hf f e).2.swap⟩,
    fun p e => (h0 p e).swap,fun p e => (h1 p e).swap⟩,?_,?_⟩
  · rw [Nat.gcd_comm]; exact hr.swap
  · intro π hπ
    rw [Nat.gcd_comm,hm _ hπ,Nat.gcd_comm (π a)]

theorem callsGcd_symm (a b : ℕ) : callsGcd a b = callsGcd b a := by
  unfold callsGcd
  congr 1
  ext k
  exact ⟨fun ⟨U,h,h1,hc⟩ => ⟨U,h.swap,h1,hc⟩,fun ⟨U,h,h1,hc⟩ => ⟨U,h.swap,h1,hc⟩⟩

theorem Book.all_pairs (a b : ℕ) :
    Book.callsGcd a b =
      (if a = b then 0 else min (divisions (max a b) (min a b)) (G a b+2)) ∧
    Book.callsRemGcd a b = (if Nat.Coprime a b then G a b else Book.callsGcd a b) ∧
    Book.callsCoprimeness a b = Book.callsRemGcd a b := by
  refine ⟨?_,?_,Book.callsCoprimeness_eq_callsRemGcd ..⟩
  · rw [Book.callsGcd_eq]
    split
    next he => subst b; exact callsGcd_self _
    next he =>
      rcases lt_or_gt_of_ne he with h|h
      · rw [max_eq_right h.le,min_eq_left h.le,callsGcd_symm,G_symm]
        rcases a.eq_zero_or_pos with rfl|ha
        · simp [callsGcd_zero_right]
        · exact ShortGCD.callsGcd_exact h ha
      · rw [max_eq_left h.le,min_eq_right h.le]
        rcases b.eq_zero_or_pos with rfl|hb
        · simp [callsGcd_zero_right]
        · exact ShortGCD.callsGcd_exact h hb
  · rw [Book.callsRemGcd_eq,Book.callsGcd_eq]
    split
    · exact callsRemGcd_eq_G (by assumption)
    · exact callsRemGcd_eq_callsGcd (by assumption)

/-- Content is irrelevant in the absence of a one-test. -/
theorem Book.scale {g : ℕ} (hg : 0 < g) (a b : ℕ) :
    Book.callsGcd (g*a) (g*b) = Book.callsGcd a b := by
  have hd (x y : ℕ) : divisions (g*x) (g*y) = divisions x y := by
    induction y,x using Nat.gcd.induction with
    | H0 x => simp
    | H1 y x hy ih =>
      rw [divisions_step _ (Nat.mul_pos hg hy).ne',Nat.mul_mod_mul_left,ih,divisions_step _ hy.ne']
  rw [(all_pairs ..).1,(all_pairs a b).1,G_scale _ _ hg,
    Nat.mul_max_mul_left,Nat.mul_min_mul_left,hd]
  simp only [mul_right_inj' hg.ne']

end ShortGCD
