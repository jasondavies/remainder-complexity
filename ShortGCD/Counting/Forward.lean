module

public import ShortGCD.Counting.Branches
public import ShortGCD.Counting.Merge
public import ShortGCD.Counting.Labels

@[expose] public section

/-! # One chain suffices for the forward labels

The smaller of the two operand histories is selected at every step.
The label product is within a factor 8^d of the price on that chain,
even when the unrolled expression has exponentially many leaves.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Expr

noncomputable def price (G : Finset Point) (x : Point) : Expr → ℕ
  | a | b => 1
  | rem u v =>
      charge G u v x * smaller (u.cell G x) (v.cell G x) (u.price G x) (v.price G x)

noncomputable def joint (G : Finset Point) (u v : Expr) (x : Point) : ℕ :=
  smaller (u.cell G x) (v.cell G x) (u.price G x) (v.price G x)

variable {G : Finset Point} {u v : Expr} {n X : ℕ}

lemma selected_cost (S T : Finset Point) {a b : Labels n} {A B M : ℕ}
    (ha : weight a ≤ M * A) (hb : weight b ≤ M * B) :
    weight (smaller S T a b) ≤ M * smaller S T A B := by
  unfold smaller
  split
  · exact ha
  · exact hb

/-- A length-n record for the entire history of a depth-at-most-n
expression. Equal records entail equal histories. -/
theorem encode (hG : ∀ x ∈ G, Box X x) (u : Expr) (hn : u.depth ≤ n) :
    ∃ a : Point → Labels n, Determines G u a ∧
      ∀ x ∈ G, u.Strict x → weight (a x) ≤ 8 ^ n * u.price G x := by
  induction u generalizing n with
  | a | b =>
    refine ⟨fun _ _ => 0, fun _ _ _ _ _ _ _ => rfl, fun x _ _ => ?_⟩
    simp [weight, Modulus.Transfer.qProd, price]
    exact one_le_pow₀ (by norm_num)
  | rem u v ihu ihv =>
    cases n with
    | zero => simp [depth] at hn
    | succ n =>
      simp only [depth, Nat.succ_le_succ_iff, max_le_iff] at hn
      obtain ⟨a, ha, hca⟩ := ihu hn.1
      obtain ⟨b, hb, hcb⟩ := ihv hn.2
      let t (x : Point) := tag (u.cell G x) (v.cell G x)
      let code (x : Point) := smaller (u.cell G x) (v.cell G x) (a x) (b x)
      refine ⟨fun x => Fin.cons (t x + 4 * digit G u v x) (code x), ?_, ?_⟩
      · intro x hx y hy hs hs' he
        obtain ⟨he1, he2⟩ := cons_inj he
        have tx : t x < 4 := tag_lt _ _
        have ty : t y < 4 := tag_lt _ _
        have ht : t x = t y := by omega
        have hd : digit G u v x = digit G u v y := by omega
        obtain ⟨hu, hv⟩ := join_determines hG ha hb hx hy hs.1 hs'.1 hs.2.1 hs'.2.1 ht he2
        exact decode_digit hx hy hs hs' hu hv hd
      · intro x hx hs
        have ht : t x < 4 := tag_lt _ _
        have hd := digit_cost (G := G) hs
        have hh : 1 + (t x + 4 * digit G u v x) ≤ 8 * charge G u v x := by omega
        have hw := selected_cost (u.cell G x) (v.cell G x) (hca x hx hs.1) (hcb x hx hs.2.1)
        rw [weight_cons, price, pow_succ]
        exact (Nat.mul_le_mul hh hw).trans_eq (by ring)

/-- Joining any two nodes needs just a single additional field with
four possible values. -/
theorem encode_pair (hG : ∀ x ∈ G, Box X x) (hu : u.depth ≤ n) (hv : v.depth ≤ n) :
    ∃ a : Point → Labels (n+1),
      (∀ x ∈ G, ∀ y ∈ G, u.Strict x → u.Strict y → v.Strict x → v.Strict y →
        a x = a y → u.hist x = u.hist y ∧ v.hist x = v.hist y) ∧
      ∀ x ∈ G, u.Strict x → v.Strict x →
        weight (a x) ≤ 4 * 8 ^ n * joint G u v x := by
  obtain ⟨a, ha, hca⟩ := encode hG u hu
  obtain ⟨b, hb, hcb⟩ := encode hG v hv
  refine ⟨fun x => Fin.cons (tag (u.cell G x) (v.cell G x))
      (smaller (u.cell G x) (v.cell G x) (a x) (b x)), ?_, ?_⟩
  · intro x hx y hy hux huy hvx hvy he
    exact join_determines hG ha hb hx hy hux huy hvx hvy (cons_inj he).1 (cons_inj he).2
  · intro x hx hux hvx
    rw [weight_cons, mul_assoc 4]
    have h := tag_lt (u.cell G x) (v.cell G x)
    exact Nat.mul_le_mul (by omega) (selected_cost _ _ (hca x hx hux) (hcb x hx hvx))

end Expr
end ShortGCD.Counting
