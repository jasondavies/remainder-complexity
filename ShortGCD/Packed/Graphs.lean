module

public import ShortGCD.Composition

@[expose] public section

/-! # Productive graphs with unrestricted operands

Both the instructions and the computed values are stored newest first.
On a nonempty graph the output is the result of the last call.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Graph

abbrev Code := List (ℕ × ℕ)

inductive Run (a b : ℕ) : Code → List ℕ → Prop
  | start : Run a b [] [a,b]
  | step {c v i j x y} : Run a b c v → v[i]? = some x → v[j]? = some y →
      0 < y → y < x → 0 < x%y → x%y ∉ v → Run a b ((i,j)::c) (x%y::v)

variable {a b i j k K n z : ℕ} {c : Code} {v : List ℕ} {T : Finset ℕ}

lemma Run.len (h : Run a b c v) : v.length = c.length+2 := by
  induction h <;> simp [*]

lemma Run.derivation (h : Run a b c v) : Derives {a,b} c.length v.toFinset := by
  induction h with
  | start => simp; exact .refl _
  | step _ hi hj hp _ _ _ ih =>
    rw [List.toFinset_cons]
    exact .step ih (List.mem_toFinset.mpr (List.mem_of_getElem? hi))
      (List.mem_toFinset.mpr (List.mem_of_getElem? hj)) hp

lemma compress (h : Derives {a,b} n T) :
    ∃ c v, Run a b c v ∧ c.length ≤ n ∧ ∀ z ∈ T, 0 < z → z ∈ v := by
  induction h with
  | refl =>
    exact ⟨[],[a,b],.start,le_rfl,by simp⟩
  | @step T n x y _ hx hy hp ih =>
    obtain ⟨c,v,hc,hn,hv⟩ := ih
    by_cases hu : 0 < x%y ∧ x%y ∉ v
    · have hlt : y < x := by
        rcases lt_trichotomy x y with hlt|rfl|hlt
        · rw [Nat.mod_eq_of_lt hlt] at hu
          exact (hu.2 (hv _ hx hu.1)).elim
        · simp at hu
        · exact hlt
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (hv x hx (hp.trans hlt))
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (hv y hy hp)
      refine ⟨_,_,hc.step hi hj hp hlt hu.1 hu.2,Nat.succ_le_succ hn,fun z hz hz' => ?_⟩
      rw [List.mem_cons]
      exact (mem_insert.mp hz).imp_right fun hu => hv _ hu hz'
    · refine ⟨_,_,hc,hn.trans (Nat.le_succ _),fun z hz hz' => ?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · by_contra h'; exact hu ⟨hz',h'⟩
      exact hv _ hz hz'

def Hit (c : Code) (a b : ℕ) := ∃ v, Run a b c (1::v)

lemma Run.lower (h : Run a b c v) (hz : Nat.gcd a b ∈ v) : G a b ≤ c.length :=
  G_le ⟨_,_,le_rfl,h.derivation,List.mem_toFinset.mpr hz⟩

/-- A shortest successful computation can be taken productive throughout,
with a fixed output slot and no repeated values. -/
theorem shortest (hab : b < a) (hb : 1 < b) (hc : a.Coprime b) :
    ∃ c : Code, c.length = G a b ∧ Hit c a b := by
  obtain ⟨n,T,hn,hd,hg⟩ := generates_G a b
  obtain ⟨c,v,hr,ht,hv⟩ := compress hd
  have hm := hv _ hg (by rw [hc.gcd_eq_one]; decide)
  have he := Nat.le_antisymm (ht.trans hn) (hr.lower hm)
  refine ⟨c,he,?_⟩
  cases hr with
  | start => simp [hc.gcd_eq_one] at hm; omega
  | step h hi hj hp hl hu hf =>
    rcases List.mem_cons.mp hm with hz|hz
    · rw [hc.gcd_eq_one] at hz
      exact ⟨_,by rw [hz]; exact h.step hi hj hp hl hu hf⟩
    · have := h.lower hz
      rw [List.length_cons] at he
      omega

/-- Overcount by allowing out-of-range references in short lists. -/
def codes : ℕ → Finset Code
  | 0 => {[]}
  | K+1 => codes K ∪ (((range (K+2) ×ˢ range (K+2)) ×ˢ codes K).image
      (fun p => p.1::p.2))

lemma codes_mono : Monotone codes := by
  apply monotone_nat_of_le_succ
  intro i
  rw [codes]
  exact subset_union_left

lemma Run.code (h : Run a b c v) : c ∈ codes c.length := by
  induction h with
  | start => exact mem_singleton_self _
  | @step c v i j x y h hi hj _ _ _ _ ih =>
    have hi' := (List.getElem?_eq_some_iff.mp hi).choose
    have hj' := (List.getElem?_eq_some_iff.mp hj).choose
    rw [h.len] at hi' hj'
    rw [List.length_cons,codes]
    exact mem_union_right _ (mem_image.mpr ⟨((i,j),c),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr hi',mem_range.mpr hj'⟩,ih⟩,rfl⟩)

theorem count (K : ℕ) : #(codes K) ≤ (K+2)^(3*K) := by
  induction K with
  | zero => simp [codes]
  | succ K ih =>
    rw [codes]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add_left card_image_le _).trans
    rw [card_product,card_product,card_range,←one_add_mul]
    have h : 1+(K+2)*(K+2) ≤ (K+1+2)^3 := by
      calc
        _ ≤ (K+1+2)^2 := by nlinarith
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    exact (Nat.mul_le_mul h (ih.trans (Nat.pow_le_pow_left (by omega : K+2 ≤ K+1+2) _))).trans_eq
      (by rw [←pow_add]; congr 1; omega)

end Graph

end ShortGCD.Packed
