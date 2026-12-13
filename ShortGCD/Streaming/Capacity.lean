module

public import ShortGCD.Streaming.InPlace
public import ShortGCD.Streaming.Lower
public import ShortGCD.Streaming.TwoPass

@[expose] public section

/-! # Exact space threshold for a known stream length

There is a one-pass time bound in the least positive entry if and
only if the stream fits in the registers. On the negative side it
already suffices to ask for bounded time just on streams ending in 1.
-/

namespace ShortGCD.Streaming

open Primitive (Store)

open Lower (Correct blank)

variable {n k : ℕ}

/-- With as many registers as entries, the program takes at most
eight instructions per additional entry, plus four per bit of the
least positive input after division by the gcd and a constant.
All zeros and arbitrary undefined scratch slots are allowed. -/
theorem in_place (hn : n ≤ k) :
    ∃ ι : Type, Finite ι ∧ ∃ (P : ι → Instruction (k+1) ι) (l : ι),
      ∀ (a : ℕ) (xs : List ℕ) (s : Store (k+1)) (u : ℕ), xs.length = n →
        s 0 = some a → least a xs ≤ u * xs.foldl Nat.gcd a →
        run P (8*n + 4*Nat.log 2 u + 2) l s xs = some (xs.foldl Nat.gcd a) := by
  obtain ⟨l,h⟩ := InPlace.start hn
  refine ⟨_,inferInstance,InPlace.code,l,?_⟩
  intro a xs s u hx hs hu
  apply h a xs _ u s hs hx (fun d => Lower.dvd_fold d a xs)
  obtain ⟨hm,hl⟩ := least_spec a xs
  rcases (least a xs).eq_zero_or_pos with hz|hp
  · left
    intro y hy
    exact Nat.eq_zero_of_not_pos (fun hpos => (hl y hy hpos).1.ne' hz)
  exact .inr ⟨_,hm,hp,hu⟩

/-- Only positive streams of the given length are considered, with work
slots initially undefined. A uniform time bound is required only when
the final symbol is 1. -/
def BoundedLastOne (k N : ℕ) : Prop :=
  ∃ ι : Type, Finite ι ∧ ∃ (P : ι → Instruction k ι) (l : ι) (T : ℕ),
    Correct N P l ∧
      ∀ (a : ℕ) (xs : List ℕ), xs.length + 1 = N → 0 < a → (∀ b ∈ xs, 0 < b) →
        (a::xs).getLast? = some 1 → run P T l (blank a) xs = some 1

/-- The first stream length at which unbounded work can be forced
before receiving a final 1 is one more than the register count. -/
theorem capacity (k n : ℕ) :
    BoundedLastOne (k+1) (n+1) ↔ n+1 ≤ k+1 := by
  constructor
  · rintro ⟨ι,_,P,l,T,hc,ht⟩
    by_contra! hn
    obtain _ | m := n
    · omega
    obtain ⟨x,hx,_,h⟩ := Lower.last_one (show k ≤ m by omega) T
    have hz : (x 0 :: (Lower.rest x ++ [1])).getLast? = some 1 :=
      List.getLast?_eq_some_iff.mpr ⟨x 0 :: Lower.rest x,rfl⟩
    have he := ht (x 0) (Lower.rest x ++ [1]) (by simp [Lower.rest])
      (hx 0).1 (Lower.positive_list (fun i => (hx i).1) (by decide)) hz
    obtain ⟨c,_,_,_,h₁,h₂⟩ := h ι P l hc T 1 he
    omega
  · intro hn
    obtain ⟨ι,hι,P,l,h⟩ := in_place (Nat.le_of_succ_le_succ hn)
    refine ⟨ι,hι,P,l,8*n+2,?_,?_⟩
    · intro a xs hx ha _
      have hg := Nat.pos_of_dvd_of_pos (fold_dvd a xs) ha
      have hl := ((least_spec a xs).2 a List.mem_cons_self ha).2
      exact ⟨_,h a xs _ a (Nat.succ.inj hx) (by simp [blank])
        (hl.trans (Nat.le_mul_of_pos_right _ hg))⟩
    · intro a xs hx _ _ hz
      have hm := List.mem_of_getLast? hz
      have hl := ((least_spec a xs).2 1 hm (by decide)).2
      have hg : xs.foldl Nat.gcd a = 1 := by
        have hd := (Lower.dvd_fold _ a xs).mp (dvd_refl _)
        apply Nat.eq_one_of_dvd_one
        rcases List.mem_cons.mp hm with ha|hm
        · exact ha.symm ▸ hd.1
        exact hd.2 _ hm
      simpa [hg] using h a xs (blank a) 1 (Nat.succ.inj hx) (by simp [blank]) (by simpa [hg])

end ShortGCD.Streaming
