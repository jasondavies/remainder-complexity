module

public import ShortGCD.Hierarchy.Transfer
public import ShortGCD.Hierarchy.Schedule

@[expose] public section

/-! # An exact hierarchy of time and storage for generating a gcd

For every cutoff `k = h+2` one pair simultaneously attains its prescribed
slow cost at widths `2,...,k` and its much shorter unrestricted cost at
all larger widths. Both costs hold with or without free input reloads.
-/

namespace ShortGCD.Hierarchy

open Finset Search Space

variable {h k t r B L m : ℕ}

/-- The minimum number of paid operations as a function of the width. -/
def profile (a b h L : ℕ) : Prop :=
  G a b = work h ∧ ∀ (allow : Bool) (k t : ℕ), 2 ≤ k →
    (Can a b k t allow ↔ (if k ≤ h+2 then L else work h) ≤ t)

lemma work_le (h : ℕ) : 5 ≤ work h := by
  have : 0 < 2^h := by positivity
  unfold work
  omega

lemma forest_bound (h : ℕ) : (forest h 0).card = work h + 2 := by
  have := card h 0
  have : 0 < 2^h := by positivity
  unfold work
  omega

lemma graph_profile (h : ℕ) (allow : Bool) (k t : ℕ) :
    Reach (graphGate (forest h 0)) {0,1} (reload allow 0 1) k t (tip h 0) ↔
      h+3 ≤ k ∧ work h ≤ t := by
  constructor
  · intro he
    have lo := he.time (cone h) (reload_sub ..)
    rw [forest_size] at lo
    obtain ⟨P,hp,hm⟩ := he.walk (reload_sub ..)
    exact ⟨by by_contra! hh; exact impossible h (by omega) hp hm,lo⟩
  rintro ⟨hk,ht⟩
  obtain ⟨n,hn,P,hp,hd⟩ := (ready h).widen hk (empty_subset (reload allow 0 1))
  exact ⟨n,hn.trans ht,P,hp,hd⟩

lemma model_profile (M : Model (forest h 0) (tip h 0) r B) (hw : work h ≤ r+3) :
    profile (M.E 0) (M.E 1) h (r+3) := by
  refine ⟨(M.cost (by rwa [forest_size])).trans (forest_size _),?_⟩
  intro allow k t hk
  have hd : node 0 1 ≠ tip h 0 := (tip_off h 0 2).symm
  rw [M.capped hd (gap h) allow hk t,graph_profile]
  split <;> omega

/-- Exact costs simultaneously at every width. The larger input may
have any sufficiently large prescribed bit length `m+1`. -/
theorem hierarchy (h L B m : ℕ) (hw : work h ≤ L)
    (hm : (B+3)^(2^(work h+L-1)) ≤ 2^m) :
    ∃ a b, B+1 < b ∧ b < a ∧ Nat.Coprime a b ∧ 2^m < a ∧ a < 2^(m+1) ∧ profile a b h L := by
  have hw' := work_le h
  have he : (forest h 0).card+(L-3) = work h+L-1 := by rw [forest_bound]; omega
  obtain ⟨M,ha,hb⟩ := make (cone h) (tip_large ..) (L-3) B m (by rwa [he])
  have hs := model_profile M (by omega)
  rw [show L-3+3 = L by omega] at hs
  exact ⟨_,_,M.second,M.first,M.cop,ha,hb,hs⟩

/-- No function of unrestricted generation time alone bounds the time
at width `h+2`, even on ordered coprime inputs above a prescribed bound. -/
theorem unbounded (h L B : ℕ) (hw : work h ≤ L) :
    ∃ a b, B < b ∧ b < a ∧ Nat.Coprime a b ∧ profile a b h L := by
  obtain ⟨a,b,hb,ha,hc,_,_,hp⟩ := hierarchy h L B ((B+3)^(2^(work h+L-1))) hw
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  exact ⟨a,b,by omega,ha,hc,hp⟩

/-- A logarithmic gap in the bit length at every sufficiently large exact width. -/
theorem logarithmic (h m : ℕ) (hm : 2*work h ≤ Nat.log 2 m) :
    ∃ a b, 1 < b ∧ b < a ∧ Nat.Coprime a b ∧ 2^m < a ∧ a < 2^(m+1) ∧
      profile a b h (Nat.log 2 m - work h) := by
  have hw := work_le h
  have h0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  refine hierarchy h _ 0 m (by omega) ?_
  refine (Nat.pow_le_pow_left (by decide : 0+3 ≤ 2^2) _).trans ?_
  rw [← pow_mul,← pow_succ']
  rw [show work h + (Nat.log 2 m - work h) - 1 + 1 = Nat.log 2 m by omega]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 h0)

end ShortGCD.Hierarchy
