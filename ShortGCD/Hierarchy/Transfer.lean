module

public import ShortGCD.Hierarchy.Safety
public import ShortGCD.Hierarchy.Walk
public import ShortGCD.Hierarchy.Bound

@[expose] public section

/-! # Realizing a bounded time and space profile

Up to an arbitrary finite horizon all numerical schedules are equivalent
to schedules on the given graph. For graphs missing one specified edge
the threshold itself can be attained by just two live values.
-/

namespace ShortGCD.Hierarchy

open Finset Search

variable {S : Finset ℕ} {d r B k t i x y z : ℕ}

namespace Model

variable (M : Model S d r B)

theorem fast : G (M.E 0) (M.E 1) ≤ S.card-2 := by
  have h := M.forward (cone_reach M.rooted)
  apply G_le
  rw [M.cop.gcd_eq_one]
  exact h.generates (by simp)

theorem slow (hr : S.card-2 ≤ r+3) : S.card-2 ≤ G (M.E 0) (M.E 1) := by
  by_cases e : G (M.E 0) (M.E 1) < r+3
  · have h := of_generates (generates_G (M.E 0) (M.E 1))
    have hc : Can (M.E 0) (M.E 1) _ _ false := h
    exact ((M.equivalence false _ e).mp hc).time M.rooted (reload_sub ..)
  exact hr.trans (le_of_not_gt e)

theorem cost (hr : S.card-2 ≤ r+3) : G (M.E 0) (M.E 1) = S.card-2 :=
  le_antisymm M.fast (M.slow hr)

lemma push (hx : 0 < x) (e : M.E 0 % x = y)
    (h : Trace remGate ∅ 2 {M.E 0,M.E 1} t {M.E 0,x}) :
    Trace remGate ∅ 2 {M.E 0,M.E 1} (t+1) {M.E 0,y} := by
  exact h.step (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) ⟨hx,e⟩
    (by simp [insert_subset_iff]) ((card_insert_le ..).trans (by simp))

lemma chain_start (hd : node 0 1 ≠ d) (gap : node 0 (node 0 1) ∉ S) :
    Trace remGate ∅ 2 {M.E 0,M.E 1} 2 {M.E 0,M.E (slot S d)} := by
  have h0 : Trace remGate ∅ 2 {M.E 0,M.E 1} 0 {M.E 0,M.E 1} :=
    .start _ ((card_insert_le ..).trans (by simp))
  have e := first_mem M.rooted M.proper
  have eq := M.gate (show graphGate S 0 1 (node 0 1) from ⟨by decide,rfl,e⟩)
  rw [M.val_zero,M.val_one] at eq
  have h1 := M.push eq.1 eq.2 h0
  have eh := M.stray M.rooted.left e (Nat.zero_lt_of_lt (node_gt_one ..)) hd gap
  rw [M.val_zero] at eh
  exact M.push (M.pos e) eh h1

lemma chain_trace (hd : node 0 1 ≠ d) (gap : node 0 (node 0 1) ∉ S) (hi : i ≤ r) :
    Trace remGate ∅ 2 {M.E 0,M.E 1} (2+i) {M.E 0,M.E (slot S d+i)} := by
  induction i with
  | zero => exact M.chain_start hd gap
  | succ i ih =>
    have := M.input_bound
    have hu := M.table.large (i:=slot S d+i) (Nat.zero_le _) (by omega)
    exact M.push (x:=M.E (slot S d+i)) (by omega)
      (M.advance (l:=slot S d+i) (by omega) (by omega) (by omega)) (ih (by omega))

lemma escape (hd : node 0 1 ≠ d) (gap : node 0 (node 0 1) ∉ S) :
    Can (M.E 0) (M.E 1) 2 (r+3) false := by
  have hp := M.table.large (Nat.zero_le _) (le_refl (slot S d+r))
  have h := M.push (by omega) M.end_chain (M.chain_trace hd gap le_rfl)
  exact ⟨_,by omega,_,h,by simp [M.cop.gcd_eq_one]⟩

end Model

/-- Prescribe the larger input's width as well as a lower bound for both inputs. -/
theorem make (hc : Cone d S) (hd : 1 < d) (r B m : ℕ)
    (hm : (B+3)^(2^(S.card+r)) ≤ 2^m) :
    ∃ M : Model S d r B, 2^m < M.E 0 ∧ M.E 0 < 2^(m+1) := by
  let N := slot S d + r
  have e : N+1 = S.card+r := by
    unfold N
    rw [slot_top hc]
    have := hc.toClosed.size
    omega
  obtain ⟨E,h,he⟩ := exact_width B N m _ (target_strict S d N) (by rwa [e])
  exact ⟨⟨hc,hd,E,h⟩,he⟩

theorem transfer (hc : Cone d S) (hd : 1 < d) (r B m : ℕ)
    (hm : (B+3)^(2^(S.card+r)) ≤ 2^m) :
    ∃ a b, B+1 < b ∧ b < a ∧ Nat.Coprime a b ∧ 2^m < a ∧ a < 2^(m+1) ∧
      (S.card-2 ≤ r+3 → G a b = S.card-2) ∧
      ∀ (allow : Bool) (k t : ℕ), t < r+3 →
        (Can a b k t allow ↔ Reach (graphGate S) {0,1} (reload allow 0 1) k t d) := by
  obtain ⟨M,h1,h2⟩ := make hc hd r B m hm
  exact ⟨_,_,M.second,M.first,M.cop,h1,h2,M.cost,fun allow k _ ht => M.equivalence allow k ht⟩

/-- When the first left-dividend continuation is missing, the cap is
attainable at every width. Below the cap every schedule is forced
to live on the graph until the goal is produced. -/
theorem Model.capped (M : Model S d r B) (hd : node 0 1 ≠ d)
    (gap : node 0 (node 0 1) ∉ S) (allow : Bool) (hk : 2 ≤ k) (t : ℕ) :
    Can (M.E 0) (M.E 1) k t allow ↔ r+3 ≤ t ∨
      Reach (graphGate S) {0,1} (reload allow 0 1) k t d := by
  rcases lt_or_ge t (r+3) with ht|ht
  · simpa only [ht.not_ge,false_or] using M.equivalence allow k ht
  exact ⟨fun _ => .inl ht,fun _ => (M.escape hd gap).expand hk ht⟩

end ShortGCD.Hierarchy
