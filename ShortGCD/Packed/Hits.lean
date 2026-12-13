module

public import ShortGCD.Packed.Rate
public import ShortGCD.Packed.Graphs
public import ShortGCD.Packed.Pairs

@[expose] public section

/-! # A single short graph optimal on many exact-width pairs -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Graph
open Deterministic

variable {n K a b : ℕ} {p : ℕ × ℕ} {c : Code} {v w : List ℕ}

lemma Run.unique (h : Run a b c v) (g : Run a b c w) : v = w := by
  induction h generalizing w with
  | start => cases g; rfl
  | step h hi hj _ _ _ _ ih =>
    cases g with
    | step h' hi' hj' _ _ _ _ =>
      have hv := ih h'
      subst_vars
      rw [hi] at hi'
      rw [hj] at hj'
      simp_all only [Option.some.injEq]

/-- We count only hits on which the graph is also shortest. -/
def hits (n : ℕ) (c : Code) : Finset (ℕ × ℕ) := by
  classical
  exact (pairs n).filter fun p => c.length = G p.1 p.2 ∧ Hit c p.1 p.2

lemma mem_hits : p ∈ hits n c ↔ p ∈ pairs n ∧ c.length = G p.1 p.2 ∧ Hit c p.1 p.2 := by
  classical
  exact mem_filter

lemma cover (hn : 4 ≤ n) :
    pairs n ⊆ (codes (sizeCost (2^n))).biUnion (hits n) := by
  intro p hp
  obtain ⟨hb,hab,ha,hc⟩ := mem_pairs.mp hp
  have hb' : 1 < p.2 := (one_lt_pow₀ (by decide : 1 < 2) (by omega : n-1 ≠ 0)).trans_le hb
  obtain ⟨c,he,hr⟩ := shortest hab hb' hc
  have hl := he.trans_le (G_le_sizeCost ha.le (hab.trans ha).le)
  obtain ⟨v,hv⟩ := hr
  exact mem_biUnion.mpr ⟨c,codes_mono hl hv.code,mem_hits.mpr ⟨hp,he,v,hv⟩⟩

lemma width (hn : 0 < n) (hk : K ≤ 2*n) : K+2 ≤ 2^(3*bitLength n) := by
  have hh : n < 2^bitLength n := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2+bitLength n ≤ 3*bitLength n := by have := bitLength_pos n; omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
  rw [pow_add]; omega

/-- Finite pigeonhole estimate with a power of two for the entire loss. -/
theorem popular (hn : 4 ≤ n) :
    ∃ c : Code, c.length ≤ sizeCost (2^n) ∧
      2^(2*n) ≤ 2^(10*(sizeCost (2^n)+2)*bitLength n)*#(hits n c) := by
  let K := sizeCost (2^n)
  have he : (codes K).Nonempty :=
    ⟨[],codes_mono (Nat.zero_le K) (by simp [codes])⟩
  obtain ⟨c,_,hmax⟩ := exists_max_image _ (fun c => #(hits n c)) he
  have hu : #(pairs n) ≤ #(codes K)*#(hits n c) := by
    apply (card_le_card (cover hn)).trans
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := codes K) hmax
  have hp : 0 < #(hits n c) := by
    have ht := (pairs_many hn).trans (Nat.mul_le_mul_left _ hu)
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,mul_zero,mul_zero] at ht
    exact (by positivity : 0 < (2:ℕ)^(2*n)).not_ge ht
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hv,hh,_⟩ := mem_hits.mp hp
  obtain ⟨_,hab,ha,_⟩ := mem_pairs.mp hv
  refine ⟨c,hh.trans_le (G_le_sizeCost ha.le (hab.trans ha).le),?_⟩
  have hc : 1024*#(codes K) ≤ 2^(10*(K+2)*bitLength n) := by
    have h := (count K).trans (Nat.pow_le_pow_left (width (by omega) (elementary n)) _)
    apply (Nat.mul_le_mul_left 1024 h).trans
    rw [←pow_mul,show 1024 = 2^10 by rfl,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := bitLength_pos n; nlinarith)
  exact ((pairs_many hn).trans (Nat.mul_le_mul_left _ hu)).trans
    (by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ hc)

/-- Uniform constants for graph size and loss in the number of bits of coverage.
Every counted input is an ordered pair of coprime exact n-bit numbers, and the
graph uses a minimum number of calls on each one. -/
theorem many_optimal : ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n → ∃ c : Code,
    (c.length+2)*bitLength n^2 ≤ C*n*bitLength (bitLength n) ∧
    2^(2*n) ≤ 2^(C*n*bitLength (bitLength n)/bitLength n)*#(hits n c) := by
  obtain ⟨C,hC⟩ := size_bound
  refine ⟨10*C,fun n hn => ?_⟩
  obtain ⟨c,hc,hh⟩ := popular hn
  have h := hC n (by omega)
  refine ⟨c,?_,hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))⟩
  · exact ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hc _)).trans h).trans
      (by rw [mul_assoc 10,mul_assoc 10]; exact Nat.le_mul_of_pos_left _ (by decide))
  · rw [Nat.le_div_iff_mul_le (bitLength_pos _)]
    exact (by simpa only [sq,mul_assoc] using Nat.mul_le_mul_left 10 h)

private lemma log_loss {t : ℕ} (ht : 8 ≤ t) : (t+1)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 2 t]; nlinarith

private lemma tiny (A L : ℕ) (hL : 2^(A+8) ≤ L) :
    A*bitLength L < L := by
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hL
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hh : bitLength L^2 ≤ L :=
    (log_loss (by omega : 8 ≤ Nat.log 2 L)).trans (Nat.pow_log_le_self _ hp.ne')
  rw [sq] at hh
  exact (Nat.mul_lt_mul_of_pos_right (by unfold bitLength; omega : A < bitLength L)
    (bitLength_pos _)).trans_le hh

open Filter

/-- Even the elementary count of all graphs, including both operand indices
at full length for every instruction, costs sublinearly many bits. -/
theorem negligible (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*(sizeCost (2^n)+2)*bitLength n < n := by
  obtain ⟨C,hC⟩ := size_bound
  filter_upwards [eventually_ge_atTop (2^(2^(A*C+8)):ℕ)] with n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hL : 2^(A*C+8) ≤ bitLength n :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (bitLength n))
  calc
    _ = A*((sizeCost (2^n)+2)*bitLength n^2) := by ring
    _ ≤ A*(C*n*bitLength (bitLength n)) := Nat.mul_le_mul_left _ (hC n hp)
    _ = n*(A*C*bitLength (bitLength n)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (tiny _ _ hL) hp

lemma graph_price (hn : 0 < n) (hc : c.length ≤ sizeCost (2^n)) :
    (c.length+2)*bitLength (c.length+2) ≤ 4*((sizeCost (2^n)+2)*bitLength n) := by
  have hl := Nat.log_mono_right (b:=2) (width hn (hc.trans (elementary _)))
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  have h : bitLength (c.length+2) ≤ 4*bitLength n := by
    have := bitLength_pos n
    change Nat.log 2 (c.length+2)+1 ≤ _
    omega
  exact (Nat.mul_le_mul (Nat.add_le_add_right hc 2) h).trans_eq (by ring)

/-- For every fixed power saving 1/d and every fixed constant A in the
allowance, the proposed estimate fails in every sufficiently large width.
The witness graph is shortest on every counted pair. -/
theorem no_power_saving (d A : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∃ c : Code,
      2^(2*n-n/d + A*(c.length+2)*bitLength (c.length+2)) < #(hits n c) := by
  filter_upwards [eventually_ge_atTop 4,negligible (d*(11+4*A))] with n hn hs
  obtain ⟨c,hc,hh⟩ := popular hn
  let z := (sizeCost (2^n)+2)*bitLength n
  let g := A*(c.length+2)*bitLength (c.length+2)
  have hz : 1 ≤ z := Nat.mul_pos (by omega) (bitLength_pos _)
  have hg : g ≤ A*(4*z) :=
    (mul_assoc ..).le.trans (Nat.mul_le_mul_left A (graph_price (by omega) hc))
  have hpay : 10*z+g+1 ≤ n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    calc
      _ ≤ ((11+4*A)*z)*d := Nat.mul_le_mul_right _ (by nlinarith)
      _ = d*(11+4*A)*(sizeCost (2^n)+2)*bitLength n := by unfold z; ring
      _ ≤ _ := hs.le
  have hl : 10*z+(2*n-n/d+g) < 2*n := by have := Nat.div_le_self n d; omega
  refine ⟨c,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(10*z)))
  rw [←pow_add]
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hl).trans_le
    (by simpa only [z,mul_assoc] using hh)

end Graph

end ShortGCD.Packed
