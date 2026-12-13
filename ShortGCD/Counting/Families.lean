module

public import ShortGCD.Counting.BitBound
public import ShortGCD.Counting.Compile
public import ShortGCD.Packed.Hits

@[expose] public section

/-! # A restricted lower bound after counting every program

At a fixed length budget the two backward indices of each instruction
are unrestricted. The product threshold is applied to each run, and
one can choose a different program and description for every pair.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

open Deterministic Packed Packed.Graph

variable {K n Y r : ℕ} {c : Code} {x : Point}

lemma length_le (hc : c ∈ codes K) : c.length ≤ K := by
  induction K generalizing c with
  | zero => simp only [codes, mem_singleton] at hc; simp [hc]
  | succ K ih =>
    rw [codes] at hc
    rcases mem_union.1 hc with h|h
    · exact (ih h).trans (Nat.le_succ _)
    obtain ⟨⟨p,d⟩,hd,rfl⟩ := mem_image.1 h
    exact Nat.succ_le_succ (ih (mem_product.1 hd).2)

lemma pairs_box (hn : 4 ≤ n) (h : x ∈ pairs n) : Box (2^n) x := by
  obtain ⟨hb,hab,ha,_⟩ := mem_pairs.1 h
  have := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n-1)).trans hb
  unfold Box
  omega

/-- The union includes some extra programs with indices reduced modulo
the list length. Every strict execution with valid indices is included. -/
noncomputable def covered (G : Finset Point) (K Y : ℕ) :=
  (codes K).biUnion fun c => (compile c).cheap G Y

lemma covered_of_run {a b : ℕ} {v : List ℕ} {G : Finset Point} (h : Run a b c v)
    (hk : c.length ≤ K) (hx : x ∈ (compile c).cheap G Y) : x ∈ covered G K Y :=
  mem_biUnion.2 ⟨c, codes_mono hk h.code, hx⟩

theorem family_bits (hn : 0 < n) (hk : K ≤ 2*n) (hY : 0 < Y) (hy : Y ≤ 2^(2*n))
    {G : Finset Point} (hG : ∀ x ∈ G, Box (2^n) x) :
    (covered G K Y).card ^ 2 ≤ 2^(2*n) * Y * 2^(70*(K+1)*bitLength n) := by
  have hem : (codes K).Nonempty :=
    ⟨[], codes_mono (Nat.zero_le K) (by simp [codes])⟩
  obtain ⟨c,hc,hmax⟩ := exists_max_image _ (fun c => ((compile c).cheap G Y).card) hem
  have hsize : (covered G K Y).card ≤ (codes K).card * ((compile c).cheap G Y).card := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := codes K) hmax
  have he := length_le hc
  have hnum := (Packed.Graph.count K).trans (Nat.pow_le_pow_left (width hn hk) _)
  have hb := (compile c).joint_bits hn (he.trans hk) hY hy hG
  apply (Nat.pow_le_pow_left hsize 2).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hnum 2) hb).trans
  rw [← pow_mul, ← pow_mul, mul_left_comm, ← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [bitLength_pos n]

/-- A gap of 2r bits after paying for the graphs saves r bits in coverage.
For r proportional to n and Y at most 2^((2-ε)n), this excludes a
constant times n/log n calls on all but an exponentially small fraction. -/
theorem restricted_lower (hn : 0 < n) (hk : K ≤ 2*n)
    (hr : 2*r + 70*(K+1)*bitLength n ≤ 2*n)
    (hy : Y ≤ 2^(2*n - (2*r + 70*(K+1)*bitLength n))) (hY : 0 < Y)
    {G : Finset Point} (hG : ∀ x ∈ G, Box (2^n) x) :
    2^r * (covered G K Y).card ≤ 2^(2*n) := by
  have h := family_bits hn hk hY
    (hy.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) hG
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ h).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy))).trans
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ShortGCD.Counting
