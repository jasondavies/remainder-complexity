module

public import ShortGCD.Packed.Timing
public import ShortGCD.Packed.Route

@[expose] public section

/-! # Obtaining a word from a fixed set of earlier entries

The two numeric copies of Fibonacci coefficients kept by the clock
supply the conversion factors. The earlier entries themselves need no
recomputation until the scale changes.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Clock

structure Menu where
  items : Finset ℕ
  phase : ℕ

def quantum (M : Device) := M.Z / (256*(M.B:ℝ)^24)

def stock (M : Device) (L : Menu) : Finset ℝ :=
  L.items.biUnion fun a => {L.phase*M.Z,L.phase*M.Z+a*quantum M}

def snapshot (M : Device) (A : Archive) (L : Menu) (n : ℕ) (U : Finset Item) :=
  memory M A (index n) (U ∪ timing n) ∪ stock M L

structure Equipped (M : Device) (A : Archive) (L : Menu) (n : ℕ) : Prop where
  cfg : Config M A
  size : #M.consts ≤ 2^80
  clock : frequency n ≤ M.B
  words : ∀ a ∈ L.items, a ≤ M.B^2
  phase : ∀ j ≤ n, ∀ a ∈ L.items, Aligned L.phase j

variable {M : Device} {A : Archive} {L : Menu} {a n m : ℕ} {U V : Finset Item}

theorem Equipped.short (h : Equipped M A L n) (hl : m ≤ n) : Equipped M A L m :=
  ⟨h.cfg,h.size,(frequency_mono hl).trans h.clock,h.words,
    fun j hj => h.phase j (hj.trans hl)⟩

theorem stock_card (M : Device) (L : Menu) : #(stock M L) ≤ #L.items * 2 :=
  bi_card (le_refl _) fun _ _ => cons_card (card_singleton _).le

theorem fitting {b : ℕ} (hb : b ≤ M.B^2) : M.Fits (word b) := by
  change |(b:ℝ)| ≤ (M.B:ℝ)^2
  rw [Nat.abs_cast]
  exact_mod_cast hb

lemma small_displacement (H : Config M A) (ha : a ≤ M.B^2) :
    2*(M.B:ℝ)^16 * |a*quantum M| ≤ M.Z ∧ |a*quantum M| ≤ M.Z := by
  have hp := H.pos
  have hb : (0:ℝ) < M.B := by exact_mod_cast H.sized.pos
  have hb' : (1:ℝ) ≤ M.B := by exact_mod_cast H.one_le
  have ha' : (a:ℝ) ≤ (M.B:ℝ)^2 := by exact_mod_cast ha
  have h₁ : 2*(M.B:ℝ)^16 * |a*quantum M| ≤ M.Z := by
    unfold quantum
    rw [abs_of_nonneg (by positivity)]
    field_simp
    have h₂ : (a:ℝ) ≤ (M.B:ℝ)^8 :=
      ha'.trans (pow_le_pow_right₀ hb' (by decide))
    linarith
  exact ⟨h₁,(le_mul_of_one_le_left (abs_nonneg _)
    (show (1:ℝ) ≤ 2*(M.B:ℝ)^16 by linarith [one_le_pow₀ (n:=16) hb'])).trans h₁⟩

lemma units (M : Device) (i : ℕ) :
    unit M.B (level M.Z i) = Nat.fib (i+512)*quantum M := by
  unfold unit level strand quantum mark
  generalize (Nat.fib (i+512):ℝ) = t
  norm_num
  ring

lemma load_word {S : Finset ℝ}
    (H : Frame M S (level M.Z (index n+1)) (level M.Z (index n)) (factors A M.B))
    (hc : Config M A) (hf : frequency n ≤ M.B) (ha : a ≤ M.B^2)
    (hx : base (level M.Z (index n+1)) + a*quantum M ∈ S)
    (ht : ∀ u ∈ timing n, wire M (index n) u ⊆ S) :
    Prepared S M.B (level M.Z (index n+1)) (level M.Z (index n)) (word a) := by
  have hh := timing_valid hf
  obtain ⟨hs,hs'⟩ := small_displacement hc ha
  have hz := H.raw_size hs'
  have he : M.Z ≤ level M.Z (index n+1) := (le_abs_self M.Z).trans
    (H.raw_size (abs_of_pos hc.pos).le)
  intro K hK
  rcases hK with rfl|rfl
  · have h : word (frequency n) ∈ timing n := mem_insert_self ..
    rw [units,mul_left_comm]
    exact (H.mult (ht _ h) (hh _ h) hx hz (hs.trans he)).cost (by decide)
  · have h : word (previous n) ∈ timing n := mem_insert_of_mem (mem_singleton_self _)
    rw [units,mul_left_comm]
    exact (H.mult (ht _ h) (hh _ h) hx hz (hs.trans he)).cost (by decide)

theorem Equipped.fetch (H : Equipped M A L (n+1)) (ha : a ∈ L.items) :
    Route (snapshot M A L (n+1) U) 81 (wire M (index n) (word a)) := by
  let z := (a:ℝ) * quantum M
  let E := level M.Z (index (n+1)+1)
  let S := snapshot M A L (n+1) U
  have h₁ : L.phase*M.Z ∈ S :=
    mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_insert_self ..⟩)
  have h₂ : L.phase*M.Z+z ∈ S :=
    mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem (mem_singleton_self _)⟩)
  have hw := H.words _ ha
  have hc := H.cfg.equipped (i:=index (n+1)) (U:=U ∪ timing (n+1))
  obtain ⟨q,hl,hu⟩ := (H.phase _ le_rfl _ ha).margin H.cfg.pos
  have hc' : Clean S E (factors A M.B) :=
    ⟨hc.clean.pos,hc.clean.zero,fun b hb x y hx hy hy' =>
      mem_union_left _ (hc.clean.mem b hb x y hx hy hy')⟩
  have hread : Calc S 5 (base E+z) := read_static hc' h₁ h₂
    (hc.raw_size (small_displacement H.cfg hw).2) hl hu
  let T := insert (raw z) (U ∪ timing (n+1))
  have he : memory M A (index (n+1)) T ⊆ insert (base E+z) S := by
    apply unpack
    · exact (subset_union_left.trans subset_union_left).trans (subset_insert ..)
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact code_raw.mpr (mem_insert_self ..)
    · exact ((wired (.inl hx)).trans subset_union_left).trans (subset_insert ..)
  have hp := load_word (H.cfg.equipped (i:=index (n+1)) (U:=T)).toFrame
    H.cfg H.clock hw (code_raw.mp (wired (.inl (mem_insert_self ..))))
    (fun _ ht => wired (.inl (mem_insert_of_mem (mem_union_right _ ht))))
  rw [index_succ] at he hp
  have hj := H.cfg.jump (i:=index n) (U:=T) (V:=∅)
  have ho := hj.send hp (fitting hw)
  refine (Route.emit hread).trans (m:=76) ?_
  exact ((Route.gather fun v hv => Route.get (ho v hv)).start he).cost
    (Nat.mul_le_mul_right 38 (code_size _))

end ShortGCD.Packed
