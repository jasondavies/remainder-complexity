module

public import ShortGCD.Packed.Elementary
public import ShortGCD.Parallel.Channels

@[expose] public section

/-! # One table sum in nine elementary integer operations
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open Packed.Elementary

variable {s : Finset ℕ} {X Y : Set Wire}
  {P U R x n m t : ℕ} {f : Wire} {w : Table} {F : Finset ℕ}

def literals (F : Finset ℕ) := lit '' (F : Set ℕ)

def load (F : Finset ℕ) := insert (id : Wire) (literals F)

def raw (P : ℕ) (s : Finset ℕ) (w : Table) (x : ℕ) :=
  span P * (dataWord P s w % (Packed.base P - x) % ringSize P s) / ringSize P s

theorem lit_mono {F G : Finset ℕ} (h : F ⊆ G) : literals F ⊆ literals G :=
  Set.image_mono (show (F : Set ℕ) ⊆ (G : Set ℕ) from h)

theorem nine (hp : 1024 ≤ P) (h : Pool P s) (hu : space P ≤ U)
    (H : Run R U X t Y) (hl : literals (advice P s w) ⊆ Y)
    (hf : f ∈ Y) (he : ∀ x ≤ R, f x ≤ span P) :
    Run R U X (t+9) (insert (raw P s w ∘ f) Y) := by
  have get (a : ℕ) (ha : a ∈ advice P s w) : lit a ∈ Y := hl ⟨a,ha,rfl⟩
  have hd := get (Packed.base P) (by simp [advice])
  have hk := get (dataWord P s w) (by simp [advice])
  have hs := get (ringSize P s) (by simp [advice])
  have hb := get (span P) (by simp [advice])
  have hc : ∀ x ≤ R, f x < Packed.base P :=
    fun x hx => (he x hx).trans_lt (base_large (by omega))
  have h₁ := H.step hd hf (.sub (fun x hx => (hc x hx).le))
  have h₂ := h₁.rem (Set.mem_insert_of_mem _ hk) (Set.mem_insert _ _)
    (fun x hx => Nat.sub_pos_of_lt (hc x hx))
  have h₃ := h₂.rem (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hs))
    (fun _ _ => h.ring_pos)
  have h₄ := h₃.step (by repeat' first | exact hb | apply Set.mem_insert_of_mem)
    (Set.mem_insert _ _) (.mul (fun x _ =>
      (Nat.mul_le_mul_left _ (Nat.mod_lt _ h.ring_pos).le).trans ((product_room hp h).trans hu)))
  have h₅ := h₄.step (Set.mem_insert _ _)
    (by repeat' first | exact hs | apply Set.mem_insert_of_mem) (.div (fun _ _ => h.ring_pos))
  apply h₅.drop
  exact Set.insert_subset (Set.mem_insert _ _) fun _ hy =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hy))))

def execute (h : Pool P s) (net : List Layer) (x : ℕ) :=
  net.foldl (fun y W => raw P s (send h W) y) x

theorem execute_correct (hp : 0 < P) (h : Pool P s) (net : List Layer) {u : State}
    (hx : x ≤ span P) (hu : Encodes s x u) :
    execute h net x ≤ span P ∧ Encodes s (execute h net x) (run s net u) := by
  induction net generalizing x u with
  | nil => exact ⟨hx,hu⟩
  | cons W net ih =>
    have he : raw P s (send h W) x = total s (send h W) x :=
      table_eval hp h (send_fits h W) hx
    have hv := ih ((send_fits h W).low h x).le (hu.move h W)
    rw [← he] at hv
    exact hv

theorem sequence (hp : 1024 ≤ P) (h : Pool P s) (hu : space P ≤ U)
    (net : List Layer) (H : Run R U X t Y) (hl : literals (program h net) ⊆ Y)
    (hf : f ∈ Y) (he : ∀ x ≤ R, f x ≤ span P) :
    Run R U X (t+9*net.length) (insert (execute h net ∘ f) Y) := by
  induction net generalizing f Y t with
  | nil =>
    rw [List.length_nil,mul_zero,add_zero]
    exact H.drop (Set.insert_subset hf (Set.Subset.refl _))
  | cons W net ih =>
    rw [program,List.toFinset_cons,biUnion_insert] at hl
    have hW := nine hp h hu H ((lit_mono subset_union_left).trans hl) hf he
    have ht : ∀ x ≤ R, (raw P s (send h W) ∘ f) x ≤ span P := by
      intro x hx
      rw [Function.comp_apply,raw,table_eval (by omega : 0 < P) h (send_fits h W) (he _ hx)]
      exact ((send_fits h W).low h _).le
    have hh := ih hW (((lit_mono subset_union_right).trans hl).trans
      (Set.subset_insert ..)) (Set.mem_insert _ _) ht
    rw [List.length_cons,Nat.mul_succ,← add_assoc,add_right_comm]
    exact hh.drop (Set.insert_subset (Set.mem_insert ..) fun _ hy => .inr (.inr hy))

theorem network_program (hp : 1024 ≤ P) (h : Pool P s) (hu : space P ≤ U)
    (hr : R ≤ span P) (net : List Layer) (hw : Fits P s w) :
    ∃ F : Finset ℕ, #F ≤ 4*(net.length+1) ∧
      Computes R U (9*(net.length+1)) (load F)
        (fun x => read s w (run s net (input x))) := by
  let F := program h net ∪ advice P s w
  have ht := (card_union_le ..).trans (Nat.add_le_add (program_size h net) (advice_count P s w))
  have hl : literals F ⊆ load F := Set.subset_insert ..
  have h₀ : Run R U (load F) 0 (load F) := by
    apply Run.start
    rintro a (rfl|⟨a,ha,rfl⟩) x hx
    · exact (hx.trans hr).trans
        ((advice_fit (w:=w) hp h (by simp [advice])).trans hu)
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨W,_,he⟩ := mem_biUnion.mp ha
      exact (advice_fit hp h he).trans hu
    · exact (advice_fit hp h ha).trans hu
  have h₁ := sequence hp h hu net h₀ ((lit_mono subset_union_left).trans hl)
    (f:=id) (Set.mem_insert ..) (fun _ hx => hx.trans hr)
  have h₂ := nine hp h hu h₁ (((lit_mono subset_union_right).trans hl).trans (Set.subset_insert ..))
    (Set.mem_insert ..) (fun x hx =>
      (execute_correct (by omega) h net (hx.trans hr) (input_encodes s x)).1)
  refine ⟨F,by rw [Nat.mul_succ,mul_comm 4]; exact ht,?_⟩
  rw [Nat.mul_succ]
  rw [zero_add] at h₂
  refine ⟨_,h₂,_,Set.mem_insert ..,?_⟩
  intro x hx
  obtain ⟨hx',he⟩ := execute_correct (by omega) h net (hx.trans hr) (input_encodes s x)
  exact (table_eval (by omega) h hw hx').trans (he.read_eq w)

end ShortGCD.Parallel
