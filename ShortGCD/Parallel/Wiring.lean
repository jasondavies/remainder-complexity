module

public import ShortGCD.Parallel.Channels

@[expose] public section

/-! # Abstract wiring for networks on residue registers
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {X α β γ : Type} [Fintype α] [Fintype β]
  {s : Finset ℕ} {P p x n k t m b : ℕ}
  {start : X → State} {v : X → α → ℕ} {g g' : X → ℕ}

/-- A coordinate can carry an arbitrary interpretation of a residue. -/
def Ready (s : Finset ℕ) (t : ℕ) (start : X → State) (v : X → α → ℕ) : Prop :=
  ∃ (net : List Layer) (_ : net.length = t) (slot : α ↪ s) (dec : α → ℕ → ℕ),
    ∀ x a, dec a (run s net (start x) (slot a)) = v x a

/-- Sums of unary functions of the available coordinates. -/
def Form (v : X → α → ℕ) (g : X → ℕ) : Prop :=
  ∃ w : α → ℕ → ℕ, ∀ x, ∑ a, w a (v x a) = g x

def Next (b : ℕ) (v : X → α → ℕ) (f : X → ℕ) : Prop :=
  ∃ g : X → ℕ, Form v g ∧ (∀ x, g x < b) ∧ ∃ D : ℕ → ℕ, ∀ x, D (g x) = f x

theorem Form.single (a : α) (d : ℕ → ℕ) : Form v (fun x => d (v x a)) := by
  exact ⟨fun i r => if i = a then d r else 0,fun x => by simp⟩

theorem Form.get (a : α) : Form v (fun x => v x a) := single a id

theorem Form.add (h : Form v g) (h' : Form v g') : Form v (fun x => g x + g' x) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨u,hu⟩ := h'
  exact ⟨fun i r => w i r + u i r,fun x => by rw [sum_add_distrib,hw,hu]⟩

theorem Form.sum {l : Finset γ} {f : X → γ → ℕ}
    (h : ∀ i, Form v (fun x => f x i)) : Form v (fun x => ∑ i ∈ l, f x i) := by
  unfold Form at h
  choose w hw using h
  exact ⟨fun a r => ∑ i ∈ l, w i a r,fun x => by rw [sum_comm]; exact sum_congr rfl (fun i _ => hw i x)⟩

theorem Form.next (h : Form v g) (h' : ∀ x, g x < b) : Next b v g :=
  ⟨g,h,h',id,fun _ => rfl⟩

omit [Fintype α] in
theorem Ready.pre {Y : Type} (h : Ready s t start v) (f : Y → X) :
    Ready s t (start ∘ f) (v ∘ f) := by
  obtain ⟨net,ht,slot,dec,h⟩ := h
  exact ⟨net,ht,slot,dec,fun x => h (f x)⟩

def gather (slot : α ↪ s) (dec w : α → ℕ → ℕ) : Table :=
  fun p r => ∑ a, if p = (slot a).val then w a (dec a r) else 0

theorem gather_eq (slot : α ↪ s) (dec w : α → ℕ → ℕ) (u : State) :
    read s (gather slot dec w) u = ∑ a, w a (dec a (u (slot a))) := by
  unfold read gather
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => by simp [(slot a).property])

def wiring (host : β ↪ s) (f : β → Table) : Layer :=
  fun p q r => ∑ i, if q = (host i).val then f i p r else 0

theorem wiring_move (host : β ↪ s) (f : β → Table) (u : State) (i : β) :
    move s (wiring host f) u (host i) = read s (f i) u % (host i).val := by
  unfold move wiring read
  congr 1
  apply sum_congr rfl
  intro p _
  simp

theorem Ready.step {f : X → β → ℕ} (h : Ready s t start v)
    (hb : ∀ p ∈ s, b ≤ p) (hs : Fintype.card β ≤ #s)
    (hf : ∀ j, Next b v (fun x => f x j)) : Ready s (t+1) start f := by
  obtain ⟨net,ht,slot,dec,he⟩ := h
  unfold Next Form at hf
  choose g hg hcap D hD using hf
  choose w hw using hg
  obtain ⟨host⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hs : Fintype.card β ≤ Fintype.card s)
  let W := wiring host (fun j => gather slot dec (w j))
  refine ⟨net ++ [W],by simp [ht],host,D,?_⟩
  intro x j
  have run_eq : run s (net ++ [W]) (start x) = move s W (run s net (start x)) := by
    simp [run]
  rw [run_eq,wiring_move,gather_eq]
  simp_rw [he,hw,Nat.mod_eq_of_lt ((hcap j x).trans_le (hb _ (host j).property)),hD]

theorem Form.table (h : Form v g) (hp : ∀ x, g x ≤ limit P)
    (u : X → State) (slot : α ↪ s) (dec : α → ℕ → ℕ)
    (he : ∀ x a, dec a (u x (slot a)) = v x a) :
    ∃ w, Fits P s w ∧ ∀ x, read s w (u x) = g x := by
  obtain ⟨w,hw⟩ := h
  let F := gather slot dec w
  refine ⟨fun p r => min (F p r) (limit P),fun _ _ _ _ => min_le_right ..,?_⟩
  intro x
  have hsum : read s F (u x) = g x := by
    rw [gather_eq]
    simp_rw [he,hw]
  apply Eq.trans _ hsum
  apply sum_congr rfl
  intro i hi
  apply min_eq_left
  apply le_trans _ (hsum.le.trans (hp x))
  exact single_le_sum (f:=fun p => F p (u x p)) (fun _ _ => Nat.zero_le _) hi

end ShortGCD.Parallel
