module

public import ShortGCD.Choice.Patterns

@[expose] public section

/-! # The probes of a finite control with blind updates

On an unsuccessful search, the control trajectory is ultimately
periodic. At any particular phase the same block of substitutions
is repeated. Even the set of all probes over an infinite run misses
an entire cone of addresses.
-/

namespace ShortGCD.Choice

open Finset Function

variable {α ι : Type}

def addresses (E : Finset (Atom ι)) (r : Store ι) : Set Word :=
  {w | ∃ e ∈ E, w = e.eval r}

lemma finite_addresses (E : Finset (Atom ι)) (r : Store ι) : Covered (addresses E r) :=
  Covered.many E (S := fun e => {e.eval r}) fun _ _ => Covered.single _

structure Control (α ι : Type) where
  next : α → α
  update : α → Block ι
  probes : α → Finset (Atom ι)

namespace Control

variable (p : Control α ι)

def step (s : α × Store ι) := (p.next s.1,applyBlock (p.update s.1) s.2)

def seen (s : α × Store ι) := addresses (p.probes s.1) s.2

def orbit (s : α × Store ι) : Set Word := {w | ∃ n : ℕ, w ∈ p.seen (p.step^[n] s)}

theorem block (a : α) (m : ℕ) :
    ∃ b : α, ∃ t : Block ι, ∀ r, p.step^[m] (a,r) = (b,applyBlock t r) := by
  induction m with
  | zero => exact ⟨a,Atom.var,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨b,t,ht⟩ := ih
    refine ⟨p.next b,compose (p.update b) t,fun r => ?_⟩
    rw [iterate_succ_apply',ht,apply_compose]
    rfl

variable [Fintype ι]

lemma phase (a : α) (r : Store ι) (s : Block ι) (m : ℕ) :
    Covered {w | ∃ n : ℕ, w ∈ p.seen (p.step^[m] (a,(applyBlock s)^[n] r))} := by
  obtain ⟨b,t,ht⟩ := p.block a m
  apply (Covered.many (p.probes b) (S := fun e =>
    Set.range fun n : ℕ => (e.sub t).eval ((applyBlock s)^[n] r))
      (fun e _ => block_covered s r (e.sub t))).mono
  rintro w ⟨n,hn⟩
  rw [ht] at hn
  obtain ⟨e,he,rfl⟩ := hn
  exact ⟨e,he,n,Atom.sub_eval ..⟩

lemma cycle (s : α × Store ι) {m : ℕ} (hm : 0 < m)
    (he : (p.step^[m] s).1 = s.1) : Covered (p.orbit s) := by
  obtain ⟨a,r⟩ := s
  obtain ⟨b,t,ht⟩ := p.block a m
  rw [ht] at he
  change b = a at he
  subst b
  have whole (n : ℕ) : p.step^[m*n] (a,r) = (a,(applyBlock t)^[n] r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,ht,iterate_succ_apply']
  apply (Covered.many (range m) (S := fun j =>
    {w | ∃ n : ℕ, w ∈ p.seen (p.step^[j] (a,(applyBlock t)^[n] r))})
    (fun j _ => p.phase a r t j)).mono
  rintro w ⟨n,hn⟩
  refine ⟨n%m,mem_range.mpr (Nat.mod_lt _ hm),n/m,?_⟩
  rw [← whole,← iterate_add_apply,Nat.mod_add_div]
  exact hn

omit [Fintype ι] in
lemma initial (s : α × Store ι) (m : ℕ) (h : Covered (p.orbit (p.step^[m] s))) :
    Covered (p.orbit s) := by
  induction m generalizing s with
  | zero => exact h
  | succ m ih =>
    rw [iterate_succ_apply] at h
    apply ((finite_addresses (p.probes s.1) s.2).union (ih _ h)).mono
    rintro w ⟨_|n,hn⟩
    · exact .inl hn
    rw [iterate_succ_apply] at hn
    exact .inr ⟨n,hn⟩

theorem cover [Finite α] (s : α × Store ι) : Covered (p.orbit s) := by
  obtain ⟨i,j,hne,he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (p.step^[i] s).1)
  have aux (u v : ℕ) (hl : u < v) (h : (p.step^[v] s).1 = (p.step^[u] s).1) :
      Covered (p.orbit s) := by
    apply p.initial s u
    apply p.cycle _ (Nat.sub_pos_of_lt hl)
    rw [← iterate_add_apply,Nat.sub_add_cancel hl.le,h]
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact aux i j hl he.symm
  exact aux j i hl he

end Control

end ShortGCD.Choice
