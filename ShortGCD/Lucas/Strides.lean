module

public import ShortGCD.Lucas.Probe

@[expose] public section

/-! # Doubling back without a stack

Keep four pairs at offsets 0,v,u,u+v. The next two gaps are
u+v,u. In the return direction keep just the offsets 0,u,u+v.
Reflection of 0 about u gives 2u, so translation by u recovers
the preceding gaps v,u-v. All gaps and indices are proof variables.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

variable {u v h : ℕ}

/-- Successive gaps, from the initial (4,2). -/
inductive Stride : ℕ → ℕ → ℕ → Prop
  | base : Stride 4 2 0
  | grow {u v h : ℕ} : Stride u v h → Stride (u+v) u (h+1)

theorem Stride.bounds (e : Stride u v h) :
    2 ≤ v ∧ 4 ≤ u ∧ v < u ∧ u ≤ 2*v ∧ Even u ∧ Even v ∧ 2^h ≤ u*v := by
  induction e with
  | base => exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  | @grow u v h _ ih =>
    obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := ih
    refine ⟨by omega,by omega,by omega,by omega,h₁.add h₂,h₁,?_⟩
    rw [pow_succ]
    apply (Nat.mul_le_mul_right 2 h₃).trans
    rw [Nat.mul_comm u v, mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Four tests give a safe stopping rule. The intermediate tests
supply enough room for the next reflection. -/
def Advance (a b d e : ℕ × ℕ) :=
  let w := jump b e
  Accept b e ∧ Accept a e ∧ Accept e w ∧ Accept d w

def Ready (c n u v : ℕ) :=
  Advance (pair c n) (pair c (n-v)) (pair c (n-u)) (pair c (n-(u+v)))

theorem boundary (hc : 0 < c) (hs : Stride u v h) (hn : 2*u+v+2 ≤ n) :
    (Ready c n u v →
      2*(u+v)+u+2 ≤ n ∧
      jump (pair c (n-v)) (pair c (n-(u+v))) = pair c (n-(u+v+u))) ∧
    (¬ Ready c n u v → n ≤ 3*u+2*v+2) := by
  obtain ⟨_,hu,_,_,eu,ev,_⟩ := hs.bounds
  have h₁ := probe hc hu eu (show 3*u+4 ≤ 2*(n-v) by omega)
  have h₂ := probe hc (show 4 ≤ u+v by omega) (eu.add ev) (show 3*(u+v)+4 ≤ 2*n by omega)
  rw [show n-v-u = n-(u+v) by omega,show n-v-2*u = n-(u+v+u) by omega] at h₁
  by_cases hb : Accept (pair c (n-v)) (pair c (n-(u+v)))
  swap
  · exact ⟨fun hr => False.elim (hb hr.1),fun _ => by have := h₁.2 hb; omega⟩
  obtain ⟨_,hw⟩ := h₁.1 hb
  unfold Ready Advance
  dsimp only
  rw [hw]
  by_cases ha : Accept (pair c n) (pair c (n-(u+v)))
  swap
  · exact ⟨fun hr => False.elim (ha hr.2.1),fun _ => by have := h₂.2 ha; omega⟩
  have := (h₂.1 ha).1
  have h₃ := probe hc hu eu (show 3*u+4 ≤ 2*(n-(u+v)) by omega)
  rw [Nat.sub_sub n (u+v) u] at h₃
  by_cases he : Accept (pair c (n-(u+v))) (pair c (n-(u+v+u)))
  swap
  · exact ⟨fun hr => False.elim (he hr.2.2.1),fun _ => by have := h₃.2 he; omega⟩
  have h := (h₃.1 he).1
  have h₄ := probe hc (show 4 ≤ u+v by omega) (eu.add ev)
    (show 3*(u+v)+4 ≤ 2*(n-u) by omega)
  rw [show n-u-(u+v) = n-(u+v+u) by omega] at h₄
  refine ⟨fun hr => ⟨by have := (h₄.1 hr.2.2.2).1; omega,rfl⟩,?_⟩
  intro hf
  have := h₄.2 (fun hd => hf ⟨hb,ha,he,hd⟩)
  omega

theorem recover (hc : 0 < c) (hs : Stride u v h) (hn : 2*u+v+2 ≤ n) :
    jump (pair c n) (pair c (n-u)) = pair c (n-u-u) := by
  obtain ⟨_,hu,_,_,eu,_,_⟩ := hs.bounds
  have hf := probe hc hu eu (show 3*u+4 ≤ 2*n by omega)
  rw [show n-u-u = n-2*u by omega]
  exact (hf.1 (by by_contra h; have := hf.2 h; omega)).2

/-- Even if a test fails, the first component from the first
reflection is always a valid seed for the return phase. -/
theorem seed (hc : 0 < c) (hs : Stride u v h) (hn : 2*u+v+2 ≤ n) :
    (jump (pair c (n-v)) (pair c (n-(u+v)))).1 = U c (n-(2*u+v)) := by
  obtain ⟨_,hu,_,_,eu,_,_⟩ := hs.bounds
  have he := (direct hc hu eu (show u < n-(u+v) by omega)).1
  rw [show n-(u+v)+u = n-v by omega,show n-(u+v)-u = n-(2*u+v) by omega] at he
  rw [he]

end ShortGCD.Lucas
