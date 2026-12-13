module

public import ShortGCD.Choice.Summary

@[expose] public section

/-! # Failure even with unbounded recursive calls

The input addresses on which two different marks can lead to
different successful results form a thin set. Both nontermination
and runs of arbitrarily large finite cost are allowed.
-/

namespace ShortGCD.Choice.Machine

variable {α ι β : Type} {p : Machine α ι β}

theorem descent (f : Control p.Bad ι)
    (hf : ∀ v, p.Descend v.val (f.next v).val (f.update v) (f.probes v))
    (z : p.Bad × Store ι) {o : Oracle} {b : β} {s : Store ι} {m : ℕ}
    (hr : p.Run o z.1.val z.2 b s m)
    (h : ∀ w ∈ f.orbit z, o w = none) : False := by
  induction m using Nat.strong_induction_on generalizing z b s with
  | h m ih =>
    have hb : Blank o (f.probes z.1) z.2 := by
      intro e he
      exact h _ ⟨0,e,he,rfl⟩
    obtain ⟨_,_,j,hj,hr'⟩ := hf z.1 hb hr
    apply ih j hj (f.step z) hr'
    rintro w ⟨n,hn⟩
    exact h w ⟨n+1,by rwa [Function.iterate_succ_apply]⟩

variable [Finite α] [Fintype ι]

/-- Outside a thin family, changing the oracle cannot affect the
output, even if the oracles differ on an entire cone. -/
theorem insensitive (p : Machine α ι β) (a : α) (r : Store ι) :
    ∃ S, Covered S ∧ ∀ o o' : Oracle, (∀ w ∈ S, o w = none) → (∀ w ∈ S, o' w = none) →
      ∀ b s, (∃ m, p.Run o a r b s m) ↔ (∃ m, p.Run o' a r b s m) := by
  classical
  by_cases h : p.Good a
  · obtain ⟨d,t,E,he⟩ := h
    refine ⟨addresses E r,finite_addresses E r,fun o o' ho ho' b s => ?_⟩
    obtain ⟨m,hm⟩ := he o r (fun e he => ho _ ⟨e,he,rfl⟩)
    obtain ⟨n,hn⟩ := he o' r (fun e he => ho' _ ⟨e,he,rfl⟩)
    constructor
    · rintro ⟨_,hu⟩
      obtain ⟨rfl,rfl⟩ := hu.unique hm
      exact ⟨n,hn⟩
    rintro ⟨_,hu⟩
    obtain ⟨rfl,rfl⟩ := hu.unique hn
    exact ⟨m,hm⟩
  let z : p.Bad × Store ι := (⟨a,h⟩,r)
  obtain ⟨f,hf⟩ := p.control
  refine ⟨f.orbit z,f.cover z,fun o o' ho ho' b s => ?_⟩
  constructor
  · rintro ⟨_,hu⟩
    exact (descent f hf z hu ho).elim
  rintro ⟨_,hu⟩
  exact (descent f hf z hu ho').elim

/-- For each address, could both possible marks be read correctly? -/
def answers (p : Machine α ι β) (a : α) (r : Store ι) (out : β → Bool) (w : Word) : Prop :=
  ∀ b : Bool, ∃ d s n, p.Run (mark w b) a r d s n ∧ out d = b

theorem cover_answers (p : Machine α ι β) (a : α) (r : Store ι) (out : β → Bool) :
    Covered {w | p.answers a r out w} := by
  obtain ⟨S,hs,he⟩ := p.insensitive a r
  apply hs.mono
  intro w hw
  by_contra hn
  have ho (b : Bool) : ∀ v ∈ S, mark w b v = none :=
    fun v hv => by rw [mark,ite_eq_right (show v ≠ w from fun e => hn (e ▸ hv))]
  obtain ⟨d,s,m,hm,hd⟩ := hw false
  obtain ⟨e,q,n,hn',he'⟩ := hw true
  obtain ⟨_,h'⟩ := (he _ _ (ho false) (ho true) d s).mp ⟨m,hm⟩
  obtain ⟨rfl,_⟩ := h'.unique hn'
  rw [hd] at he'
  contradiction

theorem thin_answers (p : Machine α ι β) (a : α) (r : Store ι) (out : β → Bool) :
    Thin {w | p.answers a r out w} := (p.cover_answers a r out).thin

theorem failure (p : Machine α ι β) (a : α) (r : Store ι) (out : β → Bool) :
    ¬∀ w, p.answers a r out w := by
  obtain ⟨w,hw⟩ := (p.thin_answers a r out).miss
  exact fun h => hw (h w)

end ShortGCD.Choice.Machine
