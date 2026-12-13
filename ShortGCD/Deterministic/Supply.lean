module

public import ShortGCD.Deterministic.Trial

@[expose] public section

/-! # Existence of high-scoring candidates

Fix an arbitrary speed. One fixed level suffices on every path with
the specified ratio bounds. Neither the level nor the speed has to
be calculated from the input.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Words GreedyProbe

variable {e : ℕ → ℕ} {N i j t r p : ℕ}

theorem walk_segment (s : Segment e N) (hi : t+i+1 ≤ N) :
    Euclidean.walk (e t) (e (t+1)) i = (e (t+i),e (t+i+1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold Euclidean.walk at ih ⊢
    rw [Function.iterate_succ_apply',ih (by omega),Euclidean.fixed_step]
    · rw [show t + (i+1) = t+i+1 by omega,show t+i+1+1 = t+i+2 by omega,s.step (t+i) hi]
      rfl
    · exact (s.pos (t+i+1) (by omega)).ne'

theorem span_length (hr : 4 ≤ r) : 8 ≤ span r := by
  have h₄ : 16 ≤ 2^r := Nat.pow_le_pow_right (n:=2) (by decide) hr
  have h := span_add hr
  omega

namespace Level

def atNode (e : ℕ → ℕ) (t r : ℕ) : Level := ⟨e t,e (t+1),e (t+span r),r⟩

variable (w : Level) (s : Specs) (u : Ticket)

/-- Every tuple satisfying the search bounds has a code. -/
theorem code (i : ℕ) (hi : 2*i ≤ span w.r)
    (hv : s.Valid) (hd : s.d ≤ w.r) (hn : s.n ≤ w.r)
    (h₁ : s.A.r ≤ w.r) (h₂ : s.A.P ≤ w.r) (h₃ : s.A.c ≤ w.r)
    (h₄ : s.A.T ≤ w.r) (ht : u.t ≤ w.r) (hf : u.Fits)
    (hr : u.r = w.r) (hz : u.z = w.z)
    (hw : Euclidean.walk w.a w.b i = (u.a,u.b))
    (hslots : ∀ j, s.initial j ≤ u.t+1) (ha : u.accepts) : w.possible s.d := by
  have hc : 0 < Code.count w.r := pow_pos Code.pos _
  have hk : Code.count w.r ≤ Code.count w.r^(w.r+1) :=
    Nat.le_self_pow (by omega) _
  have hm : Code.count w.r^(u.t+1) ≤ Code.count w.r^(w.r+1) :=
    Nat.pow_le_pow_right hc (by omega)
  rw [Ticket.Fits,hr] at hf
  let f := fun j : ℕ => [s.n,s.A.r,s.A.P,s.A.c,s.A.T,u.t,i,u.left,u.right,u.added,u.pure].getD j 0
  have h : ∀ j < 11, f j < w.radix := by
    intro j hj
    unfold radix
    interval_cases j <;> simp only [f,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some] <;> omega
  obtain ⟨v,hv',he⟩ := Digits.encode w.radix (lt_of_le_of_lt (Nat.zero_le _) (h 0 (by decide))) 11 f h
  have hg (j : ℕ) (hj : j < 11) : w.get v j = f j := he _ hj
  have hs : w.specs s.d v = s := by
    unfold specs
    rw [hg 0 (by decide),hg 1 (by decide),hg 2 (by decide),hg 3 (by decide),hg 4 (by decide)]
    rfl
  have ho : w.get v 6 = i := hg 6 (by decide)
  have hu : w.proposal v = u := by
    unfold proposal
    rw [ho,hw,hg 5 (by decide),hg 7 (by decide),hg 8 (by decide),hg 9 (by decide),hg 10 (by decide),← hr,← hz]
    rfl
  refine ⟨v,hv',?_⟩
  unfold eligible
  rw [hs,hu,ho]
  exact ⟨hd,hn,ht,hi,hv,hslots,ha⟩



/-- A valid package and sufficiently small initialization words
give a lower bound on the selected speed. -/
theorem provides {d K : ℕ} {s : Specs} (he : d ≤ s.d) (hv : s.Valid)
    (hK : ∀ j, s.initial j ≤ K)
    (hr : 4+p+K+s.d+s.n+s.A.r+s.A.P+s.A.c+s.A.T ≤ r)
    (h : Segment e N) (ht : t+span r ≤ N)
    (hs : e t ≤ 4*factor p r*e (t+span r)) (hi : 2*i ≤ span r)
    (hi' : Seeds (e (t+i)) (e (t+i+1)) (e (t+span r)) r (K+2)) :
    d ≤ (atNode e t r).choice.d := by
  have h₄ := span_length (show 4 ≤ r by omega)
  obtain ⟨u,ha,hb,hz,hur,huk,hf,hu⟩ := Ticket.from_seeds hi'
    (h.pos _ (by omega)) (h.desc _ (by omega)).le
    (ratio_at_level h ht hs (by omega) (by omega))
  apply le_trans he
  apply best_speed
  have hw := walk_segment h (show t+i+1 ≤ N by omega)
  rw [← ha,← hb] at hw
  exact code (atNode e t r) s u i hi hv (show s.d ≤ r by omega) (show s.n ≤ r by omega)
    (show s.A.r ≤ r by omega) (show s.A.P ≤ r by omega) (show s.A.c ≤ r by omega)
    (show s.A.T ≤ r by omega) (show u.t ≤ r by omega) hf hur hz hw
    (fun j => by have := hK j
                 omega) hu

/-- The search succeeds at a fixed level depending only on the desired
speed and the average decrease bound. -/
theorem supply (p d : ℕ) :
    ∃ R, ∀ r ≥ R, ∀ (e : ℕ → ℕ) (N t : ℕ), Segment e N →
      t+span r ≤ N → e t ≤ 4*factor p r*e (t+span r) →
        d ≤ (atNode e t r).choice.d := by
  obtain ⟨s,he,hv⟩ := Specs.valid_at (max d (2^60)) (le_max_right ..)
  obtain ⟨K,hK⟩ := (Set.finite_range s.initial).bddAbove
  obtain ⟨R,hR⟩ := seeds_at_level p (K+2)
  refine ⟨4+p+K+s.d+s.n+s.A.r+s.A.P+s.A.c+s.A.T+R,?_⟩
  intro r hr e N t h ht hs
  obtain ⟨i,hi,hi'⟩ := hR r (by omega) _ _ _ h ht hs
  exact provides (show d ≤ s.d by omega) hv (fun j => hK (Set.mem_range_self j))
    (by omega) h ht hs hi hi'

end Level
end ShortGCD.Deterministic
