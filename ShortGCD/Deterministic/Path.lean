module

public import ShortGCD.Deterministic.Node

@[expose] public section

/-! # Correctness and timing on one path

A fixed target speed is used only as a proof parameter. At every
node a sufficient score either has been retained already or can be
obtained at a level that is still to come.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe

/-- A level that can supply the target speed, with enough time for
the full search, and low enough to keep the cleanup affordable. -/
def Enough (s : Search) (p h k : ℕ) :=
  5 ≤ k ∧ 2*k ≤ h ∧ s.T k ≤ 2^(h-k) ∧
    ∀ (e : ℕ → ℕ) (N t : ℕ), Segment e N → t+span k ≤ N →
      e t ≤ 4*factor p k*e (t+span k) → p ≤ (s.choose (Level.atNode e t k)).d

theorem enough_eventually (s : Search) (p : ℕ) :
    ∃ b, 4 ≤ b ∧ ∀ h ≥ b, ∃ k, Enough s p h k := by
  obtain ⟨R,hR⟩ := s.supply p
  let k := R+5
  refine ⟨2*k+s.T k,by unfold k; omega,?_⟩
  intro h hh
  refine ⟨k,by unfold k; omega,by omega,?_,hR _ (by unfold k; omega)⟩
  exact le_trans (show s.T k ≤ h-k by omega) Nat.lt_two_pow_self.le

namespace Node

variable {x : Node} {p k : ℕ} {s : Search}

def Reliable (x : Node) (p : ℕ) :=
  x.e x.i ≤ factor p x.h * common x.e ∧
  ∀ k, 4 ≤ k → k ≤ x.r →
    let t := follow x.e k x.i (x.r-k)
    x.e t ≤ 4*factor p k*x.e (t+span k)

theorem Reliable.here (h : x.Reliable p) :
    x.e x.i ≤ 4*factor p x.r*x.e (x.i+span x.r) := by
  have hv := h.2 x.r x.high le_rfl
  rw [Nat.sub_self] at hv
  exact hv

theorem gcd_eq (x : Node) : Nat.gcd x.level.a x.level.b = common x.e :=
  x.seg.gcd x.i (by have := x.room; omega)

theorem Reliable.solves (h : x.Reliable p) (hp : 0 < p) (hd : p ≤ (x.offer s).d) :
    (x.offer s).solves (65*2^x.h) (common x.e) := by
  rcases x.offer_cases s with ⟨he,hj⟩ | he
  · rw [he] at hd ⊢
    rw [← x.gcd_eq]
    apply s.sound x.seg (i:=x.i) (r:=x.r) (by have := x.room; omega) x.high hp hd
      (show 2*x.r ≤ x.h by unfold Node.h; omega) h.here
    change x.e x.i ≤ factor p x.h*Nat.gcd x.level.a x.level.b
    rw [x.gcd_eq]
    exact h.1
  · rw [he] at hd
    exact (hp.not_ge hd).elim

theorem offered (h : x.Reliable p) (hen : Enough s p x.h x.r) : p ≤ (x.offer s).d := by
  obtain ⟨_,hk,hpay,hfast⟩ := hen
  have hu : x.r ≤ x.j := by unfold Node.h at hk; omega
  have hq : s.T x.level.r ≤ x.fuel := by
    unfold Node.h at hpay
    rw [Nat.add_sub_cancel_left] at hpay
    exact hpay
  rw [offer,ite_eq_left hu,s.complete _ _ hq]
  exact hfast _ _ _ x.seg (by have := x.room; omega) h.here

structure Invariant (s : Search) (p : ℕ) (x : Node) : Prop where
  reliable : x.Reliable p
  quality : p ≤ x.best.d → x.best.solves (65*2^x.h) (common x.e)
  promise : p ≤ x.best.d ∨ ∃ k ≤ x.r, Enough s p x.h k

namespace Active

variable (z : Active)

theorem offset (hk : k ≤ z.val.r-1) :
    follow z.val.e k z.val.i (z.val.r-k) =
    follow z.val.e k (pos z) (z.val.r-1-k) := by
  have := z.val.high
  rw [show z.val.r-k = z.val.r-1-k+1 by omega,follow,Nat.add_sub_of_le hk]
  rfl

theorem reliable (h : z.val.Reliable p) : (down s z).Reliable p := by
  refine ⟨?_,?_⟩
  · rw [same]
    have hm := choose_bounds z.val.e z.val.i (m z)
    have hu := space z
    apply le_trans _ h.1
    exact z.val.seg.mono hm.1 (show choose z.val.e z.val.i (m z) ≤ z.val.N by omega)
  · intro k h₁ h₂
    have hk : k ≤ z.val.r-1 := h₂
    have hx := h.2 k h₁ (by omega)
    dsimp only at hx
    rw [offset z hk] at hx
    exact hx

theorem preserve (h : Invariant s p z.val) (hp : 0 < p) : Invariant s p (down s z) := by
  refine ⟨reliable z h.reliable,?_,?_⟩
  · rw [same]
    change p ≤ (z.val.winner s).d →
      (z.val.winner s).solves (65*2^z.val.h) (common z.val.e)
    unfold winner
    rcases Offer.better_cases z.val.best (z.val.offer s) with he|he
    · rw [he]; exact h.quality
    · rw [he]; exact h.reliable.solves hp
  · rw [same]
    change p ≤ (z.val.winner s).d ∨ ∃ k ≤ z.val.r-1, Enough s p z.val.h k
    rw [winner,Offer.better_score]
    rcases h.promise with hb | ⟨k,hk,he⟩
    · exact Or.inl (hb.trans (le_max_left ..))
    by_cases hv : k = z.val.r
    · subst k
      exact Or.inl ((offered h.reliable he).trans (le_max_right ..))
    · exact Or.inr ⟨k,by omega,he⟩

end Active


/-- A telescoping bound pays for both the shrinking scans and the
growing timeouts. There is one additional transition per iteration. -/
theorem Invariant.finish {x : Node} (h : Invariant s p x) (hp : 0 < p) :
    ∃ n y, Until stop (body s) x n y ∧ n+x.fuel ≤ 3*x.size+2^x.h ∧
      y.best.solves (65*2^x.h) (common x.e) := by
  by_cases hl : x.stop
  · have hh : p ≤ x.best.d := by
      rcases h.promise with he|⟨k,hk,hg⟩
      · exact he
      have := hg.1
      unfold stop at hl
      omega
    refine ⟨0,x,.stop hl,?_,h.quality hh⟩
    have hv : x.fuel ≤ 2^x.h :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    omega
  let z : Active := ⟨x,hl⟩
  let v := Active.down s z
  have hv : Invariant s p v := Active.preserve z h hp
  obtain ⟨n,y,hu,ht,he⟩ := Invariant.finish hv hp
  have hr : v.h = x.h := Active.same _ _
  rw [hr] at ht he
  have hs : x.size = 2*v.size := Active.size_eq z
  have hf : v.fuel = 2*x.fuel := pow_succ' _ _
  have hq : 0 < v.size := pow_pos (by decide) _
  refine ⟨x.cost+1+n,y,.more hl ⟨hl,rfl,rfl⟩ hu,?_,he⟩
  unfold cost
  omega
termination_by x.r
decreasing_by
  change x.r-1 < x.r
  have := x.high
  omega

variable (s : Search)

def works (x : Node) (n g : ℕ) :=
  ∃ p, 0 < p ∧ Invariant s p x ∧ 69*2^x.h ≤ n ∧ common x.e = g

theorem program : Implements view Euclidean.data (works s) := by
  have h := (run s).after (Q:=fun x n y =>
      ∃ u, Until stop (body s) x n u ∧ u.best = y) saved (fun _ _ _ e => e)
  apply h.seq Offer.run
  rintro x n _ ⟨p,hp,hi,hc,rfl⟩
  obtain ⟨t,y,ht,hl,hs⟩ := hi.finish hp
  have hu : x.size ≤ 2^x.h :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  exact ⟨y.best,t,65*2^x.h,by omega,⟨y,ht,rfl⟩,hs⟩

end Node
end ShortGCD.Deterministic
