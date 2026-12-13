module

public import ShortGCD.Residues.Schedule
public import ShortGCD.RegisterSeparation

@[expose] public section

/-! # The joint spectrum of the three costs

Prepending an appropriate Euclidean quotient increases both the
division count and the generation cost by exactly one. Combining
this operation with the short examples realizes every intermediate
cost at any prescribed positive gcd.
-/

namespace ShortGCD.Residues
open Finset TotalGuess

variable {a b r n g t d : ℕ} {S T : Finset ℕ}

/-- After the first division, any use of the original dividend can
be replaced by the first remainder, or skipped. -/
lemma discard (hab : b < a) (hr : r < b)
    (he : ∀ v, 0 < v → v ≤ b → a%v = r%v) (h : Derives S n T)
    (hs : ∀ z ∈ S, z = a ∨ z = 0 ∨ z ∈ ({b,r} : Finset ℕ)) :
    ∃ j ≤ n, ∃ U, Derives {b,r} j U ∧
      ∀ z ∈ T, z = a ∨ z = 0 ∨ z ≤ b ∧ z ∈ U := by
  induction h with
  | refl =>
    refine ⟨0,le_rfl,_,.refl _,fun z hz => ?_⟩
    have h := hs z hz
    simp only [mem_insert,mem_singleton] at h ⊢
    grind
  | @step T n x y h hx hy hp ih =>
    obtain ⟨j,hj,U,hu,hU⟩ := ih
    have hx' := hU x hx
    have hy' := hU y hy
    by_cases trivial : x%y = 0 ∨ x%y = x
    · refine ⟨j,by omega,U,hu,fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · rcases trivial with ht|ht
        · exact .inr (.inl ht)
        · rw [ht]
          exact hx'
      · exact hU z hz
    have hlt : y < x := by
      by_contra! hl
      rcases hl.eq_or_lt with rfl|hl
      · exact trivial (.inl (Nat.mod_self _))
      · exact trivial (.inr (Nat.mod_eq_of_lt hl))
    have hyU : y ≤ b ∧ y ∈ U := (hy'.resolve_left (by omega)).resolve_left hp.ne'
    obtain ⟨w,hw,hw'⟩ : ∃ w ∈ U, x%y = w%y := by
      rcases hx' with rfl|hx0|⟨_,hxU⟩
      · exact ⟨r,hu.subset (by simp),he _ hp hyU.1⟩
      · omega
      · exact ⟨x,hxU,rfl⟩
    refine ⟨j+1,by omega,_,.step hu hw hyU.2 hp,fun z hz => ?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact .inr (.inr ⟨(Nat.mod_lt _ hp).le.trans hyU.1,by rw [hw']; simp⟩)
    exact (hU z hz).imp_right (Or.imp_right (And.imp_right mem_insert_of_mem))

theorem prepend (hb : r < b) (hr : 0 < r) (hn : 2 ≤ divisions b r) :
    ∃ a, b < a ∧ a%b = r ∧ Nat.gcd a b = Nat.gcd b r ∧
      divisions a b = divisions b r+1 ∧ G a b = G b r+1 := by
  let a := r + b.factorial
  have hp := hr.trans hb
  have he (v) (hv : 0 < v) (hv' : v ≤ b) : a%v = r%v :=
    (Nat.left_modEq_add_iff.mpr (Nat.dvd_factorial hv hv')).symm
  have ha : b < a := by
    have := Nat.le_of_dvd (Nat.factorial_pos b) (Nat.dvd_factorial hp le_rfl)
    omega
  have hm := (he b hp le_rfl).trans (Nat.mod_eq_of_lt hb)
  have hg : Nat.gcd a b = Nat.gcd b r := by rw [← gcd_step,hm]
  have hd : divisions a b = divisions b r+1 := by rw [divisions_step _ hp.ne',hm]
  refine ⟨a,ha,hm,hg,hd,le_antisymm ?_ ?_⟩
  · have h₁ : Derives {a,b} 1 (insert (a%b) {a,b}) :=
      .step (.refl _) (by simp) (by simp) hp
    rw [add_comm]
    apply G_le
    rw [hg]
    apply h₁.then_generate
    apply (generates_G b r).enlarge
    intro z hz
    simp [hm] at hz ⊢
    tauto
  · obtain ⟨l,hl,hv,hg',_⟩ := schedule ha hp (by omega)
    rw [hm] at hv
    obtain ⟨j,hj,U,hu,hU⟩ := discard ha hb he (validFrom_derives hv) (by simp)
    have h := hU _ (mem_union_left _ (List.mem_toFinset.mpr hg'))
    have hlo := Nat.gcd_pos_of_pos_right a hp
    have hhi := (Nat.le_of_dvd hp (Nat.gcd_dvd_right a b)).trans_lt ha
    have hmem := ((h.resolve_left hhi.ne).resolve_left hlo.ne').2
    rw [hg] at hmem
    exact hl ▸ Nat.succ_le_succ (G_le (a:=b) (b:=r) ⟨j,U,hj,hu,hmem⟩)


lemma costs (hab : b < a) (hb : 0 < b) :
    min (divisions a b-1) 2 ≤ G a b ∧ G a b < divisions a b := by
  refine ⟨?_,(G_lt_callsGcd (hb.trans hab) hb hab.ne').trans_le
    (OptimalPaths.certificate_bound a b)⟩
  by_cases h : 3 ≤ divisions a b
  · exact (min_le_right _ _).trans (cost_two hab hb h)
  by_cases hz : G a b = 0
  · obtain ⟨l,hl,hv,hg,_⟩ := minimal_list (hb.trans hab) b
    rw [hz] at hl
    rw [List.length_eq_zero_iff.mp hl] at hg
    have hlt := (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)).trans_lt hab
    have he : Nat.gcd a b = b := by simpa [hlt.ne] using hg
    have hd := Nat.gcd_dvd_left a b
    rw [he] at hd
    rw [divisions_step a hb.ne',Nat.mod_eq_zero_of_dvd hd,divisions_zero]
    omega
  omega

lemma fill (hg : 0 < g) (ht : 2 ≤ t) (hl : t < n) :
    ∃ a b, 0 < b ∧ b < a ∧ Nat.gcd a b = g ∧ divisions a b = n ∧ G a b = t := by
  induction t,ht using Nat.le_induction generalizing n with
  | base =>
    by_cases hn : n = 3
    · obtain ⟨a,b,hb,ha,_,he,hd,hc,_⟩ := OptimalPaths.examples 2 hg
      exact ⟨a,b,hb,ha,he,by omega,hc⟩
    obtain ⟨_,he,hd,h⟩ := ThreeRegisters.examples (show 4 ≤ n by omega) hg
    exact ⟨_,_,Nat.mul_pos hg (Nat.fib_pos.mpr (by omega)),h.1,he,hd,h.2.2.2.2.1⟩
  | succ t ht ih =>
    obtain ⟨b,r,hr,hb,he,hd,hc⟩ := ih (show t < n-1 by omega)
    obtain ⟨a,ha,_,hg',hd',hc'⟩ := prepend hb hr (by omega)
    exact ⟨a,b,hr.trans hb,ha,hg'.trans he,by omega,by omega⟩

/-- **Joint spectrum.** At every Euclidean length and every positive
gcd, all intermediate generation costs occur. The other two costs
are then determined, with and without the test for one. -/
theorem spectrum (hg : 0 < g) (hn : 0 < n) (t d : ℕ) :
    (∃ a b, 0 < b ∧ b < a ∧ Nat.gcd a b = g ∧ divisions a b = n ∧
      G a b = t ∧ Book.callsGcd a b = d ∧
      Book.callsRemGcd a b = (if g = 1 then t else d) ∧
      Book.callsCoprimeness a b = (if g = 1 then t else d)) ↔
    min (n-1) 2 ≤ t ∧ t < n ∧ d = min n (t+2) := by
  constructor
  · rintro ⟨a,b,hb,ha,_,rfl,rfl,rfl,_⟩
    exact ⟨(costs ha hb).1,(costs ha hb).2,Book.callsGcd_exact ha hb⟩
  rintro ⟨hl,ht,rfl⟩
  obtain ⟨a,b,hb,ha,he,hd,hc⟩ :
      ∃ a b, 0 < b ∧ b < a ∧ Nat.gcd a b = g ∧ divisions a b = n ∧ G a b = t := by
    by_cases h : 2 ≤ t
    · exact fill hg h ht
    obtain ⟨a,b,hb,ha,_,he,hd,hc,_⟩ := OptimalPaths.examples t hg
    exact ⟨a,b,hb,ha,he,by omega,hc⟩
  have hh := Book.callsGcd_exact ha hb
  rw [hd,hc] at hh
  refine ⟨a,b,hb,ha,he,hd,hc,hh,?_⟩
  rw [Book.callsCoprimeness_eq_callsRemGcd,and_self,Book.callsRemGcd_eq]
  split
  next h => exact (callsRemGcd_eq_G (he.trans h)).trans hc
  next h =>
    rw [callsRemGcd_eq_callsGcd (fun e => h (he.symm.trans e.gcd_eq_one))]
    exact (Book.callsGcd_eq ..).symm.trans hh

end ShortGCD.Residues
