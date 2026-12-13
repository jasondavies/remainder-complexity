module

public import ShortGCD.Acceleration.Gaps

@[expose] public section

/-! # Constructing an independent pair from a finite family of rows
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {T : Finset ℕ} {f : Formula} {F P M : ℕ → Formula}

def allowance (B g : ℕ) := 2^B * cost B g

theorem room_margin (s : Window.Bounded C e N) (hc : 0 < C)
    (hr : EnoughRoom C n d N) (h : Formula.Legal e n d f)
    (hp : 0 < f.run e) :
    allowance (height C n d) (Nat.gcd (e 0) (e 1)) * 2^height C n d < f.run e := by
  have hl := height_lower hc n d
  unfold EnoughRoom at hr
  let i := 2*(height C n d+1)+1
  have hi : i ≤ N := by unfold i; omega
  have hb := positive_later s.toSegment hi (height_of_get hc s hi h.get) hp
  rw [allowance,cost,← two_mul,← pow_succ',← mul_assoc,← pow_add,mul_right_comm,← pow_add]
  exact (buffer s.toSegment (i:=i) (by unfold i; omega)).trans_le hb

theorem opening_pair (s : Window.Bounded C e N) (hc : 0 < C)
    (hr : EnoughRoom C n d N) {g : Formula} (hf : Formula.Legal e n d f)
    (hg : Formula.Legal e n d g) (hp : 0 < f.run e)
    (h : Nat.gcd (f.run e) (g.run e) ≤ allowance (height C n d) (Nat.gcd (e 0) (e 1))) :
    0 < g.run e ∧ det (f.row e) (g.row e) ≠ 0 := by
  have hy : 0 < g.run e := by
    by_contra! hz
    rw [show g.run e = 0 by omega,Nat.gcd_zero_right] at h
    exact (room_margin s hc hr hf hp).not_ge (h.trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have hh := (Nat.mul_le_mul_right _ h).trans_lt (room_margin s hc hr hg hy)
  have hl := height_lower hc n d
  unfold EnoughRoom at hr
  have hn : n ≤ N := by omega
  exact ⟨hy,independent (hf.value s.toSegment hn) (hg.value s.toSegment hn)
    (hg.bound hc s (by omega)) hh⟩

theorem ready_list (p : Available e n d T F) (hc : 0 < C) (hH : 0 < H)
    (s : Window.Bounded C e N) (hr : EnoughRoom C n (d+(H+5)) N)
    (h : Ready (· ∈ T) (H+5) H
      (allowance (height C n (d+(H+5))) (Nat.gcd (e 0) (e 1)))) :
    FromSet e n d H T F := by
  obtain ⟨x,y,hx,hxy,hg,ha,hu⟩ := h
  obtain ⟨P,hP⟩ := Formula.choose_over (v:=fun k => k*x) (I:=Icc 1 H)
    (T:=T) (t:=H+5) (fun k hk => ha k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  obtain ⟨M,hM⟩ := Formula.choose_over (v:=fun k => y+k*x) (I:=Icc 0 H)
    (T:=T) (t:=H+5) (fun k hk => hu k (mem_Icc.mp hk).2)
  have h₁ : ∀ k ∈ Icc 1 H, Formula.Legal e n (d+(H+5)) ((P k).plug F) ∧
      ((P k).plug F).run e = k*x := by
    intro k hk
    obtain ⟨hv,he⟩ := (hP k hk).1.expand p
    exact ⟨hv,he.trans (hP k hk).2⟩
  have h₂ : ∀ k ∈ Icc 0 H, Formula.Legal e n (d+(H+5)) ((M k).plug F) ∧
      ((M k).plug F).run e = y+k*x := by
    intro k hk
    obtain ⟨hv,he⟩ := (hM k hk).1.expand p
    exact ⟨hv,he.trans (hM k hk).2⟩
  obtain ⟨hp,he⟩ := h₁ 1 (mem_Icc.mpr ⟨le_rfl,hH⟩)
  obtain ⟨hm,he'⟩ := h₂ 0 (mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩)
  simp only [one_mul,zero_mul,add_zero] at he he'
  have hh := opening_pair s hc hr hp hm (by rwa [he]) (by rwa [he,he'])
  rw [he'] at hh
  have hP' := fun k hk => (hP k hk).1
  have hM' := fun k hk => (hM k hk).1
  refine ⟨x,y,P,M,hh.1,hxy,hP',hM',⟨h₁,h₂,hh.2⟩,?_,?_⟩
  · exact new_bill hP' hM' (fun _ h => h.bill.2)
  · exact new_bill hP' hM'
      (fun _ h => (Nat.le_succ _).trans (h.bill.1.le.trans h.bill.2))
theorem sparse_integer (p : Available e n d T F) (hc : 0 < C) (hH : 0 < H)
    (s : Window.Bounded C e N) (hr : EnoughRoom C n (d+(H+5)) N)
    (hg : DisjointGaps e T F) (hcomp : ∀ x ∈ T, ∀ y ∈ T, x < 2*y)
    {U : ℕ} (hsize : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T, a < b → x ≤ U*(b-a))
    (hu : U ≤ 2^(2^t)) (hcard : sparseSize H*(t+1) ≤ #T) :
    FromSet e n d H T F := by
  let B := height C n (d+(H+5))
  let G := cost B (Nat.gcd (e 0) (e 1))
  have h : Points (· ∈ T) 0 (min U (2^B)) G T := by
    refine ⟨fun _ hx => .leaf hx,hcomp,?_,?_⟩
    · intro x hx a ha b hb hab
      have h₁ := hsize x hx a ha b hb hab
      have h₂ : x ≤ 2^B*(b-a) := p.ratio hc s hr (by omega) hx ha hb hab (hcomp b hb a ha)
      rcases le_total U (2^B) with h|h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    · intro a ha b hb hab x hx hxa hxb y hy hya hyb hne
      exact p.pair_bound hc s hr (by omega) hg ha hb hab hx hxa hxb hy hya hyb hne
  apply ready_list p hc hH s hr
  exact (h.ready hcard ((min_le_left ..).trans hu)).mono (by omega)
    (Nat.mul_le_mul_right G (min_le_right U (2^B)))

end ShortGCD.Acceleration.Formal
