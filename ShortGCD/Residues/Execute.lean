module

public import ShortGCD.Residues.Table

@[expose] public section

/-! # Correctness on all pairs and the exact budget at a selected pair -/

namespace ShortGCD.Residues.Plan

open Register
variable {k n m g c a b : ℕ} {p q : Plan k} {u v : Store k} {i j d : Slot k}

def Agree (u v : Store k) (m : ℕ) := ∀ i : Slot k, i.val < m → v i = u i

structure Ready (v : Store k) (m : ℕ) : Prop where
  three : 3 ≤ m
  rem : v 2 = v 0 % v 1
  dvd : ∀ i : Slot k, i.val < m → Nat.gcd (v 0) (v 1) ∣ v i

lemma first_three (h : 3 ≤ m) (hd : d.val = m) (v : Store k) (c : ℕ) :
    Function.update v d c 0 = v 0 ∧ Function.update v d c 1 = v 1 ∧
    Function.update v d c 2 = v 2 := by
  have hn : ∀ i : Slot k, i.val < 3 → i ≠ d := by
    intro i hi e
    rw [e,hd] at hi
    omega
  exact ⟨Function.update_of_ne (hn 0 (show 0 < 3 by decide)) ..,
    Function.update_of_ne (hn 1 (show 1 < 3 by decide)) ..,
    Function.update_of_ne (hn 2 (show 2 < 3 by decide)) ..⟩

lemma Ready.next (h : Ready v m) (hd : d.val = m) (hc : Nat.gcd (v 0) (v 1) ∣ c) :
    Ready (Function.update v d c) (m+1) := by
  obtain ⟨h0,h1,h2⟩ := first_three h.three hd v c
  refine ⟨h.three.trans (Nat.le_succ _),by rw [h2,h0,h1,h.rem],?_⟩
  intro i hi
  rw [h0,h1]
  by_cases he : i = d
  · rw [he,Function.update_self]
    exact hc
  · have hn : i.val ≠ d.val := mt Fin.ext he
    rw [Function.update_of_ne he]
    exact h.dvd i (by omega)

lemma Agree.next (h : Agree u v m) (hd : d.val = m) (hi : i.val < m) (hj : j.val < m) :
    Agree (Function.update u d (u i%u j)) (Function.update v d (v i%v j)) (m+1) := by
  intro t ht
  by_cases e : t = d
  · simp [e,h i hi,h j hj]
  · have hn : t.val ≠ d.val := mt Fin.ext e
    rw [Function.update_of_ne e,Function.update_of_ne e,h _ (by omega)]

theorem Fits.execute (h : Fits u m g q) (hs : q ∈ p.nodes) (hv : Ready v m)
    (hr : 0 < v 2 ∨ q.right = 2) :
    ∃ n, All p.table (Nat.gcd (v 0) (v 1)) n (.guard (p.addr q),v) ∧
      (Agree u v m → g = Nat.gcd (v 0) (v 1) → n ≤ 2*q.len+6) := by
  induction h generalizing v with
  | @last u m g i j hi hj hz he =>
    by_cases h0 : v j = 0
    · exact ⟨_,fail hs h0,fun ha _ => (hz ((ha j hj).symm.trans h0)).elim⟩
    have hp : 0 < v 2 := by
      rcases hr with hr|hr
      · exact hr
      · rw [← show j = 2 from hr]; exact Nat.pos_of_ne_zero h0
    have hc := (Nat.dvd_mod_iff (hv.dvd j hj)).mpr (hv.dvd i hi)
    refine ⟨_,go hs h0 (p.ended hv.rem hp hc),fun ha hg => ?_⟩
    have eq : v i%v j = Nat.gcd (v 0) (v 1) := by rw [ha i hi,ha j hj,he,hg]
    have hp' : 0 < Nat.gcd (v 0) (v 1) := by
      rw [← TotalGuess.gcd_step,← hv.rem]
      exact Nat.gcd_pos_of_pos_right _ hp
    have h2 : (2 : Slot k).val < m := by change 2 < m; have := hv.three; omega
    rw [left,right,eq,cheap hp' (hv.dvd 2 h2) (Nat.gcd_dvd_right ..),len]
  | @more u m g i j d q hi hj hz hd _ ih =>
    by_cases h0 : v j = 0
    · exact ⟨_,fail hs h0,fun ha _ => (hz ((ha j hj).symm.trans h0)).elim⟩
    have hp : 0 < v 2 := by
      rcases hr with hr|hr
      · exact hr
      · rw [← show j = 2 from hr]; exact Nat.pos_of_ne_zero h0
    have hc := (Nat.dvd_mod_iff (hv.dvd j hj)).mpr (hv.dvd i hi)
    obtain ⟨h₀,h₁,h₂⟩ := first_three hv.three hd v (v i%v j)
    have hq : q ∈ p.nodes := closed hs (by simp [nodes,q.self])
    obtain ⟨n,hn,hb⟩ := ih hq (hv.next hd hc) (.inl (by rw [h₂]; exact hp))
    rw [h₀,h₁] at hn hb
    refine ⟨_,go hs h0 hn,fun ha hg => ?_⟩
    have := hb (ha.next hd hi hj) hg
    rw [len]
    omega


def boot (u : Store k) := Function.update u 2 (u 0 % u 1)

@[simp] lemma boot_zero (u : Store k) : boot u 0 = u 0 := Function.update_of_ne ne20.symm ..
@[simp] lemma boot_one (u : Store k) : boot u 1 = u 1 := Function.update_of_ne ne12 ..
@[simp] lemma boot_two (u : Store k) : boot u 2 = u 0 % u 1 := Function.update_self ..

lemma small (i : Slot k) (hi : i.val < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simp only [Fin.ext_iff]
  change i.val = 0 ∨ i.val = 1 ∨ i.val = 2
  omega

lemma ready (u : Store k) : Ready (boot u) 3 := by
  refine ⟨le_rfl,by simp,fun i hi => ?_⟩
  simp only [boot_zero,boot_one]
  rcases small i hi with rfl|rfl|rfl
  · rw [boot_zero]; exact Nat.gcd_dvd_left ..
  · rw [boot_one]; exact Nat.gcd_dvd_right ..
  · rw [boot_two]; exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right ..)).mpr (Nat.gcd_dvd_left ..)

theorem Fits.run (h : Fits (boot u) 3 (Nat.gcd (u 0) (u 1)) p) (he : p.right = 2)
    (v : Store k) :
    ∃ n, All p.table (Nat.gcd (v 0) (v 1)) n (.begin,v) ∧
      (v 0 = u 0 → v 1 = u 1 → n ≤ 2*p.len+8) := by
  by_cases hz : v 1 = 0
  · refine ⟨2,All.test rfl ?_,by omega⟩
    rw [ite_eq_left hz]
    exact All.halt rfl (by rw [hz,Nat.gcd_zero_right])
  obtain ⟨n,hn,hb⟩ := h.execute p.self (ready v) (.inr he)
  rw [boot_zero,boot_one] at hn hb
  refine ⟨n+2,All.test rfl ?_,?_⟩
  · rw [ite_eq_right hz]
    exact All.rem rfl hz hn
  intro h0 h1
  have ha : Agree (boot u) (boot v) 3 := by
    intro i hi
    rcases small i hi with rfl|rfl|rfl <;> simp [h0,h1]
  have := hb ha (by rw [h0,h1])
  omega

/-- All scratch values are allowed. The program is total on every
input pair, and meets the budget at the selected pair. -/
theorem realizes (hab : b < a) (hb : 0 < b) (hd : 3 ≤ TotalGuess.divisions a b)
    (hk : G a b ≤ k+2) :
    ∃ P : Program (k+3), P.Deterministic ∧
      (∀ v : Store k, ∃ n, All P.line (Nat.gcd (v 0) (v 1)) n (0,v)) ∧
      (∀ v : Store k, v 0 = a → v 1 = b →
        All P.line (Nat.gcd a b) (2*(G a b+2)+2) (0,v) ∧
        ∀ c z, P.Returns v c z → c ≤ G a b+2) := by
  let u := TailProgram.inputs (k+3) a b
  have h0 : u 0 = a := rfl
  have h1 : u 1 = b := rfl
  obtain ⟨p,hp,hl,he⟩ := build hab hb hd hk ((boot_zero u).trans h0)
    ((boot_one u).trans h1) (boot_two u)
  refine ⟨p.program,p.single,fun v => ?_,fun v ha hb => ?_⟩
  · obtain ⟨n,hn,_⟩ := hp.run he v
    exact ⟨n,hn.number⟩
  · obtain ⟨n,hn,ht⟩ := hp.run he v
    have hle := ht ha hb
    rw [ha,hb] at hn
    refine ⟨(hn.weaken (by omega : n ≤ 2*(G a b+2)+2)).number,?_⟩
    intro c z hr
    obtain ⟨j,d,h⟩ := ((ofLabels_returns p.table Label.begin ..).mp hr).run
    have hj := h.instructions hn
    have hs := spaced h
    change 2*c ≤ j+0 at hs
    omega

end ShortGCD.Residues.Plan
