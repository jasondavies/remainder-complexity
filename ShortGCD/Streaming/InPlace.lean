module

public import ShortGCD.Streaming

@[expose] public section

/-! # Streams of known length fitting in the registers

As each positive entry y arrives, replace the distinguished value x by
x % y when this is positive, retaining y. Otherwise keep y alone.
This preserves all common divisors while making the distinguished
value at most the least positive input so far. Then use pairs of Euclidean
steps until the remaining values have been absorbed.
-/

namespace ShortGCD.Streaming

open Primitive (Store)

namespace InPlace

open Finset

variable {k : ℕ}

/-- The sets of occupied and free slots are part of the finite control.
In the second phase only the occupied set is needed. -/
inductive Line (k : ℕ)
  | load (i : Fin k) (A F : Finset (Fin k))
  | next (i j : Fin k) (A F : Finset (Fin k))
  | reduce (i j : Fin k) (A F : Finset (Fin k))
  | select (i j : Fin k) (A F : Finset (Fin k))
  | finish (i : Fin k) (A : Finset (Fin k))
  | test (i j : Fin k) (A : Finset (Fin k))
  | second (i j : Fin k) (A : Finset (Fin k))
  | check (i j : Fin k) (A : Finset (Fin k))
  deriving DecidableEq, Fintype

def code : Line k → Instruction k (Line k)
  | .load i A F =>
      if h : F.Nonempty then
        let j := F.min' h
        .read i j (.next i j A (F.erase j))
      else .branch i (.finish i A) (.finish i A)
  | .next i j A F => .branch j (.load i A F) (.reduce i j A F)
  | .reduce i j A F => .rem i i j (.select i j A F)
  | .select i j A F => .branch i (.load j A F) (.load i (insert j A) F)
  | .finish i A =>
      if h : A.Nonempty then
        let j := A.min' h
        .rem j j i (.test i j A)
      else .read i i (.finish i A)
  | .test i j A => .branch j (.finish i (A.erase j)) (.second i j A)
  | .second i j A => .rem i i j (.check i j A)
  | .check i j A => .branch i (.finish j (A.erase j)) (.finish i A)

variable {i j : Fin k} {A F : Finset (Fin k)} {s : Store k}
variable {a b x y d g u t : ℕ} {xs : List ℕ}

def holds (s : Store k) (A : Finset (Fin k)) (d : ℕ) :=
  ∀ j ∈ A, ∃ y, s j = some y ∧ d ∣ y

lemma holds_update (hi : i ∉ A) (b : ℕ) :
    holds (Function.update s i (some b)) A d ↔ holds s A d := by
  have h : ∀ j ∈ A, j ≠ i := fun j hj e => hi (e ▸ hj)
  unfold holds
  exact forall_congr' fun j => forall_congr' fun hj => by rw [Function.update_of_ne (h j hj)]

lemma holds_insert (hi : s i = some a) :
    holds s (insert i A) d ↔ d ∣ a ∧ holds s A d := by
  simp [holds,hi]

lemma holds_erase (hj : j ∈ A) (hy : s j = some y) :
    holds s A d ↔ d ∣ y ∧ holds s (A.erase j) d := by
  simpa only [insert_erase hj] using holds_insert (A:=A.erase j) (d:=d) hy

lemma change_pair : d ∣ x ∧ d ∣ y ↔ d ∣ x%y ∧ d ∣ y :=
  ⟨fun h => ⟨(Nat.dvd_mod_iff h.2).mpr h.1,h.2⟩,
    fun h => ⟨(Nat.dvd_mod_iff h.2).mp h.1,h.2⟩⟩

lemma exact_pair (he : x%y = 0) : d ∣ x ∧ d ∣ y ↔ d ∣ y := by
  rw [change_pair,he]
  simp

lemma half (hy : y < x) (hp : 0 < y) : 2 * (x%y) ≤ x := by
  have h₁ := Nat.mod_lt x hp
  have h₂ : x%y ≤ x-y := by
    rw [Nat.mod_eq_sub_mod hy.le]
    exact Nat.mod_le _ _
  omega

lemma log_drop (hp : 0 < y) (hd : g ∣ y) (hy : 2*y ≤ x) :
    Nat.log 2 (y/g) < Nat.log 2 (x/g) := by
  have hg := Nat.pos_of_dvd_of_pos hd hp
  have h₁ := Nat.pow_log_le_self 2 (Nat.div_pos (Nat.le_of_dvd hp hd) hg).ne'
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_succ',Nat.le_div_iff_mul_le hg,Nat.mul_assoc]
  apply le_trans _ hy
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h₁).trans_eq (Nat.div_mul_cancel hd))

/-- A pair of divisions either discards a slot or halves the pivot. -/
theorem finish (hi : i ∉ A) (hs : s i = some x) (hx : 0 < x)
    (hd : ∀ d, d ∣ g ↔ d ∣ x ∧ holds s A d)
    (hc : 4*(A.card + Nat.log 2 (x/g))+1 ≤ t) :
    run code t (.finish i A) s [] = some g := by
  induction t using Nat.strong_induction_on generalizing s A i x with
  | h t ih =>
    by_cases hA : A.Nonempty
    · let j := A.min' hA
      have hj : j ∈ A := A.min'_mem hA
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      obtain ⟨y,hy,_⟩ := ((hd 1).mp (one_dvd _)).2 j hj
      have hsize := Finset.card_erase_add_one hj
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
      rw [Nat.add_comm] at hr
      let s₁ := Function.update s j (some (y%x))
      let s₂ := Function.update s₁ i (some (x%(y%x)))
      have hv₁ : s₁ i = some x := by simp [s₁,hji.symm,hs]
      have hv₂ : s₂ j = some (y%x) := by simp [s₂,s₁,hji]
      have he (d : ℕ) : d ∣ g ↔ (d ∣ y%x ∧ d ∣ x) ∧ holds s (A.erase j) d := by
        rw [hd, holds_erase hj hy, ← and_assoc, @and_comm (d ∣ x) (d ∣ y), change_pair]
      have hf (d : ℕ) : d ∣ g ↔
          (d ∣ x%(y%x) ∧ d ∣ y%x) ∧ holds s₂ (A.erase j) d := by
        have hi' : i ∉ A.erase j := fun h => hi (mem_of_mem_erase h)
        rw [he,@and_comm (d ∣ y%x) (d ∣ x),change_pair]
        unfold s₂ s₁
        rw [holds_update hi',holds_update (notMem_erase _ _)]
      rw [hr,run,code,dite_eq_left hA]
      simp only [← show j = A.min' hA from rfl,hy,hs,hx.ne',ite_false]
      change run code (r+3) (.test i j A) s₁ [] = _
      have hz : s₁ j = some (y%x) := Function.update_self ..
      rw [run,code]
      simp only [hz]
      by_cases h₁ : y%x = 0
      · simp only [h₁,ite_true]
        apply ih (r+2) (by omega) (fun h => hi (mem_of_mem_erase h)) hv₁ hx
        · intro d
          simpa [s₁,holds_update (notMem_erase _ _),h₁] using he d
        · omega
      simp only [h₁,ite_false,run,code,hv₁,hz,Function.update_self]
      change run code r (if x%(y%x) = 0 then .finish j (A.erase j) else .finish i A) s₂ [] = _
      have hyx := Nat.mod_lt y hx
      by_cases h₂ : x%(y%x) = 0
      · rw [ite_eq_left h₂]
        apply ih r (by omega) (notMem_erase _ _) hv₂ (Nat.pos_of_ne_zero h₁)
        · intro d
          simpa [h₂] using hf d
        · have : Nat.log 2 (y%x/g) ≤ Nat.log 2 (x/g) :=
            Nat.log_mono_right (Nat.div_le_div_right hyx.le)
          omega
      rw [ite_eq_right h₂]
      have hp := Nat.pos_of_ne_zero h₂
      apply ih r (by omega) hi (show s₂ i = some (x%(y%x)) from Function.update_self ..) hp
      · intro d
        rw [hf,holds_erase hj hv₂,and_assoc]
      · have hdiv := ((hf g).mp (dvd_refl _)).1.1
        have := log_drop hp hdiv (half hyx (Nat.pos_of_ne_zero h₁))
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA] at hd
      have hg : x = g := Nat.dvd_antisymm
        ((hd x).mpr ⟨dvd_refl _,by simp [holds]⟩) (((hd g).mp (dvd_refl _)).1)
      obtain _|t := t
      · omega
      simp only [run,code,dite_eq_right hA,hs,hg]

/-- A list either consists of zeros or has a positive entry at most b. -/
def Small (b : ℕ) (xs : List ℕ) :=
  (∀ z ∈ xs, z = 0) ∨ ∃ z ∈ xs, 0 < z ∧ z ≤ b

lemma Small.skip (hu : Small b (x::0::xs)) : Small b (x::xs) := by
  simpa [Small] using hu

lemma Small.reduce {p : ℕ} (hp : 0 < p) (hy : 0 < y)
    (hx : 0 < x → p ≤ x) (h : p ≤ y) (hu : Small b (x::y::xs)) :
    Small b (p::xs) := by
  rcases hu with h₀|⟨z,hz,hpos,hle⟩
  · exact (hy.ne' (h₀ y (by simp))).elim
  right
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ⟨p,List.mem_cons_self,hp,(hx hpos).trans hle⟩
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ⟨p,List.mem_cons_self,hp,h.trans hle⟩
  exact ⟨z,List.mem_cons_of_mem _ hz,hpos,hle⟩

/-- The first phase needs one free slot for each unread input. The
time bound may use any positive input divided by the eventual gcd. -/
theorem load (hi : i ∉ A) (hf : i ∉ F) (hdj : ∀ j ∈ F, j ∉ A)
    (hlen : F.card = xs.length) (hs : s i = some x)
    (hx : x = 0 → A = ∅) (hu : Small (u*g) (x::xs))
    (hd : ∀ d, d ∣ g ↔ d ∣ x ∧ holds s A d ∧ ∀ y ∈ xs, d ∣ y)
    (hc : 8*xs.length + 4*(A.card + Nat.log 2 u)+2 ≤ t) :
    run code t (.load i A F) s xs = some g := by
  induction xs generalizing s t A F i x with
  | nil =>
    have hem : ¬F.Nonempty := by simpa using hlen
    have hxu : x ≤ u*g := by
      rcases hu with h|⟨z,hz,_,hz'⟩
      · simp [h x List.mem_cons_self]
      · exact (List.mem_singleton.mp hz) ▸ hz'
    have hn : x/g ≤ u := Nat.div_le_of_le_mul (hxu.trans_eq (Nat.mul_comm _ _))
    have hl := Nat.log_mono_right (b:=2) hn
    obtain _ | r := t
    · omega
    rw [run,code,dite_eq_right hem]
    simp only [hs,ite_self]
    rcases x.eq_zero_or_pos with h₀ | h₀
    · have hg : x = g := by
        rw [hx h₀] at hd
        exact Nat.dvd_antisymm ((hd x).mpr ⟨dvd_refl _,by simp [holds]⟩)
          (((hd g).mp (dvd_refl _)).1)
      rw [hx h₀]
      obtain _|r := r
      · omega
      simp [run, code, hs,hg]
    exact finish hi hs h₀ (by simpa using hd) (by omega)
  | cons y xs ih =>
    rw [List.length_cons] at hlen hc
    have hF : F.Nonempty := card_pos.mp (by omega)
    let j := F.min' hF
    have hj : j ∈ F := F.min'_mem hF
    have hji : j ≠ i := ne_of_mem_of_not_mem hj hf
    have hjA := hdj j hj
    have hlen' : (F.erase j).card = xs.length := by
      have := Finset.card_erase_add_one hj
      omega
    have hdj' : ∀ a ∈ F.erase j, a ∉ A := fun a ha => hdj a (mem_of_mem_erase ha)
    let s₁ := Function.update s j (some y)
    let s₂ := Function.update s₁ i (some (x%y))
    have hv : s₂ i = some (x%y) := Function.update_self ..
    have hw : s₂ j = some y := by simp [s₂,s₁,hji]
    have he (d : ℕ) : d ∣ g ↔
        (d ∣ x ∧ d ∣ y) ∧ holds s₂ A d ∧ ∀ b ∈ xs, d ∣ b := by
      unfold s₂ s₁
      rw [hd,holds_update hi,holds_update hjA,List.forall_mem_cons]
      tauto
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
    rw [Nat.add_comm] at hr
    rw [hr,run,code,dite_eq_left hF]
    change run code (r+3) (.next i j A (F.erase j)) s₁ xs = _
    have hv' : s₁ i = some x := by simp [s₁,hji.symm,hs]
    have hw' : s₁ j = some y := Function.update_self ..
    rw [run,code]
    simp only [hw']
    have hf' : i ∉ F.erase j := fun h => hf (mem_of_mem_erase h)
    rcases y.eq_zero_or_pos with rfl|hy
    · rw [ite_eq_left rfl]
      apply ih hi hf' hdj' hlen' hv' hx hu.skip
      · intro d
        unfold s₁
        rw [hd,holds_update hjA,List.forall_mem_cons]
        simp
      · omega
    rw [ite_eq_right hy.ne']
    simp only [run,code,hv',hw',hy.ne',ite_false,Function.update_self]
    by_cases h₀ : x%y = 0
    · rw [ite_eq_left h₀]
      have hle : 0 < x → y ≤ x := fun h => Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero h₀)
      apply ih hjA (notMem_erase _ _) hdj' hlen' hw (by simp [hy.ne'])
        (hu.reduce hy hy hle le_rfl)
      · intro d
        rw [he,exact_pair h₀]
      · omega
    rw [ite_eq_right h₀]
    have hi' : i ∉ insert j A := by simp [hji.symm,hi]
    have he' : ∀ a ∈ F.erase j, a ∉ insert j A := by
      intro a ha
      simp [(mem_erase.mp ha).1,hdj' a ha]
    apply ih hi' hf' he' hlen' hv (by simp [h₀])
      (hu.reduce (Nat.pos_of_ne_zero h₀) hy (fun _ => Nat.mod_le _ _) (Nat.mod_lt _ hy).le)
    · intro d
      rw [he,change_pair,holds_insert hw]
      tauto
    · rw [card_insert_of_notMem hjA]
      omega

/-- One fixed table for k+1 registers. Only its initial line depends
on the known length n+1. -/
theorem start {n k : ℕ} (hn : n ≤ k) :
    ∃ l : Line (k+1), ∀ (a : ℕ) (xs : List ℕ) (g u : ℕ) (s : Store (k+1)),
      s 0 = some a → xs.length = n →
      (∀ d, d ∣ g ↔ d ∣ a ∧ ∀ z ∈ xs, d ∣ z) → Small (u*g) (a::xs) →
      run code (8*n + 4*Nat.log 2 u + 2) l s xs = some g := by
  have hcard : n ≤ (univ.erase (0 : Fin (k+1))).card := by simpa using hn
  obtain ⟨F,hF,he⟩ := exists_subset_card_eq hcard
  have hf : (0 : Fin (k+1)) ∉ F := fun h => notMem_erase _ _ (hF h)
  refine ⟨.load 0 ∅ F,fun a xs g u s hs hx hd hu => ?_⟩
  apply load (notMem_empty _) hf (by simp) (he.trans hx.symm) hs (by simp) hu
  · simpa [holds] using hd
  · simp [hx]

end InPlace

end ShortGCD.Streaming
