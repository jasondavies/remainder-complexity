module

public import ShortGCD.CoprimeCertificate

@[expose] public section

/-! # Increasing realizations of finite remainder diagrams

Build the images in order of their original values. Each positive
image has its own factor coprime to all the other such factors.
It can also share a fixed factor `k`, according to a prescribed
residue. We need a compatibility condition only at divisors carrying
the shared factor.
-/

namespace ShortGCD.Residues
open Finset

variable {F : Finset RemFact} {k n x v z : ℕ} {m π t : ℕ → ℕ}

lemma large_crt (A M : ℕ → ℕ) (B n : ℕ) (hp : ∀ i ≤ n, 0 < M i)
    (hc : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → Nat.Coprime (M i) (M j)) :
    ∃ p > B, ∀ i ≤ n, p ≡ A i [MOD M i] := by
  let I := range (n+1)
  have hi : ∀ i, i ∈ I ↔ i ≤ n := by simp [I]
  obtain ⟨p,hp'⟩ := Nat.chineseRemainderOfFinset A M I
    (fun i h => (hp i ((hi i).mp h)).ne')
    (fun i a j b => hc i ((hi i).mp a) j ((hi j).mp b))
  have hM : 0 < ∏ i ∈ I, M i := prod_pos (fun i h => hp i ((hi i).mp h))
  refine ⟨(B+1)*(∏ i ∈ I, M i)+p,?_,fun i h => ?_⟩
  · have := Nat.le_mul_of_pos_right (B+1) hM
    omega
  · have d := dvd_prod_of_mem M ((hi i).mpr h)
    exact (Nat.right_modEq_add_iff.mpr (d.trans (dvd_mul_left _ (B+1)))).symm.trans
      (hp' i ((hi i).mpr h))

/-- Reserve the residue `k` modulo `k²` for a multiple of `k`.
This ensures that its quotient is coprime to `k`. -/
lemma factor {p r : ℕ} (hk : 0 < k) (hp : k < p)
    (hr : r ≠ 0 → Nat.Coprime r k) (he : p ≡ (if r = 0 then k else r) [MOD k*k]) :
    p ≡ r [MOD k] ∧ ∃ u > 1, Nat.Coprime k u ∧ p = (if r = 0 then k else 1)*u := by
  have hm := he.of_dvd (dvd_mul_right k k)
  by_cases h : r = 0
  · subst r
    simp only at hm he ⊢
    have hd := hm.trans Nat.modulus_modEq_zero
    refine ⟨hd,?_⟩
    obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp hd
    rw [hu] at hp he
    have hu' : u ≡ 1 [MOD k] := Nat.ModEq.mul_left_cancel' hk.ne' (by simpa using he)
    exact ⟨u,lt_of_mul_lt_mul_left' (by simpa using hp : k*1 < k*u),
      Nat.Coprime.symm (by rw [Nat.coprime_iff_gcd_eq_one,hu'.gcd_eq,Nat.gcd_one_left]),hu⟩
  · rw [ite_eq_right h] at hm ⊢
    exact ⟨hm,p,by omega, Nat.Coprime.symm
      (by rw [Nat.coprime_iff_gcd_eq_one,hm.gcd_eq,(hr h).gcd_eq_one]),(one_mul _).symm⟩

/-- Values and private factors assigned through index `n`. -/
structure Stage (F : Finset RemFact) (k : ℕ) (m : ℕ → ℕ) (n : ℕ) (π t : ℕ → ℕ) : Prop where
  zero : π 0 = 0
  inc : ∀ {x y}, x < y → y ≤ n → π x < π y
  pos : ∀ {x}, 0 < x → x ≤ n → 0 < t x
  cop : ∀ {x}, 0 < x → x ≤ n → Nat.Coprime k (t x)
  pair : ∀ {x y}, 0 < x → x ≤ n → 0 < y → y ≤ n → x ≠ y → Nat.Coprime (t x) (t y)
  split : ∀ {x}, 0 < x → x ≤ n → π x = (if m x = 0 then k else 1)*t x
  residue : ∀ {x}, x ≤ n → π x ≡ m x [MOD k]
  rem : ∀ {x v z}, (x,v,z) ∈ F → v < x → x ≤ n → π x % π v = π z

namespace Stage

lemma private_coprime (h : Stage F k m n π t)
    (hx : 0 < x) (hn : x ≤ n) (hv : 0 < v) (hv' : v ≤ n) (hne : x ≠ v) :
    Nat.Coprime (π x) (t v) := by
  rw [h.split hx hn]
  have hc := h.pair hx hn hv hv' hne
  split
  · exact (h.cop hv hv').mul_left hc
  · simpa using hc


/-- One CRT system prescribes the next image against all earlier divisors.
An exact division is allowed only when the divisor has trivial private factor. -/
lemma next_image (h : Stage F k m n π t) (hs : SoundRems F) (hk : 0 < k)
    (hu : m (n+1) ≠ 0 → Nat.Coprime (m (n+1)) k)
    (hr : ∀ v z, (n+1,v,z) ∈ F → v ≤ n → m v = 0 → m (n+1) = m z)
    (hz : ∀ v, (n+1,v,0) ∈ F → v ≤ n → t v = 1) :
    ∃ p u, π n < p ∧ 1 < u ∧ Nat.Coprime k u ∧
      p = (if m (n+1) = 0 then k else 1)*u ∧ p ≡ m (n+1) [MOD k] ∧
      (∀ v, 0 < v → v ≤ n → Nat.Coprime u (t v)) ∧
      (∀ v z, (n+1,v,z) ∈ F → v ≤ n → p % π v = π z) := by
  let M (i : ℕ) := if i = 0 then k*k else t i
  let A (i : ℕ) := if i = 0 then (if m (n+1) = 0 then k else m (n+1)) else
    if (n+1,i,(n+1)%i) ∈ F then π ((n+1)%i) else 1
  have hM : ∀ i ≤ n, 0 < M i := by
    intro i hi
    unfold M
    split
    · positivity
    · exact h.pos (by omega) hi
  have hC : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → Nat.Coprime (M i) (M j) := by
    intro i hi j hj hij
    unfold M
    split_ifs with hi' hj'
    · omega
    · have hkj := h.cop (show 0 < j by omega) hj
      exact hkj.mul_left hkj
    · have hki := (h.cop (show 0 < i by omega) hi).symm
      exact hki.mul_right hki
    · exact h.pair (by omega) hi (by omega) hj hij
  obtain ⟨p,hp,hp'⟩ := large_crt A M (max k (π n)) n hM hC
  obtain ⟨hk',hn⟩ := max_lt_iff.mp hp
  obtain ⟨hp0,u,hu',hku,hpu⟩ := factor hk hk' hu (by simpa [M,A] using hp' 0 (Nat.zero_le _))
  refine ⟨p,u,hn,hu',hku,hpu,hp0,?_,?_⟩
  · intro v hv hv'
    have hm : p ≡ A v [MOD t v] := by simpa [M,hv.ne'] using hp' v hv'
    have hc : Nat.Coprime (A v) (t v) := by
      simp only [A,ite_eq_right hv.ne']
      split
      next hf =>
        by_cases he : (n+1)%v = 0
        · rw [he] at hf
          simp [hz v hf hv']
        · have hlt := Nat.mod_lt (n+1) hv
          exact h.private_coprime (by omega) (by omega) hv hv' hlt.ne
      next => simp
    apply Nat.Coprime.of_dvd_left (show u ∣ p by rw [hpu]; exact dvd_mul_left _ _)
    rw [Nat.coprime_iff_gcd_eq_one,hm.gcd_eq,hc.gcd_eq_one]
  · intro v z hf hv'
    obtain ⟨hv,he⟩ := hs _ hf
    dsimp only at hv he
    have hvp := Nat.pos_of_ne_zero hv
    have hlt : z < v := he.trans_lt (Nat.mod_lt _ hvp)
    apply Nat.mod_eq_of_modEq _ (h.inc hlt hv')
    have hm : p ≡ π z [MOD t v] := by
      simpa [M,A,hv,← he,hf] using hp' v hv'
    rw [h.split hvp hv']
    split
    next hmv =>
      apply (Nat.modEq_and_modEq_iff_modEq_mul (h.cop hvp hv')).mp
      refine ⟨hp0.trans ?_,hm⟩
      rw [hr v z hf hv' hmv]
      exact (h.residue (hlt.le.trans hv')).symm
    next => simpa using hm


lemma extend (h : Stage F k m n π t) (hs : SoundRems F) (hk : 0 < k)
    (hu : ∀ x, m x ≠ 0 → Nat.Coprime (m x) k)
    (hr : ∀ x v z, (x,v,z) ∈ F → v < x → m v = 0 → m x = m z)
    (hz : ∀ v, (n+1,v,0) ∈ F → v ≤ n → t v = 1) :
    ∃ π' t', Stage F k m (n+1) π' t' ∧
      (∀ i ≤ n, π' i = π i ∧ t' i = t i) ∧ 1 < t' (n+1) := by
  obtain ⟨p,u,hp,hu',hku,hpu,hm,hc,hf⟩ := next_image h hs hk (hu _)
    (fun v z e l => hr _ v z e (Nat.lt_succ_of_le l)) hz
  let P := Function.update π (n+1) p
  let T := Function.update t (n+1) u
  have pn : P (n+1) = p := Function.update_self _ _ _
  have tn : T (n+1) = u := Function.update_self _ _ _
  have pv {i} (hi : i ≤ n) : P i = π i := Function.update_of_ne (by omega) _ _
  have tv {i} (hi : i ≤ n) : T i = t i := Function.update_of_ne (by omega) _ _
  refine ⟨P,T,?_,fun _ hi => ⟨pv hi,tv hi⟩,tn.symm ▸ hu'⟩
  refine ⟨(pv (Nat.zero_le _)).trans h.zero,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij hj
    rw [pv (show i ≤ n by omega)]
    rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · rw [pv (by omega)]
      exact h.inc hij (by omega)
    · rw [pn]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hi|rfl
      · exact (h.inc hi le_rfl).trans hp
      · exact hp
  · intro i hi hi'
    rcases Nat.lt_or_eq_of_le hi' with he|rfl
    · rw [tv (by omega)]
      exact h.pos hi (by omega)
    · rw [tn]; omega
  · intro i hi hi'
    rcases Nat.lt_or_eq_of_le hi' with he|rfl
    · rw [tv (by omega)]
      exact h.cop hi (by omega)
    · rw [tn]; exact hku
  · intro i j hi hi' hj hj' hij
    rcases Nat.lt_or_eq_of_le hi' with ei|rfl
    · rw [tv (show i ≤ n by omega)]
      rcases Nat.lt_or_eq_of_le hj' with ej|rfl
      · rw [tv (by omega)]
        exact h.pair hi (by omega) hj (by omega) hij
      · rw [tn]
        exact (hc i hi (by omega)).symm
    · rw [tn,tv (by omega)]
      exact hc _ hj (by omega)
  · intro i hi hi'
    rcases Nat.lt_or_eq_of_le hi' with he|rfl
    · rw [pv (by omega),tv (by omega)]
      exact h.split hi (by omega)
    · rw [pn,tn]; exact hpu
  · intro i hi'
    rcases Nat.lt_or_eq_of_le hi' with he|rfl
    · rw [pv (by omega)]; exact h.residue (by omega)
    · rw [pn]; exact hm
  · intro i j z e hj hi
    obtain ⟨hj',he⟩ := hs _ e
    dsimp only at hj' he
    have hlt := he.trans_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hj'))
    rw [pv (show j ≤ n by omega),pv (show z ≤ n by omega)]
    rcases Nat.lt_or_eq_of_le hi with h₁|rfl
    · rw [pv (by omega)]
      exact h.rem e hj (by omega)
    · rw [pn]
      exact hf _ _ e (by omega)


/-- Grow a stage without changing any earlier label. Every new
private factor is greater than one. -/
theorem grow (h : Stage F k m n π t) (hs : SoundRems F) (hk : 0 < k)
    (hu : ∀ x, m x ≠ 0 → Nat.Coprime (m x) k)
    (hr : ∀ x v z, (x,v,z) ∈ F → v < x → m v = 0 → m x = m z)
    {N : ℕ} (hN : n ≤ N)
    (hz : ∀ x v, (x,v,0) ∈ F → v < x → x ≤ N → v ≤ n ∧ t v = 1) :
    ∃ π' t', Stage F k m N π' t' ∧ (∀ i ≤ n, π' i = π i ∧ t' i = t i) ∧
      ∀ i, n < i → i ≤ N → 1 < t' i := by
  induction N,hN using Nat.le_induction with
  | base => exact ⟨π,t,h,by simp,fun i hi hi' => by omega⟩
  | succ N hn ih =>
    obtain ⟨P,T,H,e,b⟩ := ih (fun x v f d l => hz x v f d (Nat.le_succ_of_le l))
    have h0 (v) (f : (N+1,v,0) ∈ F) (hv : v ≤ N) : T v = 1 := by
      obtain ⟨hv',ht⟩ := hz _ _ f (Nat.lt_succ_of_le hv) le_rfl
      exact (e v hv').2.trans ht
    obtain ⟨P',T',H',e',b'⟩ := H.extend hs hk hu hr h0
    refine ⟨P',T',H',fun i hi => ?_,fun i hi hi' => ?_⟩
    · obtain ⟨ep,et⟩ := e' i (hi.trans hn)
      exact ⟨ep.trans (e i hi).1,et.trans (e i hi).2⟩
    · rcases Nat.lt_or_eq_of_le hi' with hl|rfl
      · rw [(e' i (Nat.le_of_lt_succ hl)).2]
        exact b i hi (Nat.le_of_lt_succ hl)
      · exact b'

end Stage
end ShortGCD.Residues
