module

public import ShortGCD.Deterministic.Band

@[expose] public section

/-! # Density estimates on the two sides of the cut

A site is safe if each digit in any interval containing the site
is small compared with the total mass of the interval, up to a
fixed additive allowance.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {d e π : ℕ → ℕ} {j i k h n s K M N m p : ℕ}

def Safe (d : ℕ → ℕ) (k m i : ℕ) : Prop :=
  ∀ j < m, ∀ a b, a ≤ i → i < b → a ≤ j → j < b → b ≤ m →
    10000 * d j + mass d a ≤ 10000*k + mass d b

def sites (d : ℕ → ℕ) (k m s : ℕ) := (range s).filter (Safe d k m)

structure Light (d : ℕ → ℕ) (k m : ℕ) : Prop where
  pos : ∀ i < m, 0 < d i
  bound : ∀ n ≤ m, mass d n ≤ k*n
  dense : ∀ n ≤ m, k ≤ n → n ≤ k * #(sites d k m n)

lemma Light.next (H : Light d k m) (hk : 0 < k) (hs : k*(s+1) ≤ m) :
    ∃ i, s ≤ i ∧ i < k*(s+1) ∧ Safe d k m i := by
  have ht := H.dense _ hs (Nat.le_mul_of_pos_right _ (by omega))
  have hc := Nat.le_of_mul_le_mul_left ht hk
  by_contra! hf
  have hsub : sites d k m (k*(s+1)) ⊆ range s := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    exact mem_range.mpr (lt_of_not_ge fun h => hf i h (mem_range.mp hi) hg)
  have := card_le_card hsub
  rw [card_range] at this
  omega

lemma Safe.self (H : Safe d k m i) (hi : i < m) : d i ≤ 2*k := by
  have h := H i hi i (i+1) le_rfl (by omega) le_rfl (by omega) (by omega)
  rw [mass_succ] at h
  omega

structure Part (d π : ℕ → ℕ) (N m : ℕ) : Prop where
  mem : ∀ i < m, π i < N
  image : ∀ a b, a < b → b ≤ m → ∃ x y,
    mass d y + mass (d ∘ π) a = mass d x + mass (d ∘ π) b ∧
    ∀ i, a ≤ i → i < b → x ≤ π i ∧ π i < y

lemma part_forward (d : ℕ → ℕ) (h₁ : h + m ≤ N) :
    Part d (fun i => h+i) N m where
  mem i hi := by omega
  image a b hab hb := by
    refine ⟨h+a,h+b,?_,fun i hi hi' => by omega⟩
    rw [← mass_forward d h b,← mass_forward d h a]
    simp only [Function.comp_def]
    omega

lemma part_backward (d : ℕ → ℕ) (h₁ : m ≤ h) (h₂ : h ≤ N) :
    Part d (fun i => h-1-i) N m where
  mem i hi := by omega
  image a b hab hb := by
    refine ⟨h-b,h-a,?_,fun i hi hi' => by omega⟩
    rw [show d ∘ (fun i => h-1-i) = fun i => d (h-1-i) by rfl]
    exact (mass_reverse d (show a ≤ h by omega)).trans
      (mass_reverse d (show b ≤ h by omega)).symm

lemma Part.safe (H : Part d π N m) (hb : ∀ j < m, d (π j) < M)
    (hg : Good d N K M (π i)) : Safe (d ∘ π) (4*K) m i := by
  intro j hj a b ai bi aj bj bm
  have hm := mass_mono (d ∘ π) (show a ≤ b by omega)
  simp only [Function.comp_apply]
  by_contra! hf
  obtain ⟨x,y,he,hl⟩ := H.image a b (by omega) bm
  obtain ⟨h₀,h₁⟩ := hl i ai bi
  obtain ⟨h₂,h₃⟩ := hl j aj bj
  have := mass_mono d h₀
  have := mass_mono d h₂
  have := mass_mono d (show π i + 1 ≤ y by omega)
  have := mass_mono d h₃.le
  exact hg.2 (π j) (H.mem j hj) ⟨by omega,hb j hj,by omega,by omega⟩

lemma Part.light (H : Part d π N m) (hk : 0 < K)
    (hp : ∀ j < N, 0 < d j)
    (hc : ∀ n ≤ m, mass (penalty d N K M m ∘ π) n ≤ mass (credit d N K M ∘ π) n + K) :
    Light (d ∘ π) (4*K) m := by
  let c := credit d N K M ∘ π
  let w := penalty d N K M m ∘ π
  let e := d ∘ π
  have h₀ (i : ℕ) (hi : i < m) : 0 < e i := hp _ (H.mem i hi)
  have h₁ (n : ℕ) : mass c n ≤ n*K := mass_upper fun i _ => credit_bound ..
  have h₂ (j : ℕ) (hj : j < m) : d (π j) < M := by
    by_contra! hf
    have he : w j = (m+2)*K := ite_eq_left hf
    have ht := mass_mono w (show j+1 ≤ m by omega)
    rw [mass_succ,he,Nat.add_mul] at ht
    have hu : mass w m ≤ m*K+K := (hc _ le_rfl).trans (Nat.add_le_add_right (h₁ m) _)
    omega
  have h₃ (n : ℕ) (hn : n ≤ m) : mass e n ≤ mass c n + mass c n + K := by
    calc
      _ ≤ mass (fun t => c t + w t) n := by
        apply mass_le
        intro j hj
        have he : w j = e j - c j := ite_eq_right (h₂ j (by omega)).not_ge
        rw [he]
        omega
      _ ≤ _ := by
        rw [mass_add]
        have hh : mass w n ≤ mass c n + K := hc n hn
        omega
  refine ⟨h₀,?_,?_⟩
  · intro n hn
    by_cases he : n = 0
    · simp [he]
    have := h₁ n
    have := h₃ n hn
    have := Nat.le_mul_of_pos_left K (show 0 < n by omega)
    rw [mul_assoc,mul_comm K]
    change mass e n ≤ _
    omega
  · intro n hn hkn
    have hl : n ≤ mass e n := mass_lower fun _ hj => h₀ _ (lt_of_lt_of_le hj hn)
    have hh : mass c n ≤ #(sites e (4*K) m n)*K := by
      calc
        _ ≤ mass (fun i => if Safe e (4*K) m i then K else 0) n := by
          apply mass_le
          intro i hi
          split
          · exact credit_bound ..
          next hf =>
            have hg : ¬Good d N K M (π i) := fun h => hf (H.safe h₂ h)
            simp [c,credit,hg]
        _ = _ := by simp [mass,sites,← sum_filter]
    have := h₃ n hn
    rw [mul_assoc,mul_comm K]
    change n ≤ 4*(#(sites e (4*K) m n)*K)
    omega


/-- One finite cut works in both directions. -/
theorem two_sided (width : ℕ → ℕ) {t : ℕ} (hk : 0 < K) (hkp : 2*p ≤ K)
    (ht : 2*p < 2^t) (hN : extent width K t = N)
    (hp : ∀ j < N, 0 < d j) (hd : mass d N ≤ p*N) :
    ∃ L h, K ≤ L ∧ L ≤ N ∧ width L+2 ≤ h ∧ h+(width L+2) < N ∧
      Light (fun i => d (h+i)) (4*L) (width L) ∧
      Light (fun i => d (h-1-i)) (4*L) (width L) := by
  obtain ⟨L,M,h,hl,hm,hn,hh,hh',_,hf,hb⟩ := find_cut width hk hkp ht hN hp hd
  refine ⟨L,h,hl,hm.trans hn,hh,hh',?_,?_⟩
  · refine (part_forward d (h:=h) (N:=N) (m:=width L) (by omega)).light
      (M:=M) (hk.trans_le hl) hp ?_
    intro n hn
    exact (hf.forward (n:=n) (by omega)).trans (Nat.le_add_right ..)
  · refine (part_backward d (h:=h) (N:=N) (m:=width L) (by omega) (by omega)).light
      (M:=M) (hk.trans_le hl) hp ?_
    intro n hn
    exact (hb.backward (n:=n) (by omega)).trans
      (Nat.add_le_add_left (credit_bound ..) _)

end ShortGCD.Deterministic.Initialization
