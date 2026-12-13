module

public import ShortGCD.Packed.Assemble

@[expose] public section

/-! # One menu for the whole input range -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {P B U R H J T d s : ℕ} {l : Finset ℕ} {q : Constants}

def items (s T : ℕ) (q : Constants) (l : Finset ℕ) :=
  insert T (powers s ∪ q.entries ∪ l)

theorem Constants.card (q : Constants) : #q.entries ≤ 5 :=
  cons_card (cons_card (cons_card (cons_card (card_singleton _).le)))

theorem items_card (h : GoodList T H H (goodResidues T (2^d)) l) :
    #(items s T q l) ≤ s+(s+1)+5+8*H*(2*H+3)+1 := by
  refine cons_card ((card_union_le ..).trans (Nat.add_le_add ?_ h.2.1))
  exact (card_union_le ..).trans (Nat.add_le_add (powers_card _) q.card)

theorem blueprint (h : GoodList T H H (goodResidues T (2^d)) l)
    (hb : B = 2^(s^2)) (hu : U = 2^R) (hr : s^2 = 16*R) (hu' : 256 ≤ U) (hs : 0 < s)
    (ht : 0 < T) (hfit : T*2^H ≤ U) (hshort : 16*T ≤ 2^J)
    (hcost : J*d ≤ H) (hd : 0 < d) (hl : d ≤ H)
    (hq : q.Valid T (2^H) U) : Blueprint B U T H d (items s T q l) := by
  have hB : B = U^16 := by rw [hb,hr,hu,←pow_mul,mul_comm R]
  have hU : U ≤ B := by
    rw [hB]; simpa using Nat.pow_le_pow_right (show 0 < U by omega) (show 1 ≤ 16 by decide)
  have hT : T ≤ U := (Nat.le_mul_of_pos_right _ (by positivity)).trans hfit
  have hL : 2^H ≤ U := (Nat.le_mul_of_pos_left _ ht).trans hfit
  constructor
  · intro a ha
    have hbb : B ≤ B^2 := by
      simpa using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ 2 by decide)
    apply le_trans _ hbb
    simp only [items,mem_insert,mem_union] at ha
    rcases ha with rfl|((ha|ha)|ha)
    · exact hT.trans hU
    · exact powers_bound hs hb ha
    · exact (hq.fit _ ha).trans hU
    · exact (mem_range.mp (h.1 ha)).le.trans (hL.trans hU)
  intro M n δ he hbasic
  have hA : Arithmetic M ⟨items s T q l,δ⟩ U := by
    refine ⟨he.trans hB,hu',hbasic (by simp [basic]),hbasic (by simp [basic]),
      hbasic (by simp [basic]),s,R,hs,hu,he.trans hb,by omega,?_⟩
    exact subset_union_left.trans (subset_union_left.trans (subset_insert ..))
  apply Scheme.strategy (J:=J)
  refine ⟨hA,hbasic (by simp [basic]),ht,mem_insert_self ..,hfit,hshort,hcost,hd,hl,
    ⟨q,hq,subset_union_right.trans (subset_union_left.trans (subset_insert ..))⟩,?_⟩
  intro v w hv
  rcases h.2.2 v w hv with he|⟨r,hr,hp,hg⟩
  · exact .inl he
  exact .inr ⟨r,mem_insert_of_mem (mem_union_right _ hr),hp,mem_range.mp (h.1 hr),
    gain_of_good hg fun _ hi => (mem_filter.mp hi).2⟩

lemma menu_size (hp : 1024 ≤ P) (h : GoodList T (P^4) (P^4) (goodResidues T (2^d)) l) :
    #(items (P^32) T q l) ≤ 4*P^32 := by
  apply (items_card h).trans
  have hp' : 0 < P := by omega
  have h₁ := Nat.pow_le_pow_right hp' (show 4 ≤ 8 by decide)
  have h₂ : 1024*P^8 ≤ P^32 := calc
    _ ≤ P*P^8 := Nat.mul_le_mul_right _ hp
    _ = P^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp' (by decide)
  linarith only [h₁,h₂,show 0 < P^8 by positivity]

theorem Constants.Valid.enlarge {V : ℕ} (h : q.Valid T H U) (hu : U ≤ V) :
    q.Valid T H V :=
  ⟨h.pos,h.denom,fun a ha => (h.fit a ha).trans hu,h.large,h.multiple,h.exact⟩

end ShortGCD.Packed
