module

public import ShortGCD.Packed.Alphabet

@[expose] public section

/-! # Choosing the clock and the scale coefficient -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {U R W H N B d n k : ℕ}

private theorem clock_length (hr : W = 16*R) (hw : 2^40 ≤ W)
    (h : n*2^40 ≤ 2000000*W) : index (n+330)+1+512 ≤ R := by
  unfold index
  linarith

theorem choose_ticks (hr : W = 16*R) (hd : 2^40 ≤ d)
    (hh : 0 < H) (hm : H*d ≤ W) :
    ∃ n : ℕ, 18000*(64*W+H)+(2*H+2+330)*d ≤ n*d ∧
      (n+330)*d ≤ 4000000*W ∧ frequency (n+330) ≤ 2^R := by
  let n := 2000000*W/d
  have hd' : 0 < d := by omega
  have h₁ : d ≤ W := (Nat.le_mul_of_pos_left d hh).trans hm
  have h₂ : H ≤ W := (Nat.le_mul_of_pos_right H hd').trans hm
  have h₃ : n*d ≤ 2000000*W := Nat.div_mul_le_self ..
  have h₄ : 2000000*W < n*d+d := by
    simpa [n,mul_add,mul_comm] using Nat.lt_mul_div_succ (2000000*W) hd'
  refine ⟨n,?_,?_,?_⟩
  · rw [add_mul,add_mul,mul_assoc]
    omega
  · rw [add_mul]
    omega
  · have h₅ := clock_length hr (hd.trans h₁) ((Nat.mul_le_mul_left n hd).trans h₃)
    exact (fib_bound _).trans (Nat.pow_le_pow_right (by decide) h₅)

lemma spare_room (hu : 2048 ≤ U) (hn : N ≤ U) (hf : frequency n ≤ U) :
    2*Forms.limit B (index n)*N ≤ (U^2)^4*B^127 := by
  have hh : 2*(1024*frequency n)*N ≤ (U^2)^4 := by
    calc
      _ = 2048*frequency n*N := by ring
      _ ≤ U*U*U := Nat.mul_le_mul (Nat.mul_le_mul hu hf) hn
      _ = U^3 := by ring
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ = 2*(1024*frequency n)*N*B^127 := by unfold Forms.limit Forms.freq frequency; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh

structure Blueprint (B U T H J d : ℕ) (F : Finset ℕ) : Prop where
  bound : ∀ a ∈ F, a ≤ B^2
  scheme : ∀ {M : Device} {n δ : ℕ}, M.B = B → basic B U n ⊆ M.consts →
    Scheme M ⟨F,δ⟩ U T H J d

theorem assemble {F : Finset ℕ} {T J : ℕ}
    (D : Blueprint B U T H J d F)
    (hr : W = 16*R) (hu : U = 2^R) (hb : B = 2^W)
    (hd : 2^40 ≤ d) (hh : 0 < H) (hm : H*d ≤ W)
    (hs : H ≤ R) (ht : T ≤ 2^H) (hn : 0 < N) (hn' : N ≤ 2^H)
    (hc : #F*d ≤ W) :
    ∃ (M : Device) (L : Menu) (p : Schedule), Setup M blank L p ∧
      p.N = N ∧ p.W = W ∧ p.d = d ∧ L.items = F := by
  obtain ⟨n,htime,hl,hf⟩ := choose_ticks hr hd hh hm
  have hw : 2^40 ≤ W := hd.trans ((Nat.le_mul_of_pos_left d hh).trans hm)
  have he : B = U^16 := by rw [hb,hu,←pow_mul,mul_comm R,hr]
  have hlarge : 2048 ≤ U := hu ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ R)
  have hpos : 0 < U := by omega
  have hbase : 2^128 ≤ B := hb ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hdvd : 2^128 ∣ B := hb ▸ pow_dvd_pow _ (by omega)
  have hf' : frequency (n+330) ≤ U := hf.trans_eq hu.symm
  have hu' : U ≤ U^2 := by simpa using Nat.pow_le_pow_right hpos (show 1 ≤ 2 by decide)
  have hsmall : 8*frequency (n+330) ≤ B := calc
    _ ≤ U*U := Nat.mul_le_mul (by omega) hf'
    _ ≤ _ := by rw [←sq,he]; exact Nat.pow_le_pow_right hpos (by decide)
  have hfit : frequency (n+330) ≤ B := by omega
  obtain ⟨δ,_,hδ,ha⟩ := common_phase hsmall
  let L : Menu := ⟨F,δ⟩
  let k := (U^2)^4*B^127
  let p : Schedule := ⟨N,W,U,T,H,J,d,k,n⟩
  have hpow : B = (U^2)^8 := by rw [he,←pow_mul]
  obtain ⟨hhead,_,hspace,hk,hdiv⟩ := separate (hlarge.trans hu') hpow
    (k:=k) (i:=index (n+330)) rfl (hf'.trans hu')
  have hsp := spare_room (B:=B) hlarge
    (hn'.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans_eq hu.symm)) hf'
  have hden : blank.den ∣ B := dvd_trans (by decide : blank.den ∣ 2^128) hdvd
  have hb₀ : 0 < B := by omega
  have h₁ := well hdvd hden (i:=index (n+330)) hfit hdiv (by unfold k; positivity) hk
  have h₂ := h₁.short (show index n ≤ index (n+330) by unfold index; omega)
  have h₃ := well hdvd hden (i:=index (n+330)) hfit
    (pow_dvd_pow B (by decide : 127 ≤ 128)) (by positivity) le_rfl
  obtain ⟨M,hM,hb',hK,hE,hR,hT,hF⟩ := choose_device (L:=L) (n:=n+330)
    hpos he hbase hdvd hfit D.bound hδ ha h₁ h₂ h₃
  refine ⟨M,L,p,⟨D.scheme hM hb',hK,hR,hE,hT,hF,hM.trans hb,hn,hn',ht,?_,?_,?_,
    htime,hl,hc,hm⟩,rfl,rfl,rfl,rfl⟩
  · rw [hM]; exact hspace
  · rw [hM]; exact hsp
  · rw [hM]; exact hhead

end ShortGCD.Packed
