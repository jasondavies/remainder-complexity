module

public import ShortGCD.Packed.Phase

@[expose] public section

/-! # Advancing numeric copies of the Fibonacci coefficients

The changing word units use Fibonacci numbers as factors. We keep
these factors as *integers* as well. They convert a single stored
displacement to the two wires of a freshly loaded word.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Clock

variable {M : Device} {S : Finset ℝ} {E J K : ℝ} {F : Finset ℕ} {n : ℕ}

def timing (n : ℕ) : Finset Item := {word (frequency n),word (previous n)}

lemma timing_size (n : ℕ) : #(timing n) ≤ 2 := cons_card (card_singleton _).le

lemma prev_le (n : ℕ) : previous n ≤ frequency n := Nat.fib_mono (by omega)

theorem timing_valid (hb : frequency n ≤ M.B) : M.Valid (timing n) := by
  have hp : 0 < M.B := lt_of_lt_of_le (lt_of_lt_of_le (by decide) (frequency_large _)) hb
  have hf : frequency n ≤ M.B^2 := hb.trans (by
    simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2))
  intro z hz
  simp only [timing,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl <;> simp only [Device.Fits,Nat.abs_cast]
  · exact_mod_cast hf
  · exact_mod_cast (prev_le _).trans hf

theorem change_frequency (n : ℕ) :
    (frequency n:ℝ) =
      (Nat.fib 63:ℝ)*frequency (n+1)-(Nat.fib 64:ℝ)*previous (n+1) ∧
    (previous n:ℝ) =
      (Nat.fib 65:ℝ)*previous (n+1)-(Nat.fib 64:ℝ)*frequency (n+1) := by
  have hs (j : ℕ) : level 16777216 j = Nat.fib (j+512) := by
    unfold level strand
    exact mul_div_cancel_right₀ _ (by norm_num)
  simp only [frequency,previous,index_succ]
  simpa only [hs] using change_level 16777216 (index n)

lemma timed_combination {u v : ℝ} {j k : ℕ}
    (H : Frame M S E J F)
    (hj : Nat.fib j ∈ F) (hj' : j ≤ 65) (hk : Nat.fib k ∈ F) (hk' : k ≤ 65)
    (hu : M.Fits (word u)) (hv : M.Fits (word v))
    (hx : code M.B E J (word u) ⊆ S)
    (hy : code M.B E J (word v) ⊆ S) :
    Prepared S M.B E J (word (Nat.fib j*u-Nat.fib k*v)) := by
  intro K hK
  have h₁ := H.word_size hK hu
  have h₂ := H.word_size hK hv
  have h₃ := H.fib_size hK hu hj'
  have h₄ := H.fib_size hK hv hk'
  have he := H.clean.pos
  have a := H.clean.amplify (b:=96) hk (by decide) (by decide)
    (H.clean.move (.get (code_word.mp hy K hK)) h₂ le_rfl (by decide) (by decide)) h₂
    (by linarith)
  have b := H.clean.amplify (b:=64) hj (by decide) (by decide)
    (H.clean.move (.get (code_word.mp hx K hK)) h₁ le_rfl (by decide) (by decide)) h₁
    (by linarith)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (show |(Nat.fib j:ℝ)*(u*unit M.B K)| ≤ E/8 by linarith)
  obtain ⟨h₇,h₈⟩ := abs_le.mp (show |(Nat.fib k:ℝ)*(v*unit M.B K)| ≤ E/8 by linarith)
  rw [sub_mul,mul_assoc,mul_assoc (Nat.fib k:ℝ)]
  refine (a.diff b ?_ ?_ ?_).cost (by decide) <;> norm_num [mark] <;> linarith

theorem prepare_timing (H : Frame M S E J F) (hb : frequency (n+1) ≤ M.B)
    (hin : ∀ x ∈ timing (n+1), code M.B E J x ⊆ S) :
    ∀ x ∈ timing n, Prepared S M.B E J x := by
  have hh := timing_valid hb
  have ha : word (frequency (n+1)) ∈ timing (n+1) := mem_insert_self ..
  have hc : word (previous (n+1)) ∈ timing (n+1) := mem_insert_of_mem (mem_singleton_self _)
  intro x hx
  simp only [timing,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · rw [(change_frequency n).1]
    exact timed_combination H (H.reg (by simp [regular])) (by decide) (H.reg (by simp [regular]))
      (by decide) (hh _ ha) (hh _ hc) (hin _ ha) (hin _ hc)
  · rw [(change_frequency n).2]
    exact timed_combination H (H.reg (by simp [regular])) (by decide) (H.reg (by simp [regular]))
      (by decide) (hh _ hc) (hh _ ha) (hin _ hc) (hin _ ha)

end ShortGCD.Packed
