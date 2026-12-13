module

public import ShortGCD.Deterministic.Blocks

@[expose] public section

/-! # An in-place two-slot Euclidean loop

The exit instruction receives the slot containing the answer.
No slot outside the chosen pair is read or changed. This permits
several instances in one table with different continuations.
-/

namespace ShortGCD.Register

open TotalGuess

variable {k m n z : ℕ} {ι : Type} {P : ι → Line k ι}
variable {u : Fin k → ℕ} {l l' l'' : ι} {i j r : Fin k}

theorem All.halt (h : P l = .halt (.reg i)) (he : u i = z) :
    All P z 1 (l,u) := by
  rw [All,h]
  exact congrArg some he

theorem All.test (h : P l = .cmds [.branch (.eq0 i) l' l''])
    (ht : if u i = 0 then All P z n (l',u) else All P z n (l'',u)) :
    All P z (n+1) (l,u) := by
  rw [All,h]
  refine ⟨by simp,?_⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  by_cases he : u i = 0 <;> simpa [he,Follows,Test.value] using ht

theorem All.rem (h : P l = .cmds [.assign r (.rem i j) l']) (hp : u j ≠ 0)
    (ht : All P z n (l',Function.update u r (u i%u j))) : All P z (n+1) (l,u) := by
  rw [All,h]
  refine ⟨by simp,?_⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨_,by simp [Term.value,hp],ht⟩

structure Euclid (P : ι → Line k ι) where
  test : Fin k → Fin k → ι
  step : Fin k → Fin k → ι
  exit : Fin k → ι
  at_test (i j : Fin k) : P (test i j) = .cmds [.branch (.eq0 j) (exit i) (step i j)]
  at_step (i j : Fin k) : P (step i j) = .cmds [.assign i (.rem i j) (test j i)]

theorem Euclid.run (e : Euclid P) (u : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j)
    (post : ∀ (v : Fin k → ℕ) r, (r = i ∨ r = j) → v r = Nat.gcd (u i) (u j) →
      (∀ p, p ≠ i → p ≠ j → v p = u p) → All P z m (e.exit r,v)) :
    All P z (2*divisions (u i) (u j)+m+1) (e.test i j,u) ∧
      (u j ≠ 0 → All P z (2*divisions (u i) (u j)+m) (e.step i j,u)) := by
  by_cases hz : u j = 0
  · refine ⟨All.test (e.at_test ..) ?_,fun h => (h hz).elim⟩
    rw [ite_eq_left hz,hz,divisions_zero,mul_zero,zero_add]
    exact post u i (.inl rfl) (by rw [hz,Nat.gcd_zero_right]) (fun _ _ _ => rfl)
  let w := Function.update u i (u i % u j)
  have hi : w i = u i % u j := Function.update_self ..
  have hj : w j = u j := Function.update_of_ne hij.symm ..
  have hpost : ∀ (v : Fin k → ℕ) r, (r = j ∨ r = i) → v r = Nat.gcd (w j) (w i) →
      (∀ p, p ≠ j → p ≠ i → v p = w p) → All P z m (e.exit r,v) := by
    intro v r hr hv hw
    apply post v r hr.symm
    · rw [hv,hi,hj,Nat.gcd_comm (u j),← Nat.gcd_rec,Nat.gcd_comm]
    intro p hp hp'
    rw [hw p hp' hp]
    exact Function.update_of_ne hp ..
  have he := (e.run w j i hij.symm hpost).1
  rw [hi,hj] at he
  have ht : All P z (2*divisions (u i) (u j)+m) (e.step i j,u) := by
    rw [divisions_step _ hz,show 2*(divisions (u j) (u i%u j)+1)+m =
        2*divisions (u j) (u i%u j)+m+1+1 by omega]
    exact All.rem (e.at_step ..) hz he
  exact ⟨All.test (e.at_test ..) (by rw [ite_eq_right hz]; exact ht),fun _ => ht⟩
termination_by u j
decreasing_by rw [Function.update_self]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hz)

end ShortGCD.Register
