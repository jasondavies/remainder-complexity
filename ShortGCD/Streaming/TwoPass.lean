module

public import ShortGCD.Streaming.Program

@[expose] public section

/-! # A second pass replaces the first positive input by the least

The first scan uses three registers. Its answer is the initial
accumulator for a second pass over the entire stream.
-/

namespace ShortGCD.Streaming

open Primitive (bits Store)

def pick (a b : ℕ) := if a = 0 then b else if b = 0 then a else min a b

def least (a : ℕ) (xs : List ℕ) := xs.foldl pick a

lemma least_spec (a : ℕ) (xs : List ℕ) :
    least a xs ∈ a::xs ∧ ∀ b ∈ a::xs, 0 < b → 0 < least a xs ∧ least a xs ≤ b := by
  induction xs generalizing a with
  | nil => simp [least]
  | cons c xs ih =>
    change least (pick a c) xs ∈ _ ∧ _
    obtain ⟨hm,hl⟩ := ih (pick a c)
    have hp : pick a c = a ∨ pick a c = c := by unfold pick; split_ifs <;> omega
    simp only [List.mem_cons] at hm hl ⊢
    change _ ∧ ∀ b, _ → 0 < b → 0 < least (pick a c) xs ∧ least (pick a c) xs ≤ b
    refine ⟨by grind,?_⟩
    intro b hb h
    rcases hb with rfl|rfl|hb
    · have ht := hl _ (.inl rfl) (by unfold pick; split_ifs <;> omega)
      exact ⟨ht.1,ht.2.trans (by unfold pick; split_ifs <;> omega)⟩
    · have ht := hl _ (.inl rfl) (by unfold pick; split_ifs <;> omega)
      exact ⟨ht.1,ht.2.trans (by unfold pick; split_ifs <;> omega)⟩
    · exact hl _ (.inr hb) h

namespace Minimum

inductive Line
  | lhs | rhs | divide | test | compare | decide | out0 | out1
  deriving DecidableEq

instance : Fintype Line :=
  Fintype.ofList [.lhs,.rhs,.divide,.test,.compare,.decide,.out0,.out1]
    (fun i => by cases i <;> simp)

def code : Line → Primitive.Instruction 3 Line
  | .lhs => .branch 0 .out1 .rhs
  | .rhs => .branch 1 .out0 .divide
  | .divide => .rem 2 0 1 .test
  | .test => .branch 2 .out1 .compare
  | .compare => .rem 2 2 0 .decide
  | .decide => .branch 2 .out0 .out1
  | .out0 => .halt 0
  | .out1 => .halt 1

theorem pair (a b : ℕ) (s : Store 3) :
    Primitive.run code 7 .lhs (Primitive.initial a b s) = some (pick a b) := by
  by_cases ha : a = 0
  · simp [Primitive.run,code,Primitive.initial,pick,ha]
  by_cases hb : b = 0
  · simp [Primitive.run,code,Primitive.initial,pick,ha,hb]
  rcases lt_or_ge a b with h|h
  · simp [Primitive.run,code,Primitive.initial,pick,ha,hb,min_eq_left h.le,Nat.mod_eq_of_lt h]
  have hm : a%b%a = a%b := Nat.mod_eq_of_lt ((Nat.mod_lt _ (Nat.pos_of_ne_zero hb)).trans_le h)
  by_cases hz : a%b = 0 <;>
    simp [Primitive.run,code,Primitive.initial,pick,ha,hb,min_eq_right h,hz,hm]

def scan := table (by decide : 2 ≤ 3) code .lhs

theorem correct (a : ℕ) (xs : List ℕ) (s : Store 3) (hs : s 0 = some a) :
    run scan (7*xs.length+1) (.inl 0) s xs = some (least a xs) := by
  simpa only [Nat.zero_add,scan,least] using fold (by decide : 2 ≤ 3) code .lhs
    (f:=fun _ _ => 7) (op:=pick) pair (fun _ xs => 7*xs.length)
    (fun _ _ _ => by rw [List.length_cons]; ring) a xs s 0 hs 0

end Minimum

lemma prepend (a b : ℕ) (xs : List ℕ) :
    (a::xs).foldl Nat.gcd b = Nat.gcd b (xs.foldl Nat.gcd a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih =>
    rw [List.foldl_cons,List.foldl_cons,List.foldl_cons,Nat.gcd_assoc]
    exact ih (Nat.gcd a c)

lemma repeated {a b : ℕ} {xs : List ℕ} (hm : b ∈ a::xs) :
    (a::xs).foldl Nat.gcd b = xs.foldl Nat.gcd a := by
  rw [prepend]
  apply Nat.gcd_eq_right
  induction xs generalizing a with
  | nil => simp at hm; exact hm ▸ dvd_refl a
  | cons c xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl|hm
    · exact (fold_dvd _ _).trans (Nat.gcd_dvd_left ..)
    rcases List.mem_cons.mp hm with rfl|hm
    · exact (fold_dvd _ _).trans (Nat.gcd_dvd_right ..)
    · exact ih (List.mem_cons_of_mem _ hm)

lemma first_zero (xs : List ℕ) (h : ∀ x ∈ xs, x = 0) : first 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [first,h x (by simp)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma first_least (a : ℕ) (xs : List ℕ) : first (least a xs) (a::xs) = least a xs := by
  rcases (least a xs).eq_zero_or_pos with he|hp
  · rw [he]
    refine first_zero _ (fun b hb => ?_)
    by_contra! h
    have h₁ := (least_spec a xs).2 b hb (Nat.pos_of_ne_zero h)
    omega
  · exact first_of_pos hp _

lemma Rate.two {f : ℕ → ℕ → ℕ} {B a u : ℕ} {xs : List ℕ} (h : Rate f B) (hb : 0 < B)
    (hu : least a xs ≤ u * xs.foldl Nat.gcd a) :
    bits (bits u/(xs.length+1)+1) *
        ((7*xs.length+1) + (charge f (least a xs) (a::xs)+1)) ≤
      (7+3*B)*(bits u+(xs.length+1)) := by
  let N := xs.length+1
  let L := bits u
  let s := L/N+1
  have hs : 0 < s := Nat.succ_pos _
  have hn : 1 ≤ N := Nat.succ_pos _
  have hn' : N*s ≤ L+N := by
    unfold s
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hl : charge loss (least a xs) (a::xs) ≤ L+N := by
    have ht := telescope (least a xs) (a::xs)
    rw [first_least,repeated (least_spec a xs).1,List.length_cons] at ht
    have hv := Nat.log_mono_right (b:=2) (Nat.div_le_of_le_mul (hu.trans_eq (Nat.mul_comm _ _)))
    exact ht.trans (Nat.add_le_add_right (hv.trans (Nat.le_succ _)) _)
  rw [Nat.mul_add, Nat.add_mul]
  apply Nat.add_le_add
  · have hf : 7*xs.length+1 ≤ 7*N := by unfold N; omega
    apply (Nat.mul_le_mul (show bits s ≤ s from Nat.log_lt_self _ hs.ne') hf).trans
    rw [mul_comm s, mul_assoc 7]
    exact Nat.mul_le_mul_left _ hn'
  · apply (h.scaled hb hs _ _).trans
    rw [Nat.mul_comm 3 B,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have le : ((a::xs).length+1)*s ≤ 2*(L+N) := by
      rw [List.length_cons]
      apply (Nat.mul_le_mul_right s (show xs.length+1+1 ≤ 2*N by unfold N; omega)).trans
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hn'
    change _ ≤ 3*(L+N)
    omega

/-- The two tables are fixed independently of the stream and its length.
The first receives a in slot 0. The second receives the first output in
slot 0 and reads the original stream from the beginning. -/
def TwoPass : Prop :=
  ∃ k ≥ 2, ∃ ι κ : Type, Finite ι ∧ Finite κ ∧
    ∃ (P : ι → Instruction 3 ι) (l : ι) (Q : κ → Instruction k κ) (r : κ)
      (t : ℕ → List ℕ → ℕ) (C : ℕ), 0 < C ∧
    ∀ (a : ℕ) (xs : List ℕ), ∃ b ∈ a::xs,
      (∀ z ∈ a::xs, 0 < z → 0 < b ∧ b ≤ z) ∧
      (∀ s : Store 3, s 0 = some a → run P (7*xs.length+1) l s xs = some b) ∧
      (∀ s : Store k, (∀ i, i.val = 0 → s i = some b) →
        run Q (t a xs) r s (a::xs) = some (xs.foldl Nat.gcd a)) ∧
      (∀ u, b ≤ u * xs.foldl Nat.gcd a →
        bits (bits u/(xs.length+1)+1) * ((7*xs.length+1) + t a xs) ≤
          C*(bits u+(xs.length+1)))

theorem two_pass (h : Primitive.FastGCD) : TwoPass := by
  obtain ⟨k,hk,n,P,t,ht,⟨B,hB,hr⟩,_⟩ := h
  refine ⟨k,hk,Label 3 Minimum.Line,Label k (Fin (n+1)),inferInstance,inferInstance,
    Minimum.scan,.inl 0,table hk P 0,.inl (left hk),
    fun a xs => charge t (least a xs) (a::xs)+1,7+3*B,by positivity,?_⟩
  intro a xs
  obtain ⟨hm,hl⟩ := least_spec a xs
  refine ⟨least a xs,hm,hl,Minimum.correct a xs,?_,fun _ => Rate.two hr hB⟩
  intro s hs
  simpa only [Nat.zero_add,repeated hm] using
    fold hk P 0 ht (charge t) (fun _ _ _ => rfl) (least a xs) (a::xs) s (left hk) (hs _ rfl) 0

end ShortGCD.Streaming
