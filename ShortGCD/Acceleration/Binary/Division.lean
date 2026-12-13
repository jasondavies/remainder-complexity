module

public import ShortGCD.Acceleration.Binary.Loop

@[expose] public section

/-! # A common loop for products and quotients

After i doublings the registers hold the remainder and a specified
multiple of the quotient of 2^i times the original input. Scaling
the divisor by 2^N lets the loop start with zero quotient.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open scoped Classical

variable {X Y : Type} {F : Domain X} {G : Domain Y} {u : Y → X}
  {f g n : X → ℕ} {p q : X → Prop}

theorem split_value {x b q r : ℕ} (he : x = r + q*b) (hr : r < b) :
    x%b = r ∧ x/b = q := by
  rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hr),Nat.div_eq_of_lt hr,zero_add]
  exact ⟨rfl,rfl⟩

theorem doubling (x b v : ℕ) (hb : 0 < b) :
    let r := x%b+x%b
    let a := x/b*v+x/b*v
    (if b ≤ r then r-b else r) = (2*x)%b ∧
    (if b ≤ r then a+v else a) = (2*x)/b*v := by
  have ht := Nat.mod_lt x hb
  have he : x%b+x/b*b = x := by rw [mul_comm _ b,Nat.mod_add_div]
  dsimp only
  split
  · have h := split_value (x:=2*x) (b:=b) (r:=x%b+x%b-b) (q:=x/b+x/b+1)
      (by rw [add_mul,add_mul,one_mul]; omega) (by omega)
    rw [h.1,h.2,add_mul,add_mul,one_mul]
    exact ⟨rfl,rfl⟩
  · have h := split_value (x:=2*x) (b:=b) (r:=x%b+x%b) (q:=x/b+x/b)
      (by rw [add_mul]; omega) (by omega)
    rw [h.1,h.2,add_mul]
    exact ⟨rfl,rfl⟩

theorem Word.divide_scale {v : X → ℕ} (h : Word F f) (k : Calc F g)
    (hv : Calc F v) (hg : ∀ x, 0 < g x) : Calc F (fun x => f x/g x*v x) := by
  obtain ⟨C,hC⟩ := h.wide.limit
  let N (x : X) := 2^(C*(F.level x+1))
  have hn := Short.scale F C
  let b (x : X) := 2^N x*g x
  have hb : Calc F b := k.shift hn
  have hlt (x : X) : f x < b x := (hC x).trans_le (Nat.le_mul_of_pos_right _ (hg x))
  let a (j : Bool) (x : X) (i : ℕ) :=
    if j then 2^i*f x/b x*v x else (2^i*f x)%b x
  have hi (j : Bool) : Calc F (fun x => a j x 0) := by
    cases j
    · exact h.runs.congr fun x => by simp [a,Nat.mod_eq_of_lt (hlt x)]
    · exact (Calc.const F 0).congr fun x => by simp [a,Nat.div_eq_of_lt (hlt x)]
  suffices Calc F (fun x => a true x (N x)) by
    exact this.congr fun x => by
      dsimp [a,b]
      rw [Nat.mul_div_mul_left _ _ (by positivity)]
  apply Calc.iterate hn a hi
  intro Y G u i hu _ _ ha j
  have hr := (ha false).add (ha false)
  have hz := (ha true).add (ha true)
  have ht := (hb.pull hu).le hr
  have he (y : Y) := doubling (2^i y*f (u y)) (b (u y)) (v (u y))
    (Nat.zero_lt_of_lt (hlt _))
  cases j
  · apply (ht.choose (hr.sub (hb.pull hu)) hr).congr
    intro y
    dsimp [a]
    rw [pow_succ',mul_assoc]
    exact (he y).1
  · apply (ht.choose (hz.add (hv.pull hu)) hz).congr
    intro y
    dsimp [a]
    rw [pow_succ',mul_assoc]
    exact (he y).2

theorem Word.mul (h : Word F f) (k : Word F g) : Word F (fun x => f x*g x) :=
  ⟨(h.divide_scale (.const F 1) k.runs (fun _ => Nat.one_pos)).congr
    (fun _ => by simp),h.wide.mul k.wide⟩

theorem Word.div (h : Word F f) (k : Word F g) : Word F (fun x => f x/g x) := by
  have ht := k.eq (.const F 0)
  have hb := ht.choose (.const F 1) k.runs
  have ha := h.divide_scale hb (.const F 1) (fun x => by split <;> omega)
  exact ⟨(ht.choose (.const F 0) ha).congr (fun x => by by_cases e : g x = 0 <;> simp [e]),
    h.wide.of_le fun _ => Nat.div_le_self ..⟩

theorem Word.mod (h : Word F f) (k : Word F g) : Word F (fun x => f x%g x) := by
  refine (h.sub (k.mul (h.div k))).congr fun x => ?_
  have := Nat.mod_add_div (f x) (g x)
  omega

theorem Word.times (h : Word F f) (k : ℕ) : Word F (fun x => k*f x) :=
  (const F k).mul h

theorem Short.mul (h : Short F f) (k : Short F g) : Short F (fun x => f x*g x) :=
  ⟨(h.word.mul k.word).runs,h.bound.mul k.bound⟩

theorem Short.div (h : Short F f) (k : Short F g) : Short F (fun x => f x/g x) :=
  ⟨(h.word.div k.word).runs,h.bound.of_le fun _ => Nat.div_le_self ..⟩

theorem Short.mod (h : Short F f) (k : Short F g) : Short F (fun x => f x%g x) :=
  ⟨(h.word.mod k.word).runs,h.bound.of_le fun _ => Nat.mod_le ..⟩

theorem Word.pow (h : Word F f) (k : Short F g) : Word F (fun x => f x^g x) := by
  refine ⟨Calc.fold k (fun x j => f x^j) ?_ ?_,h.wide.pow k.bound⟩
  · exact (Calc.const F 1).congr fun x => by simp
  intro Y G u i hu hi _ ha
  have ha' : Word G (fun y => f (u y)^i y) :=
    ⟨ha,(h.pull hu).wide.pow hi.bound⟩
  exact (ha'.mul (h.pull hu)).runs.congr fun _ => (pow_succ ..).symm

theorem Word.powC (h : Word F f) (k : ℕ) : Word F (fun x => f x^k) := h.pow (.const _ k)

theorem Short.powC (h : Short F f) (k : ℕ) : Short F (fun x => f x^k) :=
  ⟨(h.word.powC k).runs,h.bound.pow k⟩

theorem Short.two_pow (F : Domain X) : Short F (fun x => 2^F.level x) :=
  ⟨((Word.const _ 2).pow (level F)).runs,⟨1,fun x => Nat.pow_le_pow_right (by decide) (by simp)⟩⟩

end ShortGCD.Acceleration.Binary
