module

public import ShortGCD.Acceleration.Binary.Sums
public import ShortGCD.Deterministic.Table

@[expose] public section

/-! # Constructing the five-entry table

A single bounded loop enumerates all four-tuples of coefficients
in a common radix. The table function is defined even on unused cells.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open scoped Classical

variable {X Y : Type} {F : Domain X} {G : Domain Y} {u : Y → X}
  {f g n : X → ℕ} {p q : X → Prop}

def locate (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | n+1 => if P n then n else locate P n

theorem locate_le (P : ℕ → Prop) (n : ℕ) : locate P n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [locate]; split <;> omega

theorem located {P : ℕ → Prop} {n : ℕ} (h : ∃ i < n, P i) : P (locate P n) := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [locate]
    split
    · assumption
    · obtain ⟨i,hi,hp⟩ := h
      apply ih
      exact ⟨i,lt_of_le_of_ne (by omega) (by rintro rfl; contradiction),hp⟩

theorem Short.locate {P : X → ℕ → Prop} (hn : Short F n)
    (h : ∀ {Y : Type} {G : Domain Y} {u : Y → X} {i : Y → ℕ},
      Refines G F u → Short G i → Checks G (fun y => P (u y) (i y))) :
    Short F (fun x => Binary.locate (P x) (n x)) := by
  refine ⟨Calc.fold hn (fun x => Binary.locate (P x)) (.const F 0) ?_,
    hn.bound.of_le fun x => locate_le _ _⟩
  intro Y G u i hu hi _ ha
  exact ((h hu hi).choose hi.runs ha).congr fun y => by
    rw [Binary.locate]

namespace GridData

def base (D : ℕ) := D^3+2

def test (D a b v : ℕ) :=
  let m := base D
  Deterministic.Table.Rows D a b (v%m) (v/m%m) (v/m/m%m) (v/m/m/m%m)

def code (D a b : ℕ) := locate (test D a b) (base D^4)

def field (D a b i : ℕ) :=
  let m := base D
  let v := code D a b
  if i = 0 then v%m else if i = 1 then v/m%m else if i = 2 then v/m/m%m
  else if i = 3 then v/m/m/m%m else b/(a+1)

def entry (D i : ℕ) := min (field D (i/5/D^12) (i/5%D^12) (i%5)) (D^12+1)

theorem size (D i : ℕ) : entry D i ≤ D^12+1 := min_le_right ..

variable {D a b : ℕ}

theorem pack {m r q n : ℕ} (hr : r < m) (hq : q < m^n) :
    r+q*m < m^(n+1) := by
  rw [pow_succ]
  exact (Nat.add_lt_add_right hr (q*m)).trans_le (by
    rw [add_comm,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hq)

theorem test_code (hD : 16 ≤ D) (hl : D^8 ≤ a) (hu : a ≤ D^9) (hb : b ≤ a) :
    test D a b (code D a b) := by
  obtain ⟨p,q,r,s,hr⟩ := Deterministic.Table.rows_exist hD hl hu hb
  have rows := hr
  unfold Deterministic.Table.Rows at hr
  let m := base D
  have hp' : p < m := by unfold m base; omega
  have hq' : q < m := by unfold m base; omega
  have hr' : r < m := by unfold m base; omega
  have hs' : s < m := by unfold m base; omega
  apply located
  refine ⟨p+(q+(r+s*m)*m)*m,pack hp' (pack hq' (pack hr' (by simpa using hs'))),?_⟩
  obtain ⟨hp,hp₁⟩ := split_value (x:=p+(q+(r+s*m)*m)*m) rfl hp'
  obtain ⟨hq,hq₁⟩ := split_value (x:=q+(r+s*m)*m) rfl hq'
  obtain ⟨hr₂,hr₁⟩ := split_value (x:=r+s*m) rfl hr'
  dsimp only [test]
  unfold m at *
  rw [hp,hp₁,hq,hq₁,hr₂,hr₁,Nat.mod_eq_of_lt hs']
  exact rows

theorem check (hD : 16 ≤ D) : Deterministic.Table.Check D (entry D) := by
  intro a _ b hb hl hu _
  have he (j : ℕ) (hj : j < 5) :
      entry D (Deterministic.Table.cell D a b+j) = min (field D a b j) (D^12+1) := by
    have hi : (Deterministic.Table.cell D a b+j)/5 = a*D^12+b := by unfold Deterministic.Table.cell; omega
    have hi' : (Deterministic.Table.cell D a b+j)%5 = j := by unfold Deterministic.Table.cell; omega
    have ha : a*D^12+b = b + D^12*a := by ring
    unfold entry
    rw [hi,hi',ha,Nat.add_mul_div_left b a (by positivity),Nat.div_eq_of_lt hb,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  have hz := he 0 (by decide)
  rw [Nat.add_zero] at hz
  dsimp only
  rw [hz,he 1 (by decide),he 2 (by decide),he 3 (by decide),he 4 (by decide)]
  constructor
  · intro h
    have hs := test_code hD hl hu h
    have h₁ : D^3 ≤ D^12 := Nat.pow_le_pow_right (by omega) (by decide)
    have ht := hs
    unfold test Deterministic.Table.Rows at ht
    dsimp only at ht
    norm_num [field]
    rw [min_eq_left (by omega),min_eq_left (by omega),min_eq_left (by omega),
      min_eq_left (by omega)]
    exact hs
  · have h : b/(a+1) ≤ D^12+1 := (Nat.div_le_self ..).trans (by omega)
    exact min_eq_left h


variable {D a b i : X → ℕ}

theorem test_checked (hD : Short F D) (ha : Word F a) (hb : Word F b) (hi : Word F i) :
    Checks F (fun x => test (D x) (a x) (b x) (i x)) := by
  have m := ((hD.powC 3).plus 2).word
  have p := hi.mod m
  have q := (hi.div m).mod m
  have r := ((hi.div m).div m).mod m
  have v := (((hi.div m).div m).div m).mod m
  have k := hD.word.powC 3
  have l := hD.word.powC 8
  have A := (q.times 2).mul hb
  have B := (p.times 2).mul ha
  unfold test Deterministic.Table.Rows
  exact ((Word.const F 0).lt q).and ((q.le k).and ((p.le k).and ((A.lt (B.add l)).and
    ((B.lt (A.add l)).and ((v.lt q).and ((r.le (p.plus 1)).and
      ((q.mul r).eq ((p.mul v).plus 1))))))))

theorem code_short (hD : Short F D) (ha : Word F a) (hb : Word F b) :
    Short F (fun x => code (D x) (a x) (b x)) :=
  Short.locate (P:=fun x => test (D x) (a x) (b x)) (((hD.powC 3).plus 2).powC 4)
    (fun hu hi => test_checked (hD.pull hu) (ha.pull hu) (hb.pull hu) hi.word)

theorem field_word (hD : Short F D) (ha : Word F a) (hb : Word F b) (hi : Word F i) :
    Word F (fun x => field (D x) (a x) (b x) (i x)) := by
  have m := ((hD.powC 3).plus 2).word
  have v := (code_short hD ha hb).word
  exact Word.choose (hi.eq (.const F 0)) (v.mod m)
    (.choose (hi.eq (.const F 1)) ((v.div m).mod m)
      (.choose (hi.eq (.const F 2)) (((v.div m).div m).mod m)
        (.choose (hi.eq (.const F 3)) ((((v.div m).div m).div m).mod m) (hb.div (ha.plus 1)))))

theorem entry_word (hD : Short F D) (hi : Word F i) :
    Word F (fun x => entry (D x) (i x)) := by
  have k := hD.word.powC 12
  have j := hi.div (.const F 5)
  have h := field_word hD (j.div k) (j.mod k) (hi.mod (.const F 5))
  exact (Word.choose (h.le (k.plus 1)) h (k.plus 1)).congr fun _ => (min_def ..).symm

end GridData

end ShortGCD.Acceleration.Binary
