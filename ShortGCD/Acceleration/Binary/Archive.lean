module

public import ShortGCD.Acceleration.Binary.Congruences
public import ShortGCD.Acceleration.Binary.Grid

@[expose] public section

/-! # A table with singly exponential bit length

Only the logarithm of the factorial stride enters the exponent
of the common scale. The final CRT dividend can be left unreduced.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open FixedRegister.Pulses (Archive)
open scoped Classical

namespace Packed

def power (n V : ℕ) := 6+(n*n+(n+2))+(16*(V+2)^2+65536*V)
def radius (n V : ℕ) := 2^power n V
def offset (n V : ℕ) := n.factorial+1-16*radius n V%n.factorial
def address (n V i : ℕ) := 16*radius n V + offset n V + n.factorial*i
def data (n V : ℕ) (f : ℕ → ℕ) :=
  Packing.encode n n.factorial (address n V) (fun i => 8*radius n V+f i)
def table (n V : ℕ) (f : ℕ → ℕ) : Archive :=
  ⟨radius n V,n.factorial,offset n V,data n V f⟩

theorem space (n V : ℕ) : 64*(n.factorial+1+n.factorial*n) ≤ radius n V := by
  have ha := Nat.factorial_pos n
  have hb : n.factorial ≤ 2^(n*n) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have hc : n.factorial+1+n.factorial*n ≤ n.factorial*(n+2) := by
    rw [mul_add,mul_two]
    omega
  apply (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul hb Nat.lt_two_pow_self.le))).trans
  rw [show (64:ℕ)=2^6 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)

theorem alignment (n V i : ℕ) : n.factorial ∣ address n V i-1 := by
  let d := 16*radius n V
  let P := n.factorial
  have hp : 0 < P := Nat.factorial_pos _
  refine ⟨d/P+1+i,?_⟩
  change d+(P+1-d%P)+P*i-1 = P*(d/P+1+i)
  rw [mul_add,mul_add,mul_one]
  have := Nat.div_add_mod d P
  have := Nat.mod_lt d hp
  omega

theorem stores {n V : ℕ} {f : ℕ → ℕ} (hp : 0 < n) (hf : ∀ i < n, f i ≤ V) :
    (table n V f).Stores n f := by
  have hl := space n V
  have hv : 16*(V+2)^2+65536*V < radius n V :=
    (Nat.le_add_left _ (6+(n*n+(n+2)))).trans_lt Nat.lt_two_pow_self
  have hs (i : ℕ) (hi : i < n) : 16*(f i+2)^2+65536*f i < radius n V := by
    have := hf i hi
    apply lt_of_le_of_lt _ hv
    gcongr
  have ht (i : ℕ) (hi : i < n) :
      data n V f % address n V i = 8*radius n V+f i := by
    have ha := hs i hi
    exact Packing.residue (b:=16*radius n V+offset n V) hi rfl (fun _ => rfl)
      (by omega) (alignment n V i) (fun i => 8*radius n V+f i)
      (by omega)
  have hc : offset n V ≤ n.factorial+1 := Nat.sub_le ..
  refine ⟨by change 0 < radius n V; omega,⟨4+power n V,?_⟩,?_,?_,?_,?_,?_,?_,ht⟩
  · simp [Archive.den,table,radius,pow_add]
  · change n.factorial ≤ 16*radius n V
    omega
  · change offset n V ≤ 16*radius n V
    omega
  · change 0 < data n V f
    have ha := ht 0 hp
    by_contra! he
    rw [show data n V f = 0 by omega,Nat.zero_mod] at ha
    omega
  · intro i hi
    change 64*(offset n V+n.factorial*i) ≤ 16*radius n V
    have := Nat.mul_le_mul_left n.factorial hi.le
    omega
  · intro i hi
    have := hs i hi
    change _ ≤ radius n V
    omega
  · intro i hi
    have := hs i hi
    change _ ≤ 16*radius n V
    omega

variable {X : Type} {F : Domain X} {n V : X → ℕ}

theorem power_short (hn : Short F n) (hv : Short F V) :
    Short F (fun x => power (n x) (V x)) :=
  ((Short.const F 6).add ((hn.mul hn).add (hn.plus 2))).add
    ((((hv.plus 2).powC 2).times 16).add (hv.times 65536))

theorem radius_word (hn : Short F n) (hv : Short F V) :
    Word F (fun x => radius (n x) (V x)) :=
  (Word.const F 2).pow (power_short hn hv)

theorem offset_word (hn : Short F n) (hv : Short F V) :
    Word F (fun x => offset (n x) (V x)) :=
  (hn.factorial.plus 1).sub (((radius_word hn hv).times 16).mod hn.factorial)

theorem data_word {f : X → ℕ → ℕ} (hn : Short F n) (hv : Short F V) (hf : Listed F n f) :
    Word F (fun x => data (n x) (V x) (f x)) := by
  have hr := radius_word hn hv
  have hb := (hr.times 16).add (offset_word hn hv)
  apply Packing.encode_word (m:=fun x => address (n x) (V x))
    (z:=fun x i => 8*radius (n x) (V x)+f x i) hn hn.factorial
  · intro Y G u i hu hi _
    exact (hb.pull hu).add ((hn.factorial.pull hu).mul hi.word)
  · intro Y G u i hu hi hli
    exact ((hr.times 8).pull hu).add (hf hu hi hli)

end Packed

end ShortGCD.Acceleration.Binary
