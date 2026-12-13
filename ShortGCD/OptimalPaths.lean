module

public import ShortGCD.ExactCertificates
public import ShortGCD.TotalGuess

@[expose] public section

/-! # Paths on which Euclid is exactly optimal

Weak optimality in (4F-3) and (4F-4) of Moschovakis's *Abstract
Recursion and Intrinsic Complexity* does hold for Euclid. For every
positive prescribed division count and gcd there is a pair on which
the intrinsic cost without one-tests equals the division count.

In fact, at each step of the examples Euclid produces the smallest
positive integer obtainable even in that many *parallel* rounds
of taking all remainders. The inputs can be very large in terms of
the division count, consistently with the failure of (4F-5).
-/

namespace ShortGCD.OptimalPaths

open TotalGuess (divisions divisions_step divisions_zero)
variable {a b c g A x y z n m q : ℕ} {S T : Set ℕ}

/-- All values available after one parallel round. -/
def expand (S : Set ℕ) : Set ℕ :=
  S ∪ {z | ∃ x ∈ S, ∃ y ∈ S, 0 < y ∧ z = x%y}

def rounds : ℕ → Set ℕ → Set ℕ
  | 0, S => S
  | n+1, S => rounds n (expand S)

lemma rounds_succ (n : ℕ) (S : Set ℕ) :
    rounds (n+1) S = expand (rounds n S) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih => exact ih (expand S)

lemma rounds_mono (hn : m ≤ n) : rounds m S ⊆ rounds n S := by
  induction hn with
  | refl => exact le_rfl
  | step _ ih => rw [rounds_succ]; exact ih.trans Set.subset_union_left

lemma generated {U : Finset ℕ} (h : Generates U n x) (hU : ↑U ⊆ S) :
    x ∈ rounds n S := by
  obtain ⟨i,V,hi,hd,hx⟩ := h
  apply rounds_mono hi
  suffices ↑V ⊆ rounds i S from this hx
  clear hi hx
  induction hd with
  | refl => exact hU
  | @step V i u v hd hu hv hp ih =>
    rw [rounds_succ]
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact .inr ⟨u,ih hu,v,ih hv,hp,rfl⟩
    · exact .inl (ih hw)

/-- Every representation with a small enough second coefficient
has these properties. Only the first coefficient will be needed for
the change of basis. -/
def Fits (A a b x : ℕ) : Prop :=
  x ≤ A ∧ (0 < x → b ≤ x) ∧
  ∃ u v : ℤ, (x:ℤ) = u*a + v*b ∧ 0 ≤ u ∧ u*b ≤ x

lemma fits_of_small {u v : ℤ} (hx : x ≤ A) (hb : 0 < b)
    (hab : b ≤ a)
    (he : (x:ℤ) = u*a + v*b) (hs : (|v|+1)*b ≤ (a:ℤ)) :
    Fits A a b x := by
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hab' : (b:ℤ) ≤ a := by exact_mod_cast hab
  have hv := mul_le_mul_of_nonneg_right (le_abs_self v) hb'.le
  have hv' := mul_le_mul_of_nonneg_right (neg_le_abs v) hb'.le
  have hu : 0 ≤ u := by
    by_contra! hu
    have : u ≤ -1 := by omega
    nlinarith only [he,hv,hs,mul_le_mul_of_nonneg_right this (hb'.le.trans hab'),
      hb',Int.natCast_nonneg x]
  have hl : u*b ≤ (x:ℤ) := by
    rcases hu.eq_or_lt with h|h
    · rw [← h,zero_mul]; exact Int.natCast_nonneg _
    have : 1 ≤ u := h
    nlinarith only [he,hs,hv',mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hab')]
  refine ⟨hx,?_,u,v,he,hu,hl⟩
  intro hp
  rcases hu.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add] at he
    have : b ∣ x := by
      exact_mod_cast (show (b:ℤ) ∣ (x:ℤ) from ⟨v,he.trans (mul_comm ..)⟩)
    exact Nat.le_of_dvd hp this
  · exact_mod_cast (show (b:ℤ) ≤ (x:ℤ) from
      (le_mul_of_one_le_left hb'.le (show 1 ≤ u from h)).trans hl)

/-- The potentially large new quotient still satisfies `q*y ≤ x`.
After changing from `a,b` to `b,c` this bounds the *second*
coefficient in the new basis. -/
lemma Fits.transition (hx : Fits A a b x) (hy : Fits A a b y)
    (he : x = z+q*y) (hr : c = a%b) (hc : 0 < c) (hgap : A < (b/c)*b) :
    Fits A b c z := by
  have hb : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hgap
  obtain ⟨hA,_,u,v,hx',hu,hu'⟩ := hx
  obtain ⟨_,_,r,s,hy',hr',hr''⟩ := hy
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hq : (0:ℤ) ≤ q := Int.natCast_nonneg _
  have he' : (x:ℤ) = z+(q:ℤ)*y := by exact_mod_cast he
  have hA' : (x:ℤ) ≤ A := by exact_mod_cast hA
  have hv : |u-(q:ℤ)*r| * b ≤ (x:ℤ) := by
    rw [← abs_of_pos hb', ← abs_mul, sub_mul, mul_assoc]
    exact abs_le.mpr (by
      constructor <;> nlinarith only [hu',he',Int.natCast_nonneg z,
        mul_nonneg hu hb'.le,mul_nonneg hq (mul_nonneg hr' hb'.le),
        mul_le_mul_of_nonneg_left hr'' hq])
  have hv' : |u-(q:ℤ)*r| < ((b/c:ℕ):ℤ) := by
    apply lt_of_mul_lt_mul_right _ hb'.le
    exact (hv.trans hA').trans_lt (by exact_mod_cast hgap)
  have ha : (a:ℤ) = c+(b:ℤ)*(a/b:ℕ) := by
    exact_mod_cast (show a = c+b*(a/b) by rw [hr,Nat.mod_add_div])
  apply fits_of_small (u := (u-(q:ℤ)*r)*(a/b:ℕ)+v-(q:ℤ)*s) (v := u-(q:ℤ)*r)
    (by omega) hc (hr.trans_le (Nat.mod_lt _ hb).le)
  · rw [ha] at hx' hy'
    rw [hx',hy'] at he'
    linear_combination -he'
  · exact (mul_le_mul_of_nonneg_right (show |u-(q:ℤ)*r|+1 ≤ ((b/c:ℕ):ℤ) by omega)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast Nat.div_mul_le_self b c)

lemma fits_expand (hs : ∀ x ∈ S, Fits A a b x)
    (hr : c = a%b) (hc : 0 < c) (hgap : A < (b/c)*b) :
    ∀ z ∈ expand S, Fits A b c z := by
  rintro z (hz | ⟨x,hx,y,hy,_,rfl⟩)
  · exact (hs z hz).transition (hs z hz) (q:=0) (by simp) hr hc hgap
  · exact (hs x hx).transition (hs y hy) (q:=x/y)
      (by rw [mul_comm,Nat.mod_add_div]) hr hc hgap

/-- The numerical condition on the successive Euclidean pairs.
The bound `A` stays fixed through all the changes of basis. -/
def Gaps (A a b : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => 0 < a%b ∧ A < (b/(a%b))*b ∧ Gaps A b (a%b) n

lemma remainder_step (a b n : ℕ) :
    remainder a b (n+1) = remainder b (a%b) n := by
  suffices euclidPair a b (n+1) = euclidPair b (a%b) n from congrArg Prod.fst this
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun p : ℕ × ℕ => (p.2,p.1%p.2)) ih

lemma round_bound (hgap : Gaps A a b n) (hs : ∀ x ∈ S, Fits A a b x)
    (hm : m ≤ n) : ∀ z ∈ rounds m S, 0 < z → remainder a b (m+1) ≤ z := by
  induction m generalizing n a b S with
  | zero => exact fun z hz => (hs z hz).2.1
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hp,h,h'⟩ := hgap
      rw [remainder_step]
      exact ih h' (fits_expand hs rfl hp h) (by omega)

lemma fits_start (hab : b ≤ a) : ∀ x ∈ ({a,b} : Set ℕ), Fits a a b x := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro _ (rfl|rfl)
  · exact ⟨le_rfl,fun _ => hab,1,0,by simp,by decide,by simpa⟩
  · exact ⟨hab,fun _ => le_rfl,0,1,by simp,le_rfl,by simp⟩

lemma Gaps.positive (h : Gaps A a b n) (hb : 0 < b)
    (hm : m ≤ n) : 0 < remainder a b (m+1) := by
  induction m generalizing a b n with
  | zero => exact hb
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hp,_,h'⟩ := h
      rw [remainder_step]
      exact ih h' hp (by omega)

/-- Euclid attains the smallest positive value after *every* round
in any segment satisfying the gap condition. -/
theorem least_after_rounds (hab : b < a) (hb : 0 < b) (hgap : Gaps a a b n)
    (hm : m ≤ n) :
    IsLeast {z ∈ rounds m {a,b} | 0 < z} (remainder a b (m+1)) := by
  have hp := hgap.positive hb hm
  have hd := euclid_derives a b m (fun i hi => hgap.positive hb (by omega))
  refine ⟨⟨?_,hp⟩,fun z hz => round_bound hgap (fits_start hab.le) hm z hz.1 hz.2⟩
  exact generated ⟨m,_,le_rfl,hd,mem_euclidStore (by omega)⟩ (by simp)

theorem cost (hab : b < a) (hb : 0 < b) (hgap : Gaps a a b n)
    (he : remainder a b (n+1) = Nat.gcd a b) : G a b = n := by
  have hp : ∀ i, i < n+1 → 0 < remainder a b (i+1) :=
    fun _ hi => hgap.positive hb (by omega)
  apply le_antisymm
  · apply G_le
    exact ⟨n,_,le_rfl,euclid_derives a b n (fun i hi => hp i (by omega)),
      he ▸ mem_euclidStore (by omega)⟩
  · by_contra! h
    have hl := least_after_rounds hab hb hgap h.le
    have hl' : remainder a b (G a b+1) ≤ Nat.gcd a b :=
      hl.2 ⟨generated (generates_G a b) (by simp),Nat.gcd_pos_of_pos_right a hb⟩
    have hs := remainder_desc hab hp (G a b+1) (by omega)
    have hs' := remainder_lower hab hp (G a b+2) (by omega)
    exact hs.not_ge (hl'.trans (he.symm.le.trans hs'))


lemma feed {F : Finset RemFact} (h : Reach F b (a%b) x) :
    Reach (insert (a,b,a%b) F) a b x := by
  induction h with
  | left => exact .right
  | right => exact .step (Finset.mem_insert_self ..) .left .right
  | step hf _ _ ih ih' => exact .step (Finset.mem_insert_of_mem hf) ih ih'

/-- The Euclidean run gives a certificate which uses only one
zero-test and no one-tests. -/
lemma certificate (a b : ℕ) :
    ∃ U : Cert, U.CertifiesGcd a b ∧ U.eq1s = ∅ ∧
      U.eq0s = {(0,true)} ∧ U.rems.card ≤ divisions a b := by
  induction b, a using Nat.gcd.induction with
  | H0 a =>
    refine ⟨⟨∅,{(0,true)},∅⟩,⟨by simp [Cert.Sound,SoundRems],
      ⟨by simp,?_,by simp⟩,by simpa using (Reach.left (F:=∅) (a:=a) (b:=0)),?_⟩,
      rfl,rfl,by simp⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact .right
    · intro π h
      have hzero : π 0 = 0 := (h.2.1 (0,true) (by simp)).mpr rfl
      simp [hzero]
  | H1 b a hb ih =>
    obtain ⟨U,⟨hs,hg,hr,hπ⟩,h1,h0,hc⟩ := ih
    let V := {U with rems := insert (a,b,a%b) U.rems}
    refine ⟨V,⟨⟨?_,hs.2⟩,⟨?_,fun p h => feed (hg.2.1 p h),
      fun p h => feed (hg.2.2 p h)⟩,?_,?_⟩,h1,h0,?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact ⟨hb.ne',rfl⟩
      · exact hs.1 _ hf
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact ⟨.left,.right⟩
      · exact ⟨feed (hg.1 f hf).1,feed (hg.1 f hf).2⟩
    · rw [← TotalGuess.gcd_step]
      exact feed hr
    · intro π hp
      have hu : U.Respects π :=
        ⟨fun f hf => hp.1 f (Finset.mem_insert_of_mem hf),hp.2⟩
      have he : π (a%b) = π a % π b := (hp.1 (a,b,a%b) (Finset.mem_insert_self ..)).2
      rw [← TotalGuess.gcd_step,hπ π hu,he,TotalGuess.gcd_step]
    · rw [divisions_step a hb.ne']
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ hc)

theorem certificate_bound (a b : ℕ) : callsGcd a b ≤ divisions a b := by
  obtain ⟨U,h,h1,_,hc⟩ := certificate a b
  exact le_trans (Nat.sInf_le (s:={k | ∃ V : Cert, V.CertifiesGcd a b ∧
    V.eq1s = ∅ ∧ V.rems.card = k}) ⟨U,h,h1,rfl⟩) hc

/-- For the example with `n+1` divisions start with `q`, square
after each division, and build the path backwards from the gcd. -/
inductive Path (g : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | last (q : ℕ) : Path g 0 q (q*g) g
  | more {n q b c : ℕ} : Path g n (q^2) b c → Path g (n+1) q (q*b+c) b

lemma path_exists (g n q : ℕ) : ∃ a b, Path g n q a b := by
  induction n generalizing q with
  | zero => exact ⟨_,_,.last q⟩
  | succ n ih =>
    obtain ⟨b,c,h⟩ := ih (q^2)
    exact ⟨_,_,.more h⟩

structure Bounds (g n q a b : ℕ) : Prop where
  pos : 0 < b
  lt : b < a
  ratio : q*b ≤ a
  size : (q-1)*a < q^(2^(n+1))*g
  gcd : Nat.gcd a b = g
  endval : remainder a b (n+1) = g
  count : divisions a b = n+1
  gaps : ∀ A ≤ (q-1)*a, Gaps A a b n

lemma Path.bounds (h : Path g n q a b) (hg : 0 < g) (hq : 2 ≤ q) :
    Bounds g n q a b := by
  induction h with
  | last q =>
    have hm : q*g%g = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
    refine ⟨hg,by nlinarith,le_rfl,?_,?_,rfl,?_,fun _ _ => trivial⟩
    · rw [show 2^(0+1) = (2:ℕ) by decide,sq,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    · rw [← TotalGuess.gcd_step,hm,Nat.gcd_zero_right]
    · rw [divisions_step _ hg.ne',hm,divisions_zero]
  | @more n q b c h ih =>
    have hq' : 2 ≤ q^2 := by nlinarith
    have ht := ih hq'
    have hb := ht.pos.trans ht.lt
    have hm : (q*b+c)%b = c := by rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt ht.lt]
    have hl : (q-1)*(q*b+c) ≤ (q^2-1)*b := by
      have he : q^2-1 = (q-1)*(q+1) := by
        rw [Nat.sub_mul,one_mul]
        have : q^2 = q*(q+1)-q := by rw [sq,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]
        omega
      rw [he,mul_assoc,add_mul,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ht.lt.le _)
    refine ⟨hb,by nlinarith,Nat.le_add_right ..,?_,?_,?_,?_,?_⟩
    · apply hl.trans_lt
      rw [pow_succ' 2 (n+1),pow_mul]
      exact ht.size
    · rw [← TotalGuess.gcd_step,hm,ht.gcd]
    · rw [remainder_step,hm,ht.endval]
    · rw [divisions_step _ hb.ne',hm,ht.count]
    · intro A ha
      rw [Gaps,hm]
      refine ⟨ht.pos,lt_of_le_of_lt (ha.trans hl) ?_,ht.gaps A (ha.trans hl)⟩
      have hq'' := (Nat.le_div_iff_mul_le ht.pos).mpr ht.ratio
      exact Nat.mul_lt_mul_of_pos_right (by omega) hb

/-- The product of the prescribed quotients bounds the first input from below. -/
lemma Path.magnitude (h : Path g n q a b) :
    q^(2^(n+1)-1)*g ≤ a := by
  induction h with
  | last q => simp
  | @more n q b c h ih =>
    have hp : 0 < 2^(n+1) := by positivity
    have he : 2^(n+1+1)-1 = 2*(2^(n+1)-1)+1 := by rw [pow_succ 2 (n+1)]; omega
    rw [he,pow_succ',pow_mul,mul_assoc]
    exact (Nat.mul_le_mul_left q ih).trans (Nat.le_add_right ..)

/-- Exactly `n` rounds are needed even with all remainders taken in parallel. -/
lemma Path.parallel (h : Path g n q a b) (hg : 0 < g) (hq : 2 ≤ q) (m : ℕ) :
    g ∈ rounds m {a,b} ↔ n ≤ m := by
  have r := h.bounds hg hq
  have hgap := r.gaps a (by simpa using Nat.mul_le_mul_right a (show 1 ≤ q-1 by omega))
  constructor
  · intro hmem
    by_contra! hm
    have hl := least_after_rounds r.lt r.pos hgap hm.le
    have hl' : remainder a b (m+1) ≤ g := hl.2 ⟨hmem,hg⟩
    have hp : ∀ i, i < n+1 → 0 < remainder a b (i+1) :=
      fun _ hi => hgap.positive r.pos (by omega)
    have hs := remainder_desc r.lt hp (m+1) (by omega)
    have hs' := remainder_lower r.lt hp (m+2) (by omega)
    exact hs.not_ge (hl'.trans (r.endval.symm.le.trans hs'))
  · intro hm
    apply rounds_mono hm
    rw [← r.endval]
    exact (least_after_rounds r.lt r.pos hgap le_rfl).1.1

lemma Path.optimal (h : Path g n 2 a b) (hg : 0 < g) :
    0 < b ∧ b < a ∧ a < 2^(2^(n+1))*g ∧ Nat.gcd a b = g ∧ divisions a b = n+1 ∧
    G a b = n ∧ Book.callsGcd a b = n+1 ∧
    Book.callsRemGcd a b = (if g = 1 then n else n+1) ∧
    Book.callsCoprimeness a b = (if g = 1 then n else n+1) ∧
    ∀ m ≤ n, IsLeast {z ∈ rounds m {a,b} | 0 < z} (remainder a b (m+1)) := by
  have r := h.bounds hg le_rfl
  have hgaps := r.gaps a (by simp)
  have he := cost r.lt r.pos hgaps (r.endval.trans r.gcd.symm)
  have h₀ : callsGcd a b = n+1 := by
    have hl := G_lt_callsGcd (r.pos.trans r.lt) r.pos r.lt.ne'
    have hu := (certificate_bound a b).trans_eq r.count
    omega
  have h₁ : callsRemGcd a b = (if g = 1 then n else n+1) := by
    split
    · exact (callsRemGcd_eq_G (r.gcd.trans ‹g = 1›)).trans he
    · exact (callsRemGcd_eq_callsGcd (fun hc => ‹g ≠ 1›
        (r.gcd.symm.trans hc.gcd_eq_one))).trans h₀
  rw [Book.callsCoprimeness_eq_callsRemGcd,Book.callsRemGcd_eq,Book.callsGcd_eq]
  exact ⟨r.pos,r.lt,by simpa using r.size,r.gcd,r.count,he,h₀,h₁,h₁,
    fun _ hm => least_after_rounds r.lt r.pos hgaps hm⟩


/-- For any division count and any prescribed positive gcd the same
pair attains all the bounds above. -/
theorem examples (n : ℕ) (hg : 0 < g) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ a < 2^(2^(n+1))*g ∧ Nat.gcd a b = g ∧
      divisions a b = n+1 ∧ G a b = n ∧ Book.callsGcd a b = n+1 ∧
      Book.callsRemGcd a b = (if g = 1 then n else n+1) ∧
      Book.callsCoprimeness a b = (if g = 1 then n else n+1) ∧
      ∀ m ≤ n, IsLeast {z ∈ rounds m {a,b} | 0 < z} (remainder a b (m+1)) := by
  obtain ⟨a,b,h⟩ := path_exists g n 2
  exact ⟨a,b,h.optimal hg⟩

/-- (4F-3) and (4F-4) hold with factor one for Euclid, even
simultaneously for all three intrinsic costs on a single set. -/
theorem weak_optimality :
    ∃ D : Set (ℕ × ℕ),
      (∀ p ∈ D, 1 < p.2 ∧ p.2 < p.1 ∧
        divisions p.1 p.2 = Book.callsGcd p.1 p.2 ∧
        divisions p.1 p.2 = Book.callsRemGcd p.1 p.2 ∧
        divisions p.1 p.2 = Book.callsCoprimeness p.1 p.2) ∧
      (∀ n : ℕ, ∃ p ∈ D, Book.callsGcd p.1 p.2 = n+1) := by
  refine ⟨{p | ∃ n, Path 2 n 2 p.1 p.2},?_,?_⟩
  · rintro ⟨a,b⟩ ⟨n,h⟩
    change Path 2 n 2 a b at h
    obtain ⟨hb,hab,_,hg,hd,_,h₀,h₁,h₂,_⟩ := h.optimal (by decide)
    have hl := Nat.gcd_le_right a hb
    exact ⟨by change 1 < b; omega,hab,hd.trans h₀.symm,
      hd.trans h₁.symm,hd.trans h₂.symm⟩
  · intro n
    obtain ⟨a,b,h⟩ := path_exists 2 n 2
    exact ⟨(a,b),⟨n,h⟩,(h.optimal (by decide)).2.2.2.2.2.2.1⟩

end ShortGCD.OptimalPaths
