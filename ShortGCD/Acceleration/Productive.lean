module

public import ShortGCD.Acceleration.Sample
public import ShortGCD.Acceleration.Separated

@[expose] public section

/-! # Counting separated positions with large residues

For a fixed cut, a position is productive if its residue has at most
a prescribed logarithmic loss. The absence of a successful opening
bounds the number in each bin.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {e : ℕ → ℕ} {A B : Finset ℕ} {N h k l a H i j w g x y t u v : ℕ}


def Rich (e : ℕ → ℕ) (h a i : ℕ) := i < h ∧ e h ≤ 2^a*(e i%e h)

def Separated (e : ℕ → ℕ) (A : Finset ℕ) (u : ℕ) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → u ≤ Nat.dist (lg (e i)) (lg (e j))

theorem Separated.subset (ha : Separated e A u) (hb : B ⊆ A) :
    Separated e B u := fun _ hi _ hj => ha _ (hb hi) _ (hb hj)

theorem ratio_of_lg {c d : ℕ} (s : Segment e N)
    (hh : h ≤ N) (hi : i < h) (hj : j < h)
    (hc : Coefficient e h i c) (hd : Coefficient e h j d)
    (ht : t+4 ≤ Nat.dist (lg (e i)) (lg (e j))) : Ratio (2^t) c d := by
  rw [Nat.dist] at ht
  have hl : lg (e i)+(t+3) < lg (e j) ∨ lg (e j)+(t+3) < lg (e i) := by omega
  rcases hl with he|he
  · have hv := lg_lower (s.pos i (hi.le.trans hh)) he
    left
    rw [show 4*2^t = (2:ℕ)^(t+2) by rw [pow_add,mul_comm]; rfl]
    exact hd.jump hc s hh (by rw [← mul_assoc,← pow_succ]; exact hv.le)
  · have hv := lg_lower (s.pos j (hj.le.trans hh)) he
    right
    rw [show 4*2^t = (2:ℕ)^(t+2) by rw [pow_add,mul_comm]; rfl]
    exact hc.jump hd s hh (by rw [← mul_assoc,← pow_succ]; exact hv.le)

namespace Sample

variable (s : Sample S e N w g) (f : Pivot e N h k l)
    (ha : k ≤ a) (hH : H+2 ≤ k)
    (hl : a*l^strength H ≤ left e h 0)
    (hr : a*l^strength H ≤ right e h N)
    (hno : ¬ Success S H w g)
    (hh : ∀ i ∈ A, Rich e h a i)
    (hsep : Separated e A (a*l^strength H+4))

include s f ha hH hl hr hno hh hsep

theorem rich_bin (ht : a*l^strength H ≤ 2^t)
    (he : ∀ i ∈ A, ∀ j ∈ A, lg (e i%e h) = lg (e j%e h)) :
    #A < sparseSize H*(t+1) := by
  by_contra! hn
  let r := fun i => e i%e h
  let T := A.image r
  have hm : mag a l (strength H) ≤ 2^w := by
    apply exp_le
    have := s.width (Nat.zero_le _) f.loc
    unfold left at hl
    omega
  have hpos := mag_pos a l (strength H)
  have h₀ : 0 < h := by
    obtain ⟨j,hj⟩ := card_pos.mp ((Nat.mul_pos (sparseSize_pos H)
      (Nat.succ_pos t)).trans_le hn)
    exact Nat.zero_lt_of_lt (hh j hj).1
  have hs : ∀ i ∈ A, ∃ b, Coefficient e h i b := fun i hi =>
    coefficient s.seg (hh _ hi).1 f.loc
  choose! b hb using hs
  have hb' : ∀ i ∈ A, b i ≤ 2^w := fun i hi =>
    (hb i hi).bound s.seg f.loc (s.ratio ((hh i hi).1.le.trans f.loc) f.loc)
  have hratio : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Ratio (mag a l (strength H)) (b i) (b j) :=
    fun i hi j hj hne => ratio_of_lg s.seg f.loc (hh i hi).1 (hh j hj).1
      (hb i hi) (hb j hj) (hsep i hi j hj hne)
  have hinj : Set.InjOn r ↑A := by
    intro i hi j hj heq
    by_contra hne
    have := (hratio _ hi _ hj hne).large hpos
    have := (hb i hi).pos
    have := (hb j hj).pos
    exact s.distinct h₀ f.loc (hb i hi).residue (hb j hj).residue
      (hb' i hi) (hb' j hj) (by omega) heq
  have hcard : #T = #A := card_image_of_injOn hinj
  have hR : ∀ x ∈ T, ∃ i ∈ A, r i = x := fun _ hx => mem_image.mp hx
  choose! I hI hr' using hR

  have hv : ∀ x ∈ T, I x < h := fun x hx => (hh _ (hI x hx)).1
  have ht' : ∀ x ∈ T, x < e h := by
    intro x hx
    rw [← hr' x hx]
    exact Nat.mod_lt _ (s.seg.pos _ f.loc)
  have hget : ∀ x ∈ T, Get S 1 x := by
    intro x hx
    rw [← hr' x hx]
    exact s.res_get ((hv x hx).le.trans f.loc) f.loc
  have hrow : ∀ x ∈ T, Row (e h) (prev e h) x (b (I x)) := by
    intro x hx
    have := (hb _ (hI x hx)).residue
    change Row _ _ (r (I x)) _ at this
    rwa [hr' x hx] at this
  have hrat : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      Ratio (mag a l (strength H)) (b (I x)) (b (I y)) := by
    intro x hx y hy hne
    apply hratio _ (hI x hx) _ (hI y hy)
    intro h
    exact hne ((hr' _ hx).symm.trans ((congrArg r h).trans (hr' _ hy)))
  have hgap : ∀ x ∈ T, ∀ y ∈ T, x < y → e h ≤ mag a l (strength H)*(y-x) := by
    intro x hx y hy hxy
    have hg := (hrat x hx y hy hxy.ne).large hpos
    have hx' := (hb _ (hI x hx)).pos
    have hy' := (hb _ (hI y hy)).pos
    have h₁ : e h ≤ 2^a*x := by
      rw [← hr' x hx]
      exact (hh _ (hI x hx)).2
    by_contra! h
    exact hno (s.small_gap f ha hH hl hr h₀ hxy (ht' _ hy).le h₁
      (hrow _ hx) (hrow _ hy) (hb' _ (hI x hx)) (hb' _ (hI y hy))
      (by omega) hg (hget _ hx) (hget _ hy) h.le)
  have hM : Marked S (e h) (prev e h) (mag a l (strength H)) (2^w) T (b ∘ I) := by
    refine ⟨hpos,s.seg.pos _ f.loc,hget,fun x hx => (ht' _ hx).le,?_,?_,
      fun x hx => ⟨(hb _ (hI x hx)).pos,hb' _ (hI x hx)⟩,hrow,hrat⟩
    · intro x hx y hy
      rw [← hr' x hx,← hr' y hy]
      have hj := hv y hy
      have h₁ := he _ (hI x hx) _ (hI y hy)
      exact lg_upper (t:=1) (s.res_pos hj f.loc) (by unfold r; omega)
    · intro x hx y hy hne
      rcases lt_or_gt_of_ne hne with h|h
      · rw [Nat.dist_eq_sub_of_le h.le]
        exact hgap _ hx _ hy h
      · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h.le]
        exact hgap _ hy _ hx h
  have ha' := hM.points.ready (t:=t) (H:=H) (by omega) (exp_le ht)
  rw [s.here h₀ f.loc] at ha'
  apply hno
  apply ha'.mono (by unfold depth; omega)
  unfold cost
  rw [← mul_assoc,pow_add,mul_add]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hm)
    (Nat.mul_le_mul_right _ hm))

theorem rich_card (ht : a*l^strength H ≤ 2^t) :
    #A < (a+1)*(sparseSize H*(t+1)) := by
  let m := fun i => lg (e h) - lg (e i%e h)
  by_contra! hn
  have h₁ : ∀ i ∈ A, m i < a+1 ∧ lg (e i%e h) ≤ lg (e h) := by
    intro i hi
    have hx := lg_mono (hh i hi).2
    rw [lg_shift _ (s.res_pos (hh _ hi).1 f.loc)] at hx
    exact ⟨by unfold m; omega,lg_mono (Nat.mod_lt _ (s.seg.pos _ f.loc)).le⟩
  obtain ⟨B,hB,hc,hf⟩ := bins m (a+1) (by omega) (fun i hi => (h₁ _ hi).1) hn
  refine hc.not_gt (s.rich_bin f ha hH hl hr hno (fun i hi => hh i (hB hi))
    (hsep.subset hB) ht ?_)
  intro i hi j hj
  have := hf _ hi _ hj
  have := (h₁ _ (hB hi)).2
  have := (h₁ _ (hB hj)).2
  unfold m at *
  omega

end Sample

end ShortGCD.Acceleration
