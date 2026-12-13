module

public import ShortGCD.Search.Batch.Schedule

@[expose] public section

/-! # Shared preparation for all orders of the final level
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Context

variable {w h k : ℕ} {l : Schedule} {s : Store} {p : Input} {z c : ℕ}
  {hard : Bool} {S : Finset ℕ}

/-- Work before the first last-level term is tried. Here h+2 is
the generation-cost cutoff and k bounds the merge-sort depth. -/
def overhead (w h k : ℕ) := 3*W (h+1) + (2*k*(terms h).card + fee w (terms (h+1)))

def batch (h : ℕ) (l : Schedule) := ∀ S ∈ l, S ⊆ level (h+2)

def start (w h k : ℕ) (hard : Bool) (l : Schedule) (q : Tree w 2) : Prop :=
  ∀ p : Input, 0 < p.2 → ∀ s : Store, s 0 = p.1 → s 1 = p.2 →
    ∃ c z d, Exec q s c z ∧ c ≤ 3*W (h+1) + (2*k*(terms h).card + d) ∧
      Target hard w (terms (h+1)::l) p z d

theorem compiled (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k) (hs : batch h l) (hard : Bool) :
    ∃ q, start w h k hard l q := by
  have ha : Performs w (Target hard w (terms (h+1)::l)) initial
      (3*W (h+1)+(2*k*(terms h).card+0)) := by
    apply beforeTask (prepare initial (terms_closed (h+1)))
    intro V _ hv
    apply beforeTask (order hv hk)
    intro U hu ho
    apply run (hv.persist hu) ho hw
    intro S he
    rcases List.mem_cons.mp he with rfl|he
    · exact .inl (Subset.refl _)
    exact .inr (hs S he)
  obtain ⟨q,hq⟩ := ha
  refine ⟨q,fun p hp s h₀ h₁ => ?_⟩
  have hl : initial.Loads p s := by
    intro i hi
    change i < 2 at hi
    interval_cases i
    · exact h₀
    exact h₁
  obtain ⟨c,z,d,hc,hd,he⟩ := hq p hp s hl
  exact ⟨c,z,d,hc,by omega,he⟩

def Covers (S : Finset ℕ) (l : Schedule) := ∀ i ∈ S, ∃ U ∈ l, i ∈ U
variable {d d' b : ℕ} {z' : ℕ}

/-- The extra batch containing a selected occurrence is charged
twice. Every other last-level batch is charged at most once. -/
theorem coupled (hc : Covers (level (h+2)) l) (hb : ∀ S ∈ l, S.card ≤ b)
    (hp : 0 < p.2) (hg : cost p ≤ h+2)
    (ht : Target false w (terms (h+1)::l) p z d)
    (hr : Target false w (terms (h+1)::l.reverse) p z' d') :
    d+d' ≤ 2*fee w (terms (h+1)) + toll w l + ((w+1)*b+2) := by
  obtain ⟨i,hi,he⟩ := occurrence p hp hg
  rw [terms_succ] at hi
  rcases mem_union.mp hi with hi|hi
  · have ha := (ht.hit [] l _ rfl i hi he).2
    have hd := (hr.hit [] l.reverse _ rfl i hi he).2
    rw [toll_nil] at ha hd
    omega
  obtain ⟨S,hs,hi⟩ := hc i hi
  have hf : fee w S ≤ (w+1)*b+2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (hb _ hs)) _
  obtain ⟨a,r,rfl⟩ := List.append_of_mem hs
  have ha := (ht.hit (terms (h+1)::a) r S rfl i hi he).2
  have hd := (hr.hit (terms (h+1)::r.reverse) a.reverse S
    (by simp [List.reverse_append]) i hi he).2
  rw [toll_cons] at ha
  rw [toll_cons,toll_reverse] at hd
  rw [toll_append,toll_cons]
  omega

/-- One fair bit chooses the order. Each program is total, including
off the promise where no bound on time is imposed. -/
theorem fair (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k)
    (hs : batch h l) (hc : Covers (level (h+2)) l) (hb : ∀ S ∈ l, S.card ≤ b) :
    ∃ q r : Tree w 2, ∀ a b' : ℕ, ∀ s : Store, s 0 = a → s 1 = b' →
      ∃ x y, Exec q s x (a.gcd b') ∧ Exec r s y (a.gcd b') ∧
        (G a b' ≤ h+2 → x+y ≤ 2*overhead w h k + toll w l + ((w+1)*b+2)) := by
  obtain ⟨q,hq⟩ := compiled hw hk hs false
  have he : batch h l.reverse := fun _ hm => hs _ (List.mem_reverse.mp hm)
  obtain ⟨r,hr⟩ := compiled hw hk he false
  let ret : Tree w 2 := .ret 0
  refine ⟨.test 1 ret q,.test 1 ret r,fun a b' s h₀ h₁ => ?_⟩
  rcases b'.eq_zero_or_pos with rfl|hp
  · rw [Nat.gcd_zero_right,← h₀]
    exact ⟨0,0,.yes h₁ (.ret ..),.yes h₁ (.ret ..),fun _ => Nat.zero_le _⟩
  obtain ⟨x,z,d,hx,h₁',ht⟩ := hq (a,b') hp s h₀ h₁
  obtain ⟨y,z',d',hy,h₂',ht'⟩ := hr (a,b') hp s h₀ h₁
  rw [ht.total rfl] at hx
  rw [ht'.total rfl] at hy
  refine ⟨x,y,.no (h₁.trans_ne hp.ne') hx,.no (h₁.trans_ne hp.ne') hy,?_⟩
  intro hg
  have := coupled (p:=(a,b')) hc hb hp hg ht ht'
  unfold overhead
  omega

end Batch

end ShortGCD.Search
