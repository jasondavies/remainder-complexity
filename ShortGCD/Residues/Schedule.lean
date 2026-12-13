module

public import ShortGCD.Residues.Rigidity

@[expose] public section

/-! # Scheduling a shortest generation

For a Euclidean length of at least three, the first new value is
`a % b`. The next new value must use it as divisor. An optimal
generation keeps the initial pair and this remainder until the
last step, which may overwrite the first input.
-/

namespace ShortGCD.Residues

open Finset TotalGuess
variable {a b n i j g k z : ℕ}

lemma minimal_list (ha : 0 < a) (b : ℕ) :
    ∃ l : List ℕ, l.length = G a b ∧ ValidFrom [a,b] l ∧ Nat.gcd a b ∈ a::b::l ∧
      l.Nodup ∧ ∀ v ∈ l, 0 < v ∧ v ≠ a ∧ v ≠ b := by
  obtain ⟨F,hs,hc,hg⟩ := (generates_G a b).to_facts
  have he := Diagram.interior_bound ha hs hg
  have hi := Diagram.interior_card a b F
  have hh := Diagram.fresh (a:=a) (b:=b) (F:=F) (by omega)
  obtain ⟨l,hv,hl,hn,hr⟩ := exists_list_of_reach hs hg
  have hb : l.toFinset ⊆ F.image Diagram.result := by
    intro v h
    obtain ⟨f,hf,rfl⟩ := hr v (List.mem_toFinset.mp h)
    exact mem_image_of_mem Diagram.result hf
  have hl' := (card_le_card hb).trans card_image_le
  rw [List.toFinset_card_of_nodup hn] at hl'
  have hlow : G a b ≤ l.length := by
    apply G_le
    refine ⟨_,_,le_rfl,by simpa using validFrom_derives hv,?_⟩
    simp only [List.mem_cons] at hl
    simpa [or_assoc,or_comm,or_left_comm] using hl
  refine ⟨l,by omega,hv,hl,hn,fun v h => ?_⟩
  obtain ⟨f,hf,rfl⟩ := hr v h
  exact hh.1 f hf

lemma long (hb : 0 < b) (hd : 3 ≤ divisions a b) :
    0 < Nat.gcd a b ∧ Nat.gcd a b < a%b ∧ a%b < b := by
  have h := divisions_step a hb.ne'
  have hp : 0 < a%b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,divisions_zero] at h
    omega
  have hg : Nat.gcd a b ∣ a%b :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_right ..)).mpr (Nat.gcd_dvd_left ..)
  refine ⟨Nat.gcd_pos_of_pos_right _ hb,?_,Nat.mod_lt _ hb⟩
  rcases (Nat.le_of_dvd hp hg).eq_or_lt with he|he
  · have hh : a%b ∣ b := he ▸ Nat.gcd_dvd_right a b
    rw [divisions_step _ hp.ne',Nat.mod_eq_zero_of_dvd hh,divisions_zero] at h
    omega
  exact he

lemma schedule (hab : b < a) (hb : 0 < b) (hd : 3 ≤ divisions a b) :
    ∃ l : List ℕ, l.length+1 = G a b ∧ ValidFrom [a%b,a,b] l ∧
      Nat.gcd a b ∈ l ∧ ∀ v ∈ l, 0 < v ∧ v ≠ a ∧ v ≠ b ∧ v ≠ a%b := by
  obtain ⟨hp,hg,hr⟩ := long hb hd
  obtain ⟨_|⟨r,l⟩,hlen,hv,hl,hn,hf⟩ := minimal_list (hb.trans hab) b
  · simp at hl
    omega
  obtain ⟨⟨x,hx,y,hy,_,he⟩,hv⟩ := hv
  have h := hf r (by simp)
  have er : r = a%b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp_all only [Nat.mod_self,Nat.mod_eq_of_lt hab] <;> omega
  clear he
  subst r
  refine ⟨l,hlen,hv,?_,fun v h => ?_⟩
  · simp only [List.mem_cons] at hl
    rcases hl with h|h|h|h <;> omega
  · obtain ⟨hp,ha,hb⟩ := hf v (List.mem_cons_of_mem _ h)
    exact ⟨hp,ha,hb,fun e => (List.nodup_cons.mp hn).1 (e ▸ h)⟩

theorem cost_two (hab : b < a) (hb : 0 < b) (hd : 3 ≤ divisions a b) : 2 ≤ G a b := by
  obtain ⟨l,e,_,hg,_⟩ := schedule hab hb hd
  have := List.length_pos_of_mem hg
  omega

theorem four (hab : b < a) (hb : 0 < b) :
    min (divisions a b) 4 ≤ Book.callsGcd a b := by
  rw [Book.callsGcd_exact hab hb]
  by_cases h : 3 ≤ divisions a b
  · have := cost_two hab hb h
    omega
  · omega

lemma second {v x y : ℕ} (hab : b < a) (hb : 0 < b)
    (hx : x ∈ [a%b,a,b]) (hy : y ∈ [a%b,a,b]) (he : v = x%y)
    (hf : 0 < v ∧ v ≠ a ∧ v ≠ b ∧ v ≠ a%b) : y = a%b := by
  have hr := Nat.mod_lt a hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hy with h|rfl|rfl
  · exact h
  all_goals rcases hx with rfl|rfl|rfl <;>
    (try simp [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hab,Nat.mod_eq_of_lt (hr.trans hab)] at he) <;>
    omega


abbrev Slot (k : ℕ) := Fin (k+3)
abbrev Store (k : ℕ) := Slot k → ℕ

/-- The first three locations contain the two inputs and the first
remainder. The last assignment in the plan overwrites location zero. -/
inductive Plan (k : ℕ)
  | last (i j : Slot k)
  | more (i j d : Slot k) (tail : Plan k)
  deriving DecidableEq

namespace Plan
def len : Plan k → ℕ
  | .last .. => 1
  | .more _ _ _ q => q.len + 1

def left : Plan k → Slot k
  | .last i _ | .more i _ _ _ => i

def right : Plan k → Slot k
  | .last _ j | .more _ j _ _ => j

/-- Read only initialized slots. At a nonfinal step write into
the next unused location. This predicate describes one target
execution and places no restriction on the other inputs. -/
inductive Fits {k : ℕ} : Store k → ℕ → ℕ → Plan k → Prop
  | last {u : Store k} {m g : ℕ} {i j : Slot k}
      (hi : i.val < m) (hj : j.val < m) (hv : u j ≠ 0) (he : u i % u j = g) :
      Fits u m g (.last i j)
  | more {u : Store k} {m g : ℕ} {i j d : Slot k} {p : Plan k}
      (hi : i.val < m) (hj : j.val < m) (hv : u j ≠ 0) (hd : d.val = m)
      (h : Fits (Function.update u d (u i % u j)) (m+1) g p) :
      Fits u m g (.more i j d p)

lemma Fits.reads {p : Plan k} {u : Store k} (h : Fits u n g p) :
    p.left.val < n ∧ p.right.val < n := by
  cases h <;> exact ⟨by assumption,by assumption⟩

def Covers (u : Store k) (n : ℕ) (avail : List ℕ) :=
  ∀ x ∈ avail, ∃ i : Slot k, i.val < n ∧ u i = x

lemma make {avail l : List ℕ} {u : Store k} (hv : ValidFrom avail l)
    (hg : g ∈ l) (hn : n + l.length ≤ k+4) (hu : Covers u n avail) :
    ∃ p : Plan k, Fits u n g p ∧ p.len ≤ l.length ∧ u p.left % u p.right ∈ l := by
  induction l generalizing avail n u with
  | nil => simp at hg
  | cons v l ih =>
    obtain ⟨⟨x,hx,y,hy,hp,he⟩,ht⟩ := hv
    obtain ⟨i,hi,rfl⟩ := hu x hx
    obtain ⟨j,hj,rfl⟩ := hu y hy
    subst v
    rcases List.mem_cons.mp hg with rfl|hg
    · exact ⟨.last i j,.last hi hj hp rfl,by simp [len],List.mem_cons_self⟩
    have hl := List.length_pos_of_mem hg
    rw [List.length_cons] at hn
    let d : Slot k := ⟨n,by omega⟩
    let w := Function.update u d (u i%u j)
    have hw : Covers w (n+1) (u i%u j::avail) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨d,Nat.lt_succ_self _,Function.update_self ..⟩
      obtain ⟨t,ht,he⟩ := hu z hz
      have hne : t ≠ d := fun e => ht.ne (congrArg Fin.val e)
      exact ⟨t,by omega,(Function.update_of_ne hne ..).trans he⟩
    obtain ⟨q,hq,hc,_⟩ := ih ht hg (by omega : n+1+l.length ≤ k+4) hw
    exact ⟨.more i j d q,.more hi hj hp rfl hq,Nat.succ_le_succ hc,List.mem_cons_self⟩

lemma here {u : Store k} (hu : u 0 = a) (hv : u 1 = b) (hr : u 2 = a%b)
    (i : Slot k) (hi : i.val < 3) : u i ∈ [a%b,a,b] := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp only [Fin.ext_iff]
    change i.val = 0 ∨ i.val = 1 ∨ i.val = 2
    omega
  rcases h with rfl|rfl|rfl <;> simp [hu,hv,hr]

lemma build (hab : b < a) (hb : 0 < b) (hd : 3 ≤ divisions a b)
    (hk : G a b ≤ k+2) {u : Store k} (hu : u 0 = a) (hv : u 1 = b) (hr : u 2 = a%b) :
    ∃ p : Plan k, Fits u 3 (Nat.gcd a b) p ∧ p.len+1 ≤ G a b ∧ p.right = 2 := by
  obtain ⟨l,hl,hv',hg,hf⟩ := schedule hab hb hd
  have cover : Covers u 3 [a%b,a,b] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨2,show 2 < 3 by decide,hr⟩
    · exact ⟨0,show 0 < 3 by decide,hu⟩
    · exact ⟨1,show 1 < 3 by decide,hv⟩
  obtain ⟨p,hp,hlen,he⟩ := make hv' hg (by omega : 3+l.length ≤ k+4) cover
  have e := second hab hb (here hu hv hr _ hp.reads.1) (here hu hv hr _ hp.reads.2) rfl (hf _ he)
  have hlt := Nat.mod_lt a hb
  have hn := hp.reads.2
  refine ⟨p,hp,by omega,?_⟩
  have hx : p.right = 0 ∨ p.right = 1 ∨ p.right = 2 := by
    simp only [Fin.ext_iff]
    change p.right.val = 0 ∨ p.right.val = 1 ∨ p.right.val = 2
    omega
  rcases hx with h|h|h
  · rw [h,hu] at e; omega
  · rw [h,hv] at e; omega
  · exact h

end Plan
end ShortGCD.Residues
