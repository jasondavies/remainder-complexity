module

public import ShortGCD.Deterministic.Metadata
public import ShortGCD.Deterministic.Verify

@[expose] public section

/-! # Exhausting the short register programs

A code uses a finite alphabet of commands with a padding symbol.
One digit specifies the result slot. Its other digits specify a
sequence of assignments, each using exactly the remainder circuit.
-/

noncomputable section

namespace ShortGCD.Deterministic

open scoped Classical

variable {I X : Type} {F : Domain X} {g : X → I} {f : I → X → ℕ}
  {p : I → X → Prop}

theorem Stored.select [Finite I] (hg : ∀ i, Checks F (fun x => g x = i))
    (h : ∀ i, Stored F (f i)) : Stored F (fun x => f (g x) x) := by
  let _ := Fintype.ofFinite I
  have hi (s : Finset I) : ∃ k, Stored F k ∧ ∀ x, g x ∈ s → k x = f (g x) x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,.zero _,by simp⟩
    | insert i s _ ih =>
      obtain ⟨k,hk,he⟩ := ih
      refine ⟨_,(h i).choose hk (hg i),?_⟩
      intro x hx
      by_cases h' : g x = i
      · simp [h']
      · exact (ite_eq_right h').trans (he x ((Finset.mem_insert.mp hx).resolve_left h'))
  obtain ⟨k,hk,he⟩ := hi .univ
  exact hk.congr fun x => he x (Finset.mem_univ _)

theorem Checks.select [Finite I] (hg : ∀ i, Checks F (fun x => g x = i))
    (h : ∀ i, Checks F (p i)) : Checks F (fun x => p (g x) x) := by
  have H := Checks.fixed (p:=fun x i => g x = i → p i x)
    (fun i => (hg i).imp (h i))
  exact H.congr fun x => by simp

theorem Stored.array [Finite I] {Y : Type} {u : X → Y}
    {v : I → Y → ℕ} (h : ∀ i, Stored F (fun x => v i (u x))) :
    Relative F ((Encoding.mkPair (fun i => fun y => (v i y:ℝ)) (J:=Empty) Empty.elim).pull u) := by
  let B := fun i => Encoding.natural (fun x => v i (u x))
  have hh : Relative F (.vector B) := .collect h
  have hm : Maps (.vector B)
      (Encoding.mkPair (fun i => fun y => (v i y:ℝ)) (J:=Empty) Empty.elim) u :=
    Maps.tuple (fun i => (Natural.input (fun x => v i (u x))).comp (.component B i)) (fun j => j.elim)
  exact hh.after hm

namespace Digits

def get (b v j : ℕ) := v/b^j%b

theorem index {b : ℕ} (hb : 0 < b) (v j : ℕ) : get b v j < b := Nat.mod_lt _ hb

theorem encode (b : ℕ) (hb : 0 < b) (n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < b) :
    ∃ v < b^n, ∀ j < n, get b v j = f j := by
  induction n generalizing f with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih (fun j => f (j+1)) (fun j hj => hf _ (by omega))
    have h₀ := hf 0 (by omega)
    refine ⟨f 0+b*v,?_,?_⟩
    · rw [pow_succ']
      have h := Nat.mul_le_mul_left b hv
      rw [Nat.mul_succ] at h
      omega
    · intro j hj
      cases j with
      | zero => simp [get,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₀]
      | succ j =>
        rw [get,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt h₀,Nat.zero_add]
        exact he j (by omega)

variable {b v i : X → ℕ}

theorem computed (hb : Number F b) (hv : Number F v) (hi : Number F i) :
    Number F (fun x => get (b x) (v x) (i x)) :=
  (hv.div (hb.pow hi)).mod hb

end Digits

namespace Code

open TailProgram (inputs)

abbrev Symbol := Option Command × Slot
def alphabet := Fintype.card Symbol
theorem pos : 0 < alphabet := Fintype.card_pos

def symbol (v i : ℕ) : Symbol :=
  (Fintype.equivFin Symbol).symm ⟨Digits.get alphabet v i,Digits.index pos _ _⟩

def commands (s : Symbol) := s.1.toList

def program (v : ℕ) : ℕ → Code
  | 0 => []
  | j+1 => program v j ++ commands (symbol v j)

def eval (a b v j : ℕ) : Store := run (inputs 22 a b) (program v j)

def result (a b v r : ℕ) := eval a b v r (symbol v r).2

def check (a b z v r : ℕ) := Guard z (inputs 22 a b) (program v r)

def count (r : ℕ) := alphabet^(r+1)

theorem size (v r : ℕ) : (program v r).length ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [program,List.length_append]
    apply Nat.add_le_add ih
    unfold commands
    cases (symbol v r).1 <;> simp

theorem available {a b z v r : ℕ} (h : check a b z v r) : Available a b z r (result a b v r) :=
  ⟨program v r,(symbol v r).2,size v r,h,rfl⟩

theorem represent {a b z r x : ℕ} (h : Available a b z r x) :
    ∃ v < count r, check a b z v r ∧ result a b v r = x := by
  obtain ⟨w,i,hw,hg,rfl⟩ := h
  let f : ℕ → Symbol := fun j => (w[j]?,i)
  obtain ⟨v,hv,ht⟩ := Digits.encode alphabet pos (r+1)
    (fun j => (Fintype.equivFin Symbol (f j)).val) (fun _ _ => Fin.isLt _)
  have he (j : ℕ) (hj : j ≤ r) : symbol v j = f j := by
    unfold symbol
    apply (Fintype.equivFin Symbol).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (ht j (Nat.lt_succ_of_le hj))
  have he' (j : ℕ) (hj : j ≤ r) : program v j = w.take j := by
    induction j with
    | zero => simp [program]
    | succ j ih =>
      rw [program,ih (by omega),he j (by omega),List.take_add_one]
      rfl
  have hs : program v r = w := (he' r le_rfl).trans (List.take_of_length_le hw)
  refine ⟨v,hv,by rwa [check,hs],?_⟩
  rw [result,eval,hs,he r le_rfl]

variable {a b v i z r : X → ℕ}

theorem knows_symbol (hv : Number F v) (hi : Number F i) (s : Symbol) :
    Checks F (fun x => symbol (v x) (i x) = s) := by
  have h := Digits.computed (.const F alphabet) hv hi
  refine (h.eq (.const _ (Fintype.equivFin Symbol s).val)).congr ?_
  intro x
  rw [← (Fintype.equivFin Symbol).injective.eq_iff (a:=symbol _ _) (b:=s),
    symbol,Equiv.apply_symm_apply]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem knows_count (hr : Number F r) : Number F (fun x => count (r x)) :=
  (Number.const F alphabet).pow hr.succ


def view := Encoding.mkPair (fun i : Slot => fun w : Store => (w i:ℝ)) (J:=Empty) Empty.elim

theorem collect {u : X → Store} (h : ∀ i, Stored F (fun x => u x i)) :
    Relative F (view.pull u) := Stored.array (v:=fun i w => w i) (u:=u) h

theorem read {u : X → Store} (h : Relative F (view.pull u)) (i : Slot) :
    Stored F (fun x => u x i) := h.stored (Read.get (k:=.data) (view.pull u) i)

theorem step {u : X → Store} (h : Relative F (view.pull u)) (s : Symbol) (i : Slot) :
    Stored F (fun x => run (u x) (commands s) i) := by
  rcases s with ⟨_|c,k⟩
  · exact read h i
  · by_cases he : i = c.2.2
    · subst i
      refine ((read h c.1).mod (read h c.2.1)).congr ?_
      intro x
      change _ = write (u x) c c.2.2
      rw [write,Function.update_self]
    · refine (read h i).congr ?_
      intro x
      change _ = write (u x) c i
      rw [write,Function.update_of_ne he]

theorem executes (ha : Stored F a) (hb : Stored F b) (hv : Number F v) (hi : Number F i) :
    Relative F (view.pull (fun x => eval (a x) (b x) (v x) (i x))) := by
  let u := fun x j => eval (a x) (b x) (v x) j
  refine Relative.iterate view u hi (collect ?_) (collect ?_)
  · intro k
    by_cases h : k.val = 1
    · exact hb.congr (fun x => by simp [u,eval,program,run_nil,inputs,h])
    · exact ha.congr (fun x => by simp [u,eval,program,run_nil,inputs,h])
  · intro k
    let L := F.state i view u
    have hu : Relative L (view.pull (fun z => u z.x z.j)) :=
      .of_maps (.right _ _)
    have v' := hv.pull (F.original i view u)
    have i' := hi.index.pull (F.back i view u)
    refine (Stored.select (F:=L) (g:=fun z => symbol (v z.x) z.j) (f:=fun s z => run (u z.x z.j) (commands s) k)
      (knows_symbol v' i') (fun s => step hu s k)).congr ?_
    intro z
    dsimp only [u,id,eval]
    rw [program,run_append]

theorem reads (ha : Stored F a) (hb : Stored F b) (hv : Number F v) (hr : Number F r) :
    Stored F (fun x => result (a x) (b x) (v x) (r x)) := by
  have h := executes ha hb hv hr
  exact Stored.select (F:=F) (g:=fun x => symbol (v x) (r x)) (f:=fun s : Symbol => fun x => eval (a x) (b x) (v x) (r x) s.2)
    (knows_symbol hv hr) (fun s => read h s.2)

theorem test_command {u : X → Store} (h : Relative F (view.pull u)) (hz : Stored F z)
    (s : Symbol) : Checks F (fun x => Guard (z x) (u x) (commands s)) := by
  rcases s with ⟨_|c,k⟩
  · exact Checks.trivial F True
  · have e := read h c.2.1
    exact (e.isZero.or (hz.le e)).and (.trivial F True)

theorem check_iff (a b z v r : ℕ) : check a b z v r ↔
    ∀ j < r, Guard z (eval a b v j) (commands (symbol v j)) := by
  induction r with
  | zero => simp [check,program,Guard]
  | succ r ih =>
    rw [Nat.forall_lt_succ_right,← ih,check,check,program,guard_append]
    rfl

theorem guards (ha : Stored F a) (hb : Stored F b) (hz : Stored F z)
    (hv : Number F v) (hr : Number F r) :
    Checks F (fun x => check (a x) (b x) (z x) (v x) (r x)) := by
  simp only [check_iff]
  refine Checks.below hr ?_
  intro Y G u j hu hj
  have h := executes (ha.pull hu) (hb.pull hu) (hv.pull hu) hj
  exact Checks.select (F:=G) (g:=fun y => symbol (v (u y)) (j y))
    (p:=fun s y => Guard (z (u y)) (eval (a (u y)) (b (u y)) (v (u y)) (j y)) (commands s))
    (knows_symbol (hv.pull hu) hj) (test_command h (hz.pull hu))

end Code
end ShortGCD.Deterministic
