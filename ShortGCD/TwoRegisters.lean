module

public import ShortGCD.RegisterReplay

@[expose] public section

/-! # Two registers force the Euclidean divisions

Even partial correctness rules out replacing the smaller register
by the remainder while retaining the dividend. This includes runs
of nondeterministic programs that may diverge on other choices.
Only the zero test and the prime register terms are available.
-/

namespace ShortGCD.TwoRegisters

open Register TotalGuess

variable {ι : Type} {P : ι → Line 2 ι} {l l' : ι}
variable {i j : Fin 2} {a b c d n q r x y z : ℕ}

def pair (i : Fin 2) (a b : ℕ) : Fin 2 → ℕ := fun j => if j = i then a else b

theorem scale_pair (i : Fin 2) (n a b : ℕ) :
    (fun j => n*pair i a b j) = pair i (n*a) (n*b) := by
  funext j
  by_cases h : j = i <;> simp [pair,h]

def Sound (P : ι → Line 2 ι) (l : ι) (data : ℕ → ℕ → Fin 2 → ℕ) :=
  ∀ a b c z, 0 < b → b < a → Halts P (l,data a b) c z → z = Nat.gcd a b

lemma forget_large {F : ℕ → Fin 2 → ℕ} (h : Sound P l (fun _ b => F b))
    (hf : ∀ b, (fun j => 2*F b j) = F (2*b))
    (hb : 0 < b) (hr : Halts P (l,F b) c z) : False := by
  have ht := hr.scale (by decide : 0 < 2)
  rw [hf] at ht
  have he := h (2*b+1) (2*b) _ _ (by omega) (by omega) ht
  rw [Nat.add_comm,Nat.gcd_add_self_left] at he
  simp at he

lemma forget_small {F : ℕ → Fin 2 → ℕ} (h : Sound P l (fun a _ => F a))
    (hf : ∀ a, (fun j => 2*F a j) = F (2*a))
    (ha : 0 < a) (hr : Halts P (l,F a) c z) : False := by
  have ht := hr.scale (by decide : 0 < 2)
  rw [hf] at ht
  have he := h (2*a) 1 _ _ (by decide) (by omega) ht
  simp at he

/-- A successful suffix at (x,r) can be replayed after a stretch
and a scaling. The new pair is (qx',qr) where qr is the remainder
of qx' modulo x'-r, but q does not divide x'-r. -/
theorem discard (h : Sound P l (fun a b => pair i a (a%b)))
    (hr : Halts P (l,pair i x r) c z) (hl : r < x) : False := by
  let q := x+1
  let w := x + (q*r)*x.factorial
  have hp : 0 < x := by omega
  have hq : 0 < q := Nat.succ_pos _
  have hs := hr.replay (stretch_preserves hp (q*r)) (by
    intro j; dsimp [pair]; split <;> omega)
  have ht : stretch x (q*r) ∘ pair i x r = pair i w r := by
    funext j
    by_cases e : j = i <;> simp [e,pair,stretch,w,hl.ne]
  rw [ht] at hs
  have hh := hs.scale hq
  rw [scale_pair] at hh
  let b := w-r
  have hb : q*r < b := by
    have := Nat.le_mul_of_pos_right (q*r) (Nat.factorial_pos x)
    unfold b w
    omega
  have he : b + r = w := Nat.sub_add_cancel (by unfold w; omega)
  have hm : q*w % b = q*r := by
    rw [← he,Nat.mul_add,mul_comm q b,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
  have hl' : b < q*w := by
    exact lt_of_le_of_lt (show b ≤ w by unfold b; omega)
      (lt_mul_of_one_lt_left (by omega) (show 1 < q by unfold q; omega))
  let u := stretch x (q*r) z
  have hf := h (q*w) b c (q*u) (by omega) hl' (by dsimp only; rw [hm]; exact hh)
  have hd : q ∣ b := (dvd_mul_right q u).trans (hf.symm ▸ Nat.gcd_dvd_right (q*w) b)
  have ht' : b = (x-r) + q*(r*x.factorial) := by
    rw [← mul_assoc]
    unfold b w
    omega
  rw [ht',Nat.dvd_add_left (dvd_mul_right q _)] at hd
  have := Nat.le_of_dvd (by omega : 0 < x-r) hd
  unfold q at this
  omega

def other (i : Fin 2) := i.rev

theorem change_large (i : Fin 2) (a b v : ℕ) :
    Function.update (pair i a b) i v = pair i v b := by
  funext j
  by_cases h : j = i <;> simp [h,pair]

theorem change_small (h : j ≠ i) (a b v : ℕ) :
    Function.update (pair i a b) j v = pair i a v := by
  funext k
  by_cases e : k = i
  · simp [e,pair,h.symm]
  have : k = j := by omega
  simp [this,pair,h]

theorem flip (i : Fin 2) (a b : ℕ) : pair i a b = pair (other i) b a := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

def Match (i : Fin 2) (t : Term 2) (f : ℕ → ℕ → ℕ) :=
  ∀ a b, 0 < b → b < a → t.value (pair i a b) = some (f a b)

def Idles (i j : Fin 2) (t : Term 2) :=
  ∀ a b, b < a → t.value (pair i a b) = some (pair i a b j)

def Divides (i j : Fin 2) (t : Term 2) :=
  j = i ∧ t.calls = 1 ∧ (∀ a b, 0 < b → t.value (pair i a b) = some (a%b)) ∧
    ∀ a, t.value (pair i a 0) = none

lemma cases_term (i : Fin 2) (t : Term 2) :
    (∀ a b, b < a → t.value (pair i a b) = some a) ∨
    (∀ a b, b < a → t.value (pair i a b) = some b) ∨
    Match i t (fun _ _ => 0) ∨ Divides i i t := by
  cases t with
  | reg j =>
    by_cases hj : j = i
    · exact .inl (fun _ _ _ => by simp [Term.value,pair,hj])
    exact .inr (.inl (fun _ _ _ => by simp [Term.value,pair,hj]))
  | rem j k =>
    by_cases hj : j = i <;> by_cases hk : k = i
    · exact .inr (.inr (.inl (fun a b _ h => by
        simp [Term.value,pair,hj,hk,show a ≠ 0 by omega])))
    · refine .inr (.inr (.inr ⟨rfl,rfl,?_,?_⟩))
      · intro a b hb
        simp [Term.value,pair,hj,hk,hb.ne']
      · intro a
        simp [Term.value,pair,hk]
    · exact .inr (.inl (fun a b h => by
        simp [Term.value,pair,hj,hk,show a ≠ 0 by omega,Nat.mod_eq_of_lt h]))
    exact .inr (.inr (.inl (fun a b hb _ => by simp [Term.value,pair,hj,hk,hb.ne'])))

variable {cs : List (Cmd 2 ι)} {t : Term 2}

lemma after_assign (h : Sound P l (pair i)) (hl : P l = .cmds cs)
    (hc : Cmd.assign j t l' ∈ cs) {F : ℕ → ℕ → Fin 2 → ℕ}
    (he : ∀ a b, 0 < b → b < a → ∃ v, t.value (pair i a b) = some v ∧
      Function.update (pair i a b) j v = F a b) : Sound P l' F := by
  intro a b c z hb ha hr
  obtain ⟨v,hv,he⟩ := he a b hb ha
  rw [← he] at hr
  exact h _ _ _ _ hb ha (halts_cons P (.assign hl hc hv) hr)

/-- On a converging computation at a strict positive pair, a legal
assignment either preserves the pair or overwrites the larger slot
with its remainder. In either case the command acts uniformly. -/
theorem forced {v : ℕ} (h : Sound P l (pair i)) (hl : P l = .cmds cs)
    (hc : Cmd.assign j t l' ∈ cs) (hb : 0 < b) (ha : b < a)
    (hv : t.value (pair i a b) = some v)
    (hr : Halts P (l',Function.update (pair i a b) j v) c z) :
    Idles i j t ∨ Divides i j t := by
  rcases cases_term i t with ht|ht|ht|ht
  · by_cases e : j = i
    · exact .inl (fun x y hxy => by simp [ht x y hxy,pair,e])
    obtain rfl := Option.some.inj ((ht a b ha).symm.trans hv)
    rw [change_small e] at hr
    exfalso
    apply forget_small (F:=fun x => pair i x x) _ (fun x => scale_pair i 2 x x) (hb.trans ha) hr
    exact after_assign h hl hc (fun x y _ hxy => ⟨x,ht x y hxy,change_small e ..⟩)
  · by_cases e : j = i
    swap
    · exact .inl (fun x y hxy => by simp [ht x y hxy,pair,e])
    subst j
    obtain rfl := Option.some.inj ((ht a b ha).symm.trans hv)
    rw [change_large] at hr
    exfalso
    apply forget_large (F:=fun y => pair i y y) _ (fun y => scale_pair i 2 y y) hb hr
    exact after_assign h hl hc (fun x y _ hxy => ⟨y,ht x y hxy,change_large ..⟩)
  · obtain rfl := Option.some.inj ((ht a b hb ha).symm.trans hv)
    exfalso
    by_cases e : j = i
    · subst j
      rw [change_large] at hr
      apply forget_large (F:=fun y => pair i 0 y) _ (fun y => by simp [scale_pair]) hb hr
      exact after_assign h hl hc (fun x y hy hxy => ⟨0,ht x y hy hxy, change_large ..⟩)
    rw [change_small e] at hr
    apply forget_small (F:=fun x => pair i x 0) _ (fun x => by simp [scale_pair]) (hb.trans ha) hr
    exact after_assign h hl hc (fun x y hy hxy => ⟨0,ht x y hy hxy,change_small e ..⟩)
  · by_cases e : j = i
    · subst j; exact .inr ht
    obtain rfl := Option.some.inj ((ht.2.2.1 a b hb).symm.trans hv)
    rw [change_small e] at hr
    exfalso
    apply discard _ hr ((Nat.mod_lt _ hb).trans ha)
    exact after_assign h hl hc (fun x y hy _ => ⟨x%y,ht.2.2.1 x y hy,change_small e ..⟩)

lemma cannot_halt (h : Sound P l (pair i)) (hl : P l = .halt t) : False := by
  suffices hz : ∃ x, t.value (pair i 5 3) = some x ∧ x ≠ Nat.gcd 5 3 by
    obtain ⟨x,hx,he⟩ := hz
    exact he (h 5 3 _ x (by decide) (by decide) (Run.halt hl hx).halts)
  rcases cases_term i t with ht|ht|ht|ht
  · exact ⟨5,ht _ _ (by decide),by decide⟩
  · exact ⟨3,ht _ _ (by decide),by decide⟩
  · exact ⟨0,ht _ _ (by decide) (by decide),by decide⟩
  · exact ⟨5%3,ht.2.2.1 _ _ (by decide),by decide⟩

lemma Idles.update (h : Idles i j t) (ha : b < a) {v : ℕ}
    (hv : t.value (pair i a b) = some v) :
    Function.update (pair i a b) j v = pair i a b := by
  rw [Option.some.inj (hv.symm.trans (h _ _ ha)),Function.update_eq_self]

lemma Idles.next (h : Idles i j t) (hs : Sound P l (pair i))
    (hl : P l = .cmds cs) (hc : Cmd.assign j t l' ∈ cs) : Sound P l' (pair i) :=
  after_assign hs hl hc (fun x y _ hxy => ⟨_,h x y hxy,Function.update_eq_self ..⟩)

lemma Divides.update (h : Divides i j t) (hb : 0 < b) {v : ℕ}
    (hv : t.value (pair i a b) = some v) :
    Function.update (pair i a b) j v = pair (other i) b (a%b) := by
  rw [h.1,Option.some.inj (hv.symm.trans (h.2.2.1 _ _ hb)),change_large,flip]

lemma Divides.step (h : Divides i j t) (hl : P l = .cmds cs) (hc : Cmd.assign j t l' ∈ cs)
    (hb : 0 < b) (ha : a < b) :
    Step P (l,pair i (a+b) b) t.calls (l',pair (other i) b a) := by
  have hv := h.2.2.1 (a+b) b hb
  have hr := h.update hb hv
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt ha] at hr hv
  rw [← hr]
  exact .assign hl hc hv

lemma Divides.next (h : Divides i j t) (hs : Sound P l (pair i))
    (hl : P l = .cmds cs) (hc : Cmd.assign j t l' ∈ cs) : Sound P l' (pair (other i)) := by
  intro x y c z hy hx hr
  have ht := hs (y+x) x _ z (by omega) (by omega)
    (halts_cons P (h.step hl hc (by omega) hx) hr)
  rw [Nat.gcd_add_self_left,Nat.gcd_comm] at ht
  exact ht

variable {p : Test 2} {l'' : ι}

lemma test_eq (p : Test 2) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    p.value (pair i a b) = p.value (pair i x y) := by
  cases p with
  | ff | tt => rfl
  | eq0 j =>
    by_cases he : j = i <;> simp [Test.value,pair,he,ha.ne',hb.ne',hx.ne',hy.ne']

lemma test_next (hs : Sound P l (pair i)) (hl : P l = .cmds cs)
    (hc : Cmd.branch p l' l'' ∈ cs) (ha : 0 < a) (hb : 0 < b) :
    Sound P (cond (p.value (pair i a b)) l' l'') (pair i) := by
  intro x y c z hy hx hr
  rw [test_eq p ha hb (hy.trans hx) hy] at hr
  exact hs _ _ _ _ hy hx (halts_cons P (.branch hl hc) hr)

lemma checks (p : Test 2) : p.checks ≤ 1 := by cases p <;> simp [Test.checks]

lemma count_checks {s : ι × (Fin 2 → ℕ)} (hr : Run P s n c d z) : d ≤ n := by
  induction hr with
  | halt => exact le_rfl
  | assign _ _ _ _ ih => omega
  | @branch _ _ _ p _ _ _ _ _ _ _ _ _ ih => have := checks p; omega

/-- Every successful run on a strict pair needs at least one nonhalting
remainder assignment per ordinary Euclidean division. -/
theorem assignments {s : ι × (Fin 2 → ℕ)}
    (hr : Run P s n c d z) (he : s.2 = pair i a b)
    (hs : Sound P s.1 (pair i)) (hb : 0 < b) (ha : b < a) :
    divisions a b ≤ c ∧ divisions a b + d ≤ n := by
  induction hr generalizing a b i with
  | halt hl => exact (cannot_halt hs hl).elim
  | @assign l u cs j t l' v n c d z hl hc hv hr ih =>
    change u = _ at he
    subst u
    rcases forced hs hl hc hb ha hv hr.halts with h|h
    · have := ih (h.update ha hv) (h.next hs hl hc) hb ha
      omega
    rw [divisions_step a hb.ne',h.2.1]
    rcases (a%b).eq_zero_or_pos with h₀|hp
    · rw [h₀,divisions_zero]
      have ht := count_checks hr
      omega
    have := ih (h.update hb hv) (h.next hs hl hc) hp (Nat.mod_lt _ hb)
    omega
  | @branch l u cs p l' l'' n c d z hl hc hr ih =>
    change u = _ at he
    subst u
    have ht := ih rfl (test_next hs hl hc (hb.trans ha) hb) hb ha
    have := checks p
    omega

lemma initial (a b : ℕ) : TailProgram.inputs 2 a b = pair 0 a b := by
  funext i
  fin_cases i <;> rfl

/-- Two registers cannot save any remainder calls on any ordered
strict input. The program need only be partially correct. -/
theorem lower (Q : Program 2)
    (h : ∀ x y k w, 0 < y → y < x →
      Q.Returns (TailProgram.inputs 2 x y) k w → w = Nat.gcd x y)
    (hb : 0 < b) (ha : b < a) (hr : Q.Returns (TailProgram.inputs 2 a b) c z) :
    divisions a b ≤ c := by
  obtain ⟨_,_,hr⟩ := Halts.run hr
  have hs : Sound Q.line 0 (pair 0) := by
    intro x y k w hy hx ht
    exact h x y k w hy hx (by rw [initial]; exact ht)
  exact (assignments hr (initial a b) hs hb ha).1

end ShortGCD.TwoRegisters
