module

public import ShortGCD.Streaming.Collision
public import ShortGCD.Streaming

@[expose] public section

/-! # Computations up to the request for the last input

A prefix ends just as the reader requests one more symbol. Its cost
counts remainders only. We impose no restriction on what one could
do after this point with the retained state and the last input.
-/

namespace ShortGCD.Streaming.Lower

open Primitive (Store)

variable {m k : ℕ} {ι : Type}

/-- Stop at the first read after consuming xs. The read itself has
not yet executed. -/
inductive Front (P : ι → Instruction k ι) :
    ι → Store k → List ℕ → ℕ → ι → Store k → Prop
  | ready {l s i r l'} (hl : P l = .read i r l') : Front P l s [] 0 l s
  | read {l s xs n j v i r l' a} (hl : P l = .read i r l')
      (tail : Front P l' (Function.update s r (some a)) xs n j v) :
      Front P l s (a :: xs) n j v
  | branch {l s xs n j v i yes no z} (hl : P l = .branch i yes no) (hi : s i = some z)
      (tail : Front P (if z = 0 then yes else no) s xs n j v) :
      Front P l s xs n j v
  | rem {l s xs n j v r i b l' a z} (hl : P l = .rem r i b l') (hi : s i = some a)
      (hb : s b = some z) (hz : z ≠ 0)
      (tail : Front P l' (Function.update s r (some (a % z))) xs n j v) :
      Front P l s xs (n+1) j v

variable {n : ℕ} {P : ι → Instruction k ι} {l j : ι} {s v : Store k} {xs : List ℕ}
variable {x y : Point m} {f : Point m → ℕ} {X : Point m → Store k}

lemma Term.weaken {t} (h : Term n f) (hn : n ≤ t) : Term t f := by
  induction hn with
  | refl => exact h
  | step _ ih => exact .keep ih

lemma SameTests.weaken {t} (h : SameTests n x y) (ht : t ≤ n) : SameTests t x y :=
  fun _ hf => h _ (hf.weaken ht)

/-- The undefined slots are fixed. Every defined slot represents one term. -/
def Tracked (n : ℕ) (X : Point m → Store k) :=
  ∀ i, (∀ x, X x i = none) ∨ ∃ f, Term n f ∧ ∀ x, X x i = some (f x)

lemma Tracked.get {i a} (h : Tracked n X) (hi : X x i = some a) :
    ∃ f, Term n f ∧ (∀ y, X y i = some (f y)) ∧ f x = a := by
  rcases h i with hu|⟨f,hf,hv⟩
  · simp [hu] at hi
  · exact ⟨f,hf,hv,Option.some.inj ((hv x).symm.trans hi)⟩

lemma Tracked.put {t : ℕ} (h : Tracked n X) (hn : n ≤ t) (i : Fin k) (hf : Term t f) :
    Tracked t (fun x => Function.update (X x) i (some (f x))) := by
  intro j
  by_cases hj : j = i
  · subst j
    exact .inr ⟨f,hf,fun _ => Function.update_self ..⟩
  · simp only [Function.update_of_ne hj]
    exact (h j).imp_right fun ⟨g,hg,he⟩ => ⟨g,hg.weaken hn,he⟩

theorem Tracked.values (h : Tracked n X) :
    ∃ F : Fin k → Point m → ℕ, (∀ j, Term n (F j)) ∧
      ∀ j x y, F j x = F j y → X x j = X y j := by
  have aux (i : Fin k) : ∃ f, Term n f ∧ ∀ x y, f x = f y → X x i = X y i := by
    rcases h i with hu|⟨f,hf,hv⟩
    · exact ⟨_,Term.zero.weaken (Nat.zero_le n),by simp [hu]⟩
    · exact ⟨f,hf,fun x y he => by rw [hv,hv,he]⟩
  choose F hf hF using aux
  exact ⟨F,hf,hF⟩

def data (fs : List (Point m → ℕ)) (x : Point m) := fs.map (fun f => f x)

theorem Front.symbolic {r : ℕ} {fs : List (Point m → ℕ)}
    (h : Front P l s xs n j v) (ht : Tracked r X) (hs : X x = s)
    (hf : ∀ f ∈ fs, Term 0 f) (hd : data fs x = xs) :
    ∃ Y, Tracked (r+n) Y ∧ Y x = v ∧
      ∀ y, SameTests (r+n) x y → Front P l (X y) (data fs y) n j (Y y) := by
  induction h generalizing X r fs with
  | ready hl =>
    cases fs with
    | nil => exact ⟨_,ht,hs,fun _ _ => .ready hl⟩
    | cons => simp [data] at hd
  | @read l s xs n j v i r' l' a hl tail ih =>
    cases fs with
    | nil => simp [data] at hd
    | cons f fs =>
      simp only [data,List.map_cons,List.cons.injEq] at hd
      have hf' := (hf f (by simp)).weaken (Nat.zero_le r)
      obtain ⟨Y,hY,hy,hr⟩ := ih (ht.put le_rfl r' hf')
        (by rw [hs,hd.1]) (fun g hg => hf g (List.mem_cons_of_mem _ hg)) hd.2
      exact ⟨_,hY,hy,fun _ he => .read hl (hr _ he)⟩
  | @branch l s xs n j v i yes no z hl hi tail ih =>
    obtain ⟨f,h₁,h₂,h₃⟩ := ht.get (x:=x) (i:=i) (a:=z) (by rw [hs,hi])
    obtain ⟨Y,hY,hy,hr⟩ := ih ht hs hf hd
    refine ⟨_,hY,hy,fun y he => .branch hl (h₂ y) ?_⟩
    have h₀ := he f (h₁.weaken (Nat.le_add_right r n))
    rw [h₃] at h₀
    simpa only [h₀] using hr y he
  | @rem l s xs n j v r' i b l' a z hl hi hb hz tail ih =>
    obtain ⟨f,h₁,h₂,h₃⟩ := ht.get (x:=x) (i:=i) (a:=a) (by rw [hs,hi])
    obtain ⟨g,h₄,h₅,h₆⟩ := ht.get (x:=x) (i:=b) (a:=z) (by rw [hs,hb])
    rw [show r+(n+1) = r+1+n by omega]
    obtain ⟨Y,hY,hy,hr⟩ := ih (ht.put (Nat.le_succ _) r' (.rem h₁ h₄))
      (by rw [hs,h₃,h₆]) hf hd
    refine ⟨_,hY,hy,fun y he => .rem hl (h₂ y) (h₅ y) ?_ (hr y he)⟩
    exact mt (he g (h₄.weaken (by omega))).mpr (h₆ ▸ hz)

/-- Only register 0 is defined initially. -/
def blank (a : ℕ) : Store k := fun i => if i.val = 0 then some a else none

def rest (x : Point (k+1)) := List.ofFn (fun j : Fin k => x j.succ)

lemma init_tracked (m : ℕ) :
    Tracked 0 (fun x : Point (m+1) => blank (k:=k) (x 0)) := by
  intro i
  by_cases h : i.val = 0
  · exact .inr ⟨_,Term.input 0,fun _ => by simp [blank,h]⟩
  · exact .inl fun _ => by simp [blank,h]

theorem Front.tracked {x : Point (m+1)}
    (h : Front P l (blank (x 0)) (rest x) n j v) :
    ∃ Y, Tracked n Y ∧ Y x = v ∧
      ∀ y, SameTests n x y → Front P l (blank (y 0)) (rest y) n j (Y y) := by
  let fs := List.ofFn (fun j : Fin m => fun w : Point (m+1) => w j.succ)
  have hf : ∀ f ∈ fs, Term 0 f := by
    intro f h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact .input _
  have hd (w : Point (m+1)) : data fs w = rest w := by
    simp [data,fs,rest,Function.comp_def]
  obtain ⟨Y,ht,hv,hy⟩ := h.symbolic (init_tracked m) rfl hf (hd x)
  rw [Nat.zero_add] at ht hy
  exact ⟨Y,ht,hv,fun y hn => by rw [← hd]; exact hy y hn⟩

theorem Front.represent {x : Point (k+1)}
    (h : Front P l (blank (x 0)) (rest x) n j v) :
    ∃ F : Fin k → Point (k+1) → ℕ, (∀ i, Term n (F i)) ∧
      ∀ y, SameTests n x y → (∀ i, F i x = F i y) →
        Front P l (blank (y 0)) (rest y) n j v := by
  obtain ⟨Y,ht,hv,hy⟩ := h.tracked
  obtain ⟨F,hF,he⟩ := ht.values
  refine ⟨F,hF,fun y hn hi => ?_⟩
  rw [← hv,show Y x = Y y from funext fun i => he i x y (hi i)]
  exact hy y hn

/-- One fixed prefix of k+1 positive values defeats any k-register
processor using at most n remainders before asking for the next input.
The two identical retained states require different answers for the
same next input d, even with arbitrary computation after that read. -/
theorem obstruction (k n : ℕ) :
    ∃ (x : Point (k+1)) (d : ℕ),
      (∀ i, 0 < x i ∧ x i ≤ cap (k+1) n) ∧ 0 < d ∧ d ≤ cap (k+1) n ∧
      ∀ (ι : Type) (P : ι → Instruction k ι) (l j : ι) (v : Store k) c, c ≤ n →
        Front P l (blank (x 0)) (rest x) c j v →
        ∃ y : Point (k+1), (∀ i, 0 < y i ∧ y i ≤ cap (k+1) n) ∧
          Front P l (blank (y 0)) (rest y) c j v ∧ answer x d ≠ answer y d := by
  obtain ⟨x,d,hx,hd,hd',h⟩ := incompressible (Nat.lt_succ_self k) n
  refine ⟨x,d,hx,hd,hd',?_⟩
  intro ι P l j v c hc hf
  obtain ⟨F,hF,he⟩ := hf.represent
  obtain ⟨y,hy,hs,hv,ha⟩ := h F (fun i => (hF i).weaken hc)
  exact ⟨y,hy,he y (hs.weaken hc) hv,ha⟩

lemma Front.at_read (h : Front P l s xs n j v) : ∃ i r l', P j = .read i r l' := by
  induction h with
  | ready hl => exact ⟨_,_,_,hl⟩
  | read _ _ ih | branch _ _ _ ih | rem _ _ _ _ _ ih => exact ih

/-- The last read must overwrite one of the retained values. If the
prefix has at least as many entries as there are slots, a collision
can therefore be forced just after that read. -/
theorem overwrite (hk : k ≤ m) (n : ℕ) :
    ∃ (x : Point (m+1)) (d : ℕ),
      (∀ i, 0 < x i ∧ x i ≤ cap (m+1) n) ∧ 0 < d ∧ d ≤ cap (m+1) n ∧
      ∀ (ι : Type) (P : ι → Instruction (k+1) ι) (l j : ι) (v : Store (k+1)) c, c ≤ n →
        Front P l (blank (x 0)) (rest x) c j v →
        ∃ (y : Point (m+1)) (v' : Store (k+1)) (i r : Fin (k+1)) (l' : ι),
          (∀ u, 0 < y u ∧ y u ≤ cap (m+1) n) ∧
          Front P l (blank (y 0)) (rest y) c j v' ∧ P j = .read i r l' ∧
          (∀ z, Function.update v r (some z) = Function.update v' r (some z)) ∧
          answer x d ≠ answer y d := by
  obtain ⟨x,d,hx,hd,hd',h⟩ := incompressible (Nat.lt_succ_of_le hk) n
  refine ⟨x,d,hx,hd,hd',?_⟩
  intro ι P l j v c hc hf
  obtain ⟨i,r,l',hr⟩ := hf.at_read
  obtain ⟨Y,hY,hy,he⟩ := hf.tracked
  obtain ⟨F,hF,hv⟩ := hY.values
  obtain ⟨y,hb,hs,hf',ha⟩ :=
    h (fun u => F (r.succAbove u)) (fun u => (hF _).weaken hc)
  refine ⟨y,Y y,i,r,l',hb,he y (hs.weaken hc),hr,?_,ha⟩
  intro z
  funext u
  by_cases hu : u = r
  · subst u
    simp
  rw [Function.update_of_ne hu, Function.update_of_ne hu, ← hy]
  obtain ⟨w,rfl⟩ := Fin.exists_succAbove_eq hu
  exact hv _ x y (hf' w)

end ShortGCD.Streaming.Lower
