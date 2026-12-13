module

public import ShortGCD.Packed.Opening
public import ShortGCD.Packed.Design

@[expose] public section

/-! # Descent from a fixed packet of small multiples -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

open Acceleration.Packet

variable {M : Device} {A : Archive} {L : Menu} {p : Schedule}
    {ℓ C k P N d r : ℕ}

def preparation (C : ℕ) (L : Menu) (p : Schedule) :=
  Printing.openingCost C (160*p.W) (installCount L)

theorem Setup.start (h : Setup M A L p) (G : Printing.Ready ℓ C)
    (q : Pair) (hx : q.x ≤ 2^p.N) (hr : q.x ≤ 2^r*q.gcd) :
    ∃ t, t*p.d ≤ preparation C L p*p.d + blockFactor*(r+p.W) ∧
      Route (Printing.packet ℓ q) t {↑q.gcd} := by
  rcases G.install q (160*p.W) (installCount L) (installed M A L p)
      h.install_count (fun _ _ hz => h.install_form hz) with he|⟨u,he,hx',hv⟩
  · exact ⟨_,Nat.le_add_right ..,he⟩
  have hk := h.kit.main.pos
  have hp := u.pos
  have h₀ := h.atScale (by positivity : 0 < (p.k:ℝ)*u.x)
  have ht : u.x ≤ 2^r*u.gcd := he.symm ▸ hx'.trans hr
  obtain ⟨t,ht,hu⟩ := h₀.descent u.pos u.lt (hx'.trans hx) rfl ht
  rw [←he]
  exact ⟨_,(add_mul ..).le.trans (Nat.add_le_add_left ht _),hv.trans hu⟩

def openingFactor (C : ℕ) := (2^86+9)*(4*(C*161)+3)

theorem preparation_bound (hp : 0 < P) (hw : p.W = P^64) (hL : #L.items ≤ 4*P^32) :
    preparation C L p ≤ openingFactor C * P^96 := by
  have h₁ : installCount L+1 ≤ (2^86+9)*P^32 := by
    have h := Nat.one_le_pow 32 P hp
    unfold installCount
    omega
  have h₂ : 4*(C*(160*p.W+1))+3 ≤ (4*(C*161)+3)*P^64 := by
    have h := Nat.one_le_pow 64 P hp
    rw [hw]
    calc
      _ ≤ 4*(C*(161*P^64))+3*P^64 := by gcongr <;> omega
      _ = _ := by ring
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by unfold openingFactor; ring)

/-- A fixed rate that can be used throughout the recursion on smaller inputs. -/
def Available (P d : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → N ≤ 2^(P^4) →
    ∃ (M : Device) (L : Menu) (p : Schedule), Setup M blank L p ∧
      p.N = N ∧ p.W = P^64 ∧ p.d = d ∧ #L.items ≤ 4*P^32

def FromPacket (ℓ C : ℕ) :=
  ∀ d P N : ℕ, 2^40 ≤ d → d ≤ P → Available P d → 0 < N → N ≤ 2^(P^4) →
    ∀ (q : Pair) (r : ℕ), q.x ≤ 2^N → q.x ≤ 2^r*q.gcd →
      ∃ t, t*d ≤ C*(P^97+r) ∧ Route (Printing.packet ℓ q) t {↑q.gcd}

private lemma combine_cost {x y c W : ℕ}
    (hp : 0 < P) (h : x ≤ c*P^96) (hd : d ≤ P) (hw : W = P^64) :
    x*d + y*(r+W) ≤ (c+y)*(P^97+r) := by
  have h₁ := Nat.mul_le_mul h hd
  rw [mul_assoc,←pow_succ] at h₁
  have h₂ : W ≤ P^97 := hw.trans_le (Nat.pow_le_pow_right hp (by decide))
  rw [add_mul]
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
    (Nat.mul_le_mul_left _ (by omega))

theorem fixed_packet : ∃ ℓ C, 65 ≤ ℓ ∧ FromPacket ℓ C := by
  obtain ⟨ℓ,C,hℓ,G⟩ := Printing.ready
  refine ⟨ℓ,openingFactor C+blockFactor,hℓ,fun d P N hd₀ hd' ha hn hn' q r hx hr => ?_⟩
  obtain ⟨M,L,p,h,he,hw,hd,hL⟩ := ha N hn hn'
  obtain ⟨t,ht,hu⟩ := h.start G q (by rwa [he]) hr
  have hp₀ : 0 < P := by omega
  rw [hd] at ht
  exact ⟨t,ht.trans (combine_cost hp₀ (preparation_bound hp₀ hw hL)
    hd' hw),hu⟩

end ShortGCD.Packed
