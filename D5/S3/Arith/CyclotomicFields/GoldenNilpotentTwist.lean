/- GID: D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenNilpotentTwist
   mirror-E: none(waiver:finite-nilpotent-twist-arithmetic)
   anchors: []
   utility: none
   digest: Exact finite anti-diagonal pairing, annihilator orthogonality, nilpotent substitution, and clipped Smith layer arithmetic. -/
import D5.S3.Arith.CyclotomicFields.GoldenEisensteinTower
import Mathlib.Tactic

open Finset
namespace D5.S3.Arith.CyclotomicFields.GoldenNilpotentTwist

def reversePair {R : Type*} [Semiring R] {r : ℕ} (x y : Fin r → R) : R :=
  ∑ i, x i * y i.rev

theorem pairing_coordinate {R : Type*} [Semiring R] {r : ℕ}
    (x : Fin r → R) (j : Fin r) :
    reversePair x (fun i => if i=j.rev then 1 else 0)=x j := by
  simp [reversePair, Fin.rev_inj, mul_ite]

theorem pairing_separates {R : Type*} [Semiring R] {r : ℕ}
    (x : Fin r → R) (h : ∀ y, reversePair x y=0) : x=0 := by
  funext j
  simpa using (pairing_coordinate x j).symm.trans (h (fun i=>if i=j.rev then 1 else 0))

theorem annihilator_orthogonal {R S : Type*} [CommRing R] [AddCommGroup S]
    (pair : R → R → S)
    (hz : ∀ y, pair 0 y=0)
    (ha : ∀ a x y, pair (a*x) y=pair x (a*y))
    (hsep : ∀ z, (∀ y, pair z y=0) → z=0)
    (I : Ideal R) (x : R) :
    (∀ a ∈ I, a*x=0) ↔ (∀ a ∈ I, pair x a=0) := by
  constructor
  · intro h a hI
    have hh := ha a x 1
    rw [h a hI, hz, mul_one] at hh
    exact hh.symm
  · intro h a hI
    apply hsep (a*x)
    intro y
    rw [ha]
    exact h (a*y) (I.mul_mem_right y hI)

theorem nilpotent_shift {R : Type*} [CommSemiring R] (a s : R) (k r : ℕ)
    (_hk : 0<k) (hr : 0<r) (ha : a^k=0) (hs : s^r=0) :
    (a+s)^(k+r-1)=0 := by
  rw [add_pow]
  apply Finset.sum_eq_zero
  intro j hj
  have hjle : j≤k+r-1 := by simpa using (Finset.mem_range.mp hj)
  by_cases h : k≤j
  · have hj' : j=k+(j-k) := by omega
    have hz : a^j=0 := by rw [hj',pow_add,ha,zero_mul]
    rw [hz,zero_mul,zero_mul]
  · have hsr : r≤k+r-1-j := by omega
    have hh : k+r-1-j=r+(k+r-1-j-r) := by omega
    have hz : s^(k+r-1-j)=0 := by rw [hh,pow_add,hs,zero_mul]
    rw [hz,mul_zero,zero_mul]

theorem clipped_scalar (e k b : ℕ) (he : 0<e) (hb : 0<b) :
    0<k → min (k*e) (min 1 b)=1 := by
  intro hk
  have hm : 1≤k*e := by have hp := Nat.mul_pos hk he; omega
  rw [min_eq_left (by omega : 1≤b), min_eq_right hm]

theorem jordan_saturation (e r b : ℕ) (h : e≤b) :
    min (1*e) (min r b)=min r e := by
  simp only [one_mul]
  by_cases hr : r≤e
  · rw [min_eq_left (hr.trans h),min_eq_right hr,min_eq_left hr]
  · have hr' : e≤r := by omega
    rw [min_eq_right hr',min_eq_left (le_min hr' h)]

theorem clipped_balanced_layer (e k r b j : ℕ) (he : 0<e)
    (m : ℕ) (_hm : m=min (k*e) (min r b)) :
    min e (m-j*e)=
      if j<m/e then e else if j=m/e then m%e else 0 := by
  have hdecomp : m=e*(m/e)+m%e := (Nat.div_add_mod m e).symm
  conv_lhs => rw [hdecomp]
  exact GoldenEisensteinTower.balanced_layer e (m/e) (m%e) j (Nat.mod_lt _ he)

end D5.S3.Arith.CyclotomicFields.GoldenNilpotentTwist
