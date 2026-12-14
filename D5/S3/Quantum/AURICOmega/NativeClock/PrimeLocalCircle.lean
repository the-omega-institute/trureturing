/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PrimeLocalCircle
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational circle coordinates and prescribed moments reduce at inert primes. -/

import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic

/-!
The first-coordinate circle polynomial vanishes after reducing any primitive aperture.

The moment formula is integral at the prime through the obstruction degree.

[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901).
[Author's proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section

open Polynomial Polynomial.Chebyshev

namespace NativeCircleResiduePolynomial

private theorem U_times_difference {R : Type*} [CommRing R] (x z w : R)
    (hadd : z+w = 2*x) (hmul : z*w = 1) (n : ℕ) :
    (U R n).eval x * (z-w) = z^(n+1)-w^(n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    norm_num [U_one]
    rw [← hadd]
    ring
  | more n ih₀ ih₁ =>
    have hz : w*z^(n+2) = z^(n+1) := by
      rw [pow_succ', ← mul_assoc, mul_comm w z, hmul, one_mul]
    have hw : z*w^(n+2) = w^(n+1) := by
      rw [pow_succ', ← mul_assoc, hmul, one_mul]
    have recurrence : (U R (↑(n+2) : ℤ)).eval x =
        2*x*(U R (↑(n+1) : ℤ)).eval x - (U R (n : ℤ)).eval x := by
      rw [show ((n+2 : ℕ) : ℤ) = (n : ℤ)+2 by omega,
        show ((n+1 : ℕ) : ℤ) = (n : ℤ)+1 by omega, U_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [recurrence, sub_mul, mul_assoc, ih₀, ih₁, ← hadd]
    rw [show n+2+1 = n+3 by omega, show n+1+1 = n+2 by omega]
    rw [show z^(n+3) = z ^ (n+2)*z by rw [pow_succ],
        show w^(n+3) = w ^ (n+2)*w by rw [pow_succ]]
    linear_combination hz - hw

/-- A reciprocal pair of the same m-th power annihilates the degree m+1
Chebyshev polynomial on its real coordinate. -/
private theorem vanishes_of_reciprocal_pair {R : Type*} [CommRing R] (x z w : R) (n : ℕ)
    (hadd : z+w = 2*x) (hmul : z*w = 1) (he : z^(n+1) = w^(n+1))
    (hfour : IsUnit (4 : R)) :
    (x^2-1) * (U R n).eval x = 0 := by
  have hm := U_times_difference x z w hadd hmul n
  rw [he, sub_self] at hm
  have hs : (z-w)^2 = (4 : R)*(x^2-1) := by
    linear_combination (z+w+2*x)*hadd - 4*hmul
  have h0 : (4 : R) * ((x^2-1) * (U R n).eval x) = 0 := by
    rw [← mul_assoc, ← hs, pow_two, mul_assoc, mul_comm (z-w) ((U R n).eval x), hm, mul_zero]
  exact hfour.mul_left_cancel (h0.trans (mul_zero _).symm)


end NativeCircleResiduePolynomial

open Polynomial Polynomial.Chebyshev

namespace NativeCircleInertResidue

private abbrev Gaussian (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

/-- Every rational-circle residue at an inert prime lies on the degree
(p+3)/2 Chebyshev obstruction polynomial. -/
private theorem circle_residue_vanishing (p : ℕ) (hp : p.Prime) (hinert : p % 4 = 3)
    (r s : ZMod p) (hcircle : r^2+s^2 = 1) :
    (r^2-1)*(U (ZMod p) (↑((p-1)/2) : ℤ)).eval r = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let C : ZMod p →+* Gaussian p := algebraMap _ _
  let i : Gaussian p := QuadraticAlgebra.omega
  let z := C r + C s * i
  let w := C r - C s * i
  have hi : i^2 = -1 := by
    dsimp only [i]
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    simp
  have hinj : Function.Injective C := QuadraticAlgebra.C_injective
  have hpzero : (p : Gaussian p) = 0 := by
    rw [← map_natCast C, ZMod.natCast_self, map_zero]
  have hi4 : i^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, hi]; norm_num
  have hi3 : i^3 = -i := by rw [show 3 = 2+1 by decide, pow_succ, hi]; ring
  have hip : i^p = -i := by
    calc
      _ = i^(4*(p/4)+3) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_mul, hi4, one_pow, one_mul, hi3]
  have hC (x : ZMod p) : (C x)^p = C x := by
    rw [← map_pow, ZMod.pow_card]
  have hzw : z*w = 1 := by
    have hc := congrArg C hcircle
    simp only [map_add, map_pow, map_one] at hc
    dsimp only [z,w]
    linear_combination hc - (C s)^2*hi
  have hz : z^p = w := by
    dsimp only [z,w]
    rw [add_pow_prime_eq hp, hpzero]
    simp only [zero_mul, add_zero, mul_pow, hC, hip]
    ring
  have hz1 : z^(p+1) = 1 := by rw [pow_succ', hz, hzw]
  let m := (p-1)/2+1
  have hm : m+m = p+1 := by dsimp [m]; omega
  have hsq : z^m * z^m = 1 := by rw [← pow_add, hm, hz1]
  have hunit : z^m * w^m = 1 := by rw [← mul_pow, hzw, one_pow]
  have hpairs : z^m = w^m := by
    calc
      z^m = z^m * (z^m * w^m) := by rw [hunit, mul_one]
      _ = w^m := by rw [← mul_assoc, hsq, one_mul]
  have hfour0 : (4 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 4 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < (4:ℕ)) hdiv
    have hp4 : p = 3 := by omega
    rw [hp4] at hdiv
    norm_num at hdiv
  have hfour : IsUnit (4 : Gaussian p) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hfour0).map C
  have he := NativeCircleResiduePolynomial.vanishes_of_reciprocal_pair (C r) z w ((p-1)/2)
    (by dsimp only [z,w]; ring) hzw hpairs hfour
  apply hinj
  rw [map_zero, map_mul, map_sub, map_pow, map_one, ← Polynomial.eval₂_hom,
    ← Polynomial.eval_map, Polynomial.Chebyshev.map_U]
  exact he


end NativeCircleInertResidue

open Polynomial Polynomial.Chebyshev

namespace PrimeLocalCircle

private theorem sum_sq_eq_zero (p : ℕ) [Fact p.Prime] (hinert : p % 4 = 3)
    {a b : ZMod p} (h : a^2+b^2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp only [hb, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at h
    exact ⟨by simpa [pow_two] using h,hb⟩
  · exfalso
    have hnot : ¬IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card p]
      simp [hinert]
    apply hnot
    refine ⟨a/b, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hb)]
    linear_combination -h

/-- A reduced aperture has an invertible circle denominator at every inert
prime. Its first coordinate is a root of the obstruction polynomial. -/
theorem inert_reduced_aperture (p : ℕ) [Fact p.Prime] (a b : ℕ) (hinert : p % 4 = 3)
    (coprime : Nat.Coprime a b) :
    let x : ZMod p := ((b : ZMod p)^2-(a : ZMod p)^2) / ((b : ZMod p)^2+(a : ZMod p)^2)
    (((b : ZMod p)^2+(a : ZMod p)^2) ≠ 0) ∧
      (x^2-1)*(U (ZMod p) (↑((p-1)/2) : ℤ)).eval x = 0 := by
  have hp : p.Prime := Fact.out
  dsimp only
  let D : ZMod p := (b : ZMod p)^2+(a : ZMod p)^2
  have hD : D ≠ 0 := by
    intro he
    obtain ⟨hz₁,hz₂⟩ := sum_sq_eq_zero p hinert he
    have ha := (ZMod.natCast_eq_zero_iff a p).mp hz₂
    have hb := (ZMod.natCast_eq_zero_iff b p).mp hz₁
    have h := Nat.dvd_gcd ha hb
    rw [coprime.gcd_eq_one] at h
    exact hp.ne_one (Nat.dvd_one.mp h)
  constructor
  · exact hD
  · change ((((b : ZMod p)^2-(a : ZMod p)^2)/D)^2-1)*
      (U (ZMod p) (↑((p-1)/2) : ℤ)).eval (((b : ZMod p)^2-(a : ZMod p)^2)/D) = 0
    apply NativeCircleInertResidue.circle_residue_vanishing p hp hinert
      _ ((2 : ZMod p)*(a : ZMod p)*(b : ZMod p)/D)
    field_simp
    dsimp only [D]
    ring


end PrimeLocalCircle

open Finset

namespace PrimeLocalCircle

/-- Rational numbers whose reduced denominator is prime to p. -/
def localRationals (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  zero_mem' := by simpa using hp.ne_one
  one_mem' := by simpa using hp.ne_one
  neg_mem' := by
    intro x hx
    simpa only [Set.mem_ofPred_eq, Rat.neg_den] using hx
  add_mem' := by
    intro x y hx hy h
    exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' := by
    intro x y hx hy h
    exact (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy

private theorem local_quotient (p : ℕ) (hp : p.Prime) (a : ℤ) (b : ℕ)
    (hb : ¬ p ∣ b) : (a : ℚ)/b ∈ localRationals p hp := by
  have hd := Rat.den_dvd a (b : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast] at hd
  change ¬ p ∣ ((a : ℚ)/b).den
  intro h
  exact hb (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr h).trans hd))

/-- The exact rational raw moment of the prescribed uniform interval. -/
def nativeTargetMoment (k : ℕ) : ℚ :=
  ∑ j ∈ range (k/2+1),
    (↑(k.choose (2*j) * 4^(k-2*j) * 7^j) : ℚ) / ↑(8^k*(2*j+1) : ℕ)

/-- Through the first possible inert obstruction degree all target moments
are integral at p, including the proposed obstruction moment itself. -/
theorem nativeTargetMoment_prime_local (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (k : ℕ) (hk : k ≤ (p+3)/2) :
    nativeTargetMoment k ∈ localRationals p hp := by
  unfold nativeTargetMoment
  apply sum_mem
  intro j hj
  have hj' := mem_range.mp hj
  have h8 : ¬ p ∣ 8 := by
    intro h
    have hle : p ≤ 8 := Nat.le_of_dvd (by decide) h
    have hp7 : p = 7 ∨ p = 8 := by omega
    rcases hp7 with he | he
    · rw [he] at h; norm_num at h
    · rw [he] at hp; exact (by decide : ¬Nat.Prime 8) hp
  have hden : ¬ p ∣ 8^k*(2*j+1) := by
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact h8 (hp.dvd_of_dvd_pow h)
    · have hsize : 2*j+1 < p := by omega
      exact (not_le_of_gt hsize) (Nat.le_of_dvd (by omega) h)
  simpa only [Int.cast_natCast] using local_quotient p hp (↑(k.choose (2*j) * 4^(k-2*j) * 7^j) : ℤ) _ hden


end PrimeLocalCircle

open PrimeLocalCircle

namespace PrimeLocalCircle

variable {p : ℕ} [Fact p.Prime]

/-- A prime-local rational reduces to its numerator divided by its denominator. -/
private def residue (q : localRationals p Fact.out) : ZMod p :=
  ((q : ℚ).num : ZMod p) / ((q : ℚ).den : ZMod p)

private theorem denominator_ne_zero (q : localRationals p Fact.out) :
    (((q : ℚ).den : ℕ) : ZMod p) ≠ 0 :=
  fun h => q.property ((ZMod.natCast_eq_zero_iff _ _).mp h)

private theorem residue_eq_frac (q : localRationals p Fact.out) (a : ℤ) (b : ℕ)
    (hb : ¬ p ∣ b) (h : (q : ℚ) = (a : ℚ)/b) :
    residue q = (a : ZMod p)/(b : ZMod p) := by
  have hbP : (b : ZMod p) ≠ 0 := fun h0 => hb ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hbN : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero p)
  have hqN : (q : ℚ).den ≠ 0 := (q : ℚ).den_nz
  have hqD : (((q : ℚ).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqN
  have hqB : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hbN
  have he : ((q : ℚ).num : ℚ) / ((q : ℚ).den : ℚ) = (a : ℚ)/(b : ℚ) := by
    rw [Rat.num_div_den, h]
  have hi : (q : ℚ).num * (b : ℤ) = a * ((q : ℚ).den : ℤ) := by
    exact_mod_cast (div_eq_div_iff hqD hqB).mp he
  unfold residue
  apply (div_eq_div_iff (denominator_ne_zero q) hbP).mpr
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hi

/-- Reduction modulo p as a ring homomorphism on all rationals integral at p. -/
def reduce : localRationals p Fact.out →+* ZMod p where
  toFun := residue
  map_zero' := by simp [residue]
  map_one' := by simp [residue]
  map_add' := by
    intro x y
    let d := (x : ℚ).den
    let e := (y : ℚ).den
    let a := (x : ℚ).num
    let b := (y : ℚ).num
    have h := Rat.num_div_den (x : ℚ)
    have hy := Rat.num_div_den (y : ℚ)
    have hd := denominator_ne_zero x
    have he := denominator_ne_zero y
    have hu : ¬ p ∣ d*e := by
      intro hh
      exact ((Fact.out : p.Prime).dvd_mul.mp hh).elim x.property y.property
    have hfrac : (↑(x+y) : ℚ) = ((a*e+b*d : ℤ) : ℚ)/((d*e : ℕ) : ℚ) := by
      change (x : ℚ)+(y : ℚ) = _
      rw [← h, ← hy]
      push_cast
      have hxD : ((x : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x : ℚ).den_nz
      have hyD : ((y : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y : ℚ).den_nz
      simpa only [a,b,d,e,mul_comm] using div_add_div ((x : ℚ).num : ℚ) ((y : ℚ).num : ℚ) hxD hyD
    rw [residue_eq_frac _ (a*e+b*d) (d*e) hu hfrac]
    unfold residue
    push_cast
    change _ = (a : ZMod p)/(d : ZMod p)+(b : ZMod p)/(e : ZMod p)
    simpa only [a,b,d,e,mul_comm] using
      (div_add_div ((x : ℚ).num : ZMod p) ((y : ℚ).num : ZMod p) hd he).symm
  map_mul' := by
    intro x y
    let d := (x : ℚ).den
    let e := (y : ℚ).den
    let a := (x : ℚ).num
    let b := (y : ℚ).num
    have h := Rat.num_div_den (x : ℚ)
    have hy := Rat.num_div_den (y : ℚ)
    have hu : ¬ p ∣ d*e := by
      intro hh
      exact ((Fact.out : p.Prime).dvd_mul.mp hh).elim x.property y.property
    have hfrac : (↑(x*y) : ℚ) = ((a*b : ℤ) : ℚ)/((d*e : ℕ) : ℚ) := by
      change (x : ℚ)*(y : ℚ) = _
      rw [← h, ← hy]
      push_cast
      exact (div_mul_div_comm _ _ _ _)
    rw [residue_eq_frac _ (a*b) (d*e) hu hfrac]
    unfold residue
    push_cast
    exact (div_mul_div_comm _ _ _ _).symm

theorem reduce_of_ratio (q : localRationals p Fact.out) (a : ℤ) (b : ℕ)
    (hb : ¬ p ∣ b) (h : (q : ℚ) = (a : ℚ)/b) :
    reduce q = (a : ZMod p)/(b : ZMod p) :=
  residue_eq_frac q a b hb h


end PrimeLocalCircle

end

end D5.S3.Quantum.AURICOmega.NativeClock
