/- GID: D5/S3/Quantum/AURICOmega/NativeClock/InertMomentEndpointAlgebra
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Chebyshev antiderivatives and Frobenius in the quadratic endpoint algebra. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeLocalCircle
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Choose.Sum
import D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

/-!
Chebyshev antiderivatives and Frobenius at the two quadratic endpoints.

[Original endpoint calculation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section

open Polynomial Polynomial.Chebyshev

namespace NativeCircleEndpointRecurrence

/-- Binary recurrence for consecutive first-kind Chebyshev values. -/
def chebyshevPair {R : Type*} [CommRing R] (x : R) (n : ℕ) : R × R :=
  if h : n = 0 then (1,x)
  else
    let (a,b) := chebyshevPair x (n/2)
    let mid := 2*a*b-x
    if n % 2 = 0 then (2*a*a-1,mid)
    else (mid,2*b*b-1)
termination_by n
decreasing_by omega

private theorem eval_T_double {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (T R (↑(2*n) : ℤ)).eval x = 2*(T R (n : ℤ)).eval x*(T R (n : ℤ)).eval x-1 := by
  have h := congrArg (Polynomial.eval x) (T_mul_T R (n : ℤ) (n : ℤ))
  simp only [eval_mul, eval_ofNat, eval_add, sub_self, T_zero, eval_one] at h
  rw [show ((2*n:ℕ) : ℤ) = (n : ℤ)+n by omega]
  linear_combination -h

private theorem eval_T_odd {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (T R (↑(2*n+1) : ℤ)).eval x =
      2*(T R (n : ℤ)).eval x*(T R (↑(n+1) : ℤ)).eval x-x := by
  have h := congrArg (Polynomial.eval x) (T_mul_T R (n : ℤ) (↑(n+1) : ℤ))
  rw [show (n:ℤ)-(↑(n+1):ℤ) = -1 by omega, T_neg_one] at h
  simp only [eval_mul, eval_ofNat, eval_add, eval_X] at h
  rw [show ((2*n+1:ℕ) : ℤ) = (n : ℤ)+(↑(n+1):ℤ) by omega]
  linear_combination -h

/-- The fast recurrence computes the canonical polynomial's evaluations. -/
private theorem chebyshevPair_eq {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    chebyshevPair x n = ((T R (n : ℤ)).eval x,(T R (↑(n+1) : ℤ)).eval x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [chebyshevPair]
    by_cases hn : n = 0
    · subst n
      simp
    · have hlt : n/2 < n := by omega
      simp only [dif_neg hn, ih (n/2) hlt]
      by_cases hmod : n % 2 = 0
      · rw [if_pos hmod]
        apply Prod.ext
        · simpa only [show 2*(n/2) = n by omega] using (eval_T_double x (n/2)).symm
        · simpa only [show 2*(n/2)+1 = n+1 by omega] using (eval_T_odd x (n/2)).symm
      · rw [if_neg hmod]
        apply Prod.ext
        · simpa only [show 2*(n/2)+1 = n by omega] using (eval_T_odd x (n/2)).symm
        · simpa only [show 2*(n/2+1) = n+1 by omega] using (eval_T_double x (n/2+1)).symm


end NativeCircleEndpointRecurrence

open Polynomial Polynomial.Chebyshev NativeCircleEndpointRecurrence

namespace NativeCircleExceptionalResidues

private abbrev Endpoint (p : ℕ) := QuadraticAlgebra (ZMod p) 7 0

private def upperEndpoint (p : ℕ) [Fact p.Prime] : Endpoint p :=
  ⟨(2 : ZMod p)⁻¹,(8 : ZMod p)⁻¹⟩

/-- Twice the imaginary coefficient of the three-term Chebyshev primitive
at the upper endpoint. This form also covers the degenerate algebra for p=7. -/
def primitiveCoefficient (p : ℕ) [Fact p.Prime] : ZMod p :=
  let m := (p+1)/2
  let coeffT (k : ℕ) := (chebyshevPair (upperEndpoint p) k).1.im * ((k : ZMod p)⁻¹)
  2*(coeffT (m+2)-2*coeffT m + coeffT (m-2))

private theorem primitiveCoefficient_spec (p : ℕ) [Fact p.Prime] :
    let m := (p+1)/2
    let coeffT (k : ℕ) :=
      ((T (Endpoint p) (k : ℤ)).eval (upperEndpoint p)).im * ((k : ZMod p)⁻¹)
    primitiveCoefficient p = 2*(coeffT (m+2)-2*coeffT m + coeffT (m-2)) := by
  simp only [primitiveCoefficient, chebyshevPair_eq]

/-- The endpoints in the coefficient computation are the rational coordinates
of the uniform interval in the quadratic field algebra. -/
theorem primitiveCoefficient_spec_coords (p : ℕ) [Fact p.Prime] :
    let m := (p+1)/2
    let point : Endpoint p := ⟨1/2,1/8⟩
    let coeffT (k : ℕ) := ((T (Endpoint p) (k : ℤ)).eval point).im * ((k : ZMod p)⁻¹)
    primitiveCoefficient p = 2*(coeffT (m+2)-2*coeffT m+coeffT (m-2)) := by
  have hp : upperEndpoint p = (⟨1/2,1/8⟩ : Endpoint p) := by ext <;> simp [upperEndpoint]
  simpa only [hp] using primitiveCoefficient_spec p

/-- The six possible exceptional inert primes all have a nonzero explicit
Chebyshev primitive coefficient. -/
theorem exceptional_values :
    @primitiveCoefficient 7 ⟨by norm_num⟩ = 6 ∧
    @primitiveCoefficient 11 ⟨by norm_num⟩ = 8 ∧
    @primitiveCoefficient 19 ⟨by norm_num⟩ = 10 ∧
    @primitiveCoefficient 331 ⟨by norm_num⟩ = 50 ∧
    @primitiveCoefficient 2351 ⟨by norm_num⟩ = 55 ∧
    @primitiveCoefficient 16607 ⟨by norm_num⟩ = 15328 := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · decide +kernel


end NativeCircleExceptionalResidues

namespace NativeCircleExceptionalPrimeList

private theorem eq_of_prime_dvd_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) :
    p = q := (Nat.dvd_prime_two_le hq hp.two_le).mp h

/-- The four numerator obstructions and the ramified endpoint leave
exactly the six inert primes checked by the recurrence. -/
theorem candidate_prime (p : ℕ) (hp : p.Prime) (hinert : p % 4 = 3)
    (h : p = 7 ∨ p ∣ 539 ∨ p ∣ 481603 ∨ p ∣ 19 ∨ p ∣ 778181) :
    p = 7 ∨ p = 11 ∨ p = 19 ∨ p = 331 ∨ p = 2351 ∨ p = 16607 := by
  rcases h with he | h₁ | h₂ | h₃ | h₄
  · exact Or.inl he
  · rw [show 539 = 7^2*11 by decide] at h₁
    rcases hp.dvd_mul.mp h₁ with h | h
    · exact Or.inl (eq_of_prime_dvd_prime p 7 hp (by norm_num) (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl (eq_of_prime_dvd_prime p 11 hp (by norm_num) h))
  · rw [show 481603 = 29*16607 by decide] at h₂
    rcases hp.dvd_mul.mp h₂ with h | h
    · have h₂₉ := eq_of_prime_dvd_prime p 29 hp (by norm_num) h
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (eq_of_prime_dvd_prime p 16607 hp (by norm_num) h)))))
  · exact Or.inr (Or.inr (Or.inl (eq_of_prime_dvd_prime p 19 hp (by norm_num) h₃)))
  · rw [show 778181 = 331*2351 by decide] at h₄
    rcases hp.dvd_mul.mp h₄ with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_prime_dvd_prime p 331 hp (by norm_num) h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_prime_dvd_prime p 2351 hp (by norm_num) h)))))


end NativeCircleExceptionalPrimeList

open Polynomial Polynomial.Chebyshev

namespace NativeCircleChebyshevFrobenius

private theorem two_mul_eval_T {R : Type*} [CommRing R] {x z w : R}
    (hadd : z+w = 2*x) (hmul : z*w = 1) (n : ℕ) :
    2*(T R (n : ℤ)).eval x = z^n+w^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simpa using hadd.symm
  | more n ih₀ ih₁ =>
    have hz : w*z^(n+1) = z^n := by
      rw [pow_succ', ← mul_assoc, mul_comm w z, hmul, one_mul]
    have hw : z*w^(n+1) = w^n := by
      rw [pow_succ', ← mul_assoc, hmul, one_mul]
    have recurrence : (T R (↑(n+2) : ℤ)).eval x =
        2*x*(T R (↑(n+1) : ℤ)).eval x - (T R (n : ℤ)).eval x := by
      rw [show ((n+2 : ℕ) : ℤ) = (n:ℤ)+2 by omega,
        show ((n+1 : ℕ) : ℤ) = (n:ℤ)+1 by omega, T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [recurrence]
    calc
      _ = (2*x)*(2*(T R (↑(n+1) : ℤ)).eval x) - 2*(T R (n : ℤ)).eval x := by ring
      _ = _ := by
        rw [ih₁, ih₀, ← hadd, show z^(n+2) = z^(n+1)*z by rw [pow_succ],
          show w^(n+2) = w^(n+1)*w by rw [pow_succ]]
        linear_combination hz + hw

/-- In characteristic p, the Chebyshev value at a reciprocal pair has the
two shifted power formula for index (p+1)/2. -/
private theorem eval_T_half_prime_of_reciprocal_pair {R : Type*} [CommRing R]
    (p m : ℕ) (hp : p.Prime) (hm : m+m = p+1) (hpzero : (p : R) = 0)
    (x z w half : R) (hadd : z+w = 2*x) (hmul : z*w = 1)
    (hhalf : half*2 = 1) (hfour : (4 : R)^m = 4) :
    (T R (m : ℤ)).eval x = ((x+1)*half)^m+((x-1)*half)^m := by
  have hopp : (-1 : R)^p = -1 := by
    have hp' : p = 2*(m-1)+1 := by have := hp.two_le; omega
    rw [hp', pow_succ, pow_mul]
    norm_num
  have hplus : (z+1)^p = z^p+1 := by
    rw [add_pow_prime_eq hp, hpzero]
    simp
  have hminus : (z-1)^p = z^p-1 := by
    rw [sub_eq_add_neg, add_pow_prime_eq hp, hpzero, hopp]
    simp only [zero_mul, add_zero, sub_eq_add_neg]
  have hsum : (z+1)^(m+m)+(z-1)^(m+m) = 2*(z^(m+m)+1) := by
    rw [hm, pow_succ, pow_succ, pow_succ, hplus, hminus]
    ring
  have ha : 4*z*((x+1)*half) = (z+1)^2 := by
    calc
      _ = 2*z*(x+1) := by linear_combination (2*z*(x+1))*hhalf
      _ = _ := by linear_combination -z*hadd + hmul
  have hb : 4*z*((x-1)*half) = (z-1)^2 := by
    calc
      _ = 2*z*(x-1) := by linear_combination (2*z*(x-1))*hhalf
      _ = _ := by linear_combination -z*hadd + hmul
  have hpow :
      4*z^m*(((x+1)*half)^m+((x-1)*half)^m) = 2*(z^(m+m)+1) := by
    calc
      _ = (4*z*((x+1)*half))^m+(4*z*((x-1)*half))^m := by
        simp only [mul_pow, hfour]
        ring
      _ = _ := by
        rw [ha,hb,← pow_mul,← pow_mul, show 2*m=m+m by omega, hsum]
  have hT := two_mul_eval_T hadd hmul m
  have hz : z^m*w^m = 1 := by rw [← mul_pow, hmul, one_pow]
  have hsame : 4*z^m*(T R (m : ℤ)).eval x = 2*(z^(m+m)+1) := by
    rw [pow_add]
    linear_combination (2*z^m)*hT+2*hz
  have hunitZ : IsUnit z := ⟨⟨z,w,hmul,by simpa only [mul_comm] using hmul⟩,rfl⟩
  have hunitHalf : IsUnit (2 : R) :=
    ⟨⟨2,half,by simpa only [mul_comm] using hhalf,hhalf⟩,rfl⟩
  have hunit : IsUnit (4*z^m) := by
    rw [show (4 : R) = 2*2 by ring]
    exact (hunitHalf.mul hunitHalf).mul (hunitZ.pow _)
  exact hunit.mul_left_cancel (hsame.trans hpow.symm)


end NativeCircleChebyshevFrobenius

open Polynomial Polynomial.Chebyshev

namespace NativeCircleShiftedPolynomial

private abbrev Ambient (p : ℕ) :=
  QuadraticAlgebra (ZMod p)[X] ((X : (ZMod p)[X])^2-1) 0

/-- The characteristic-p shifted-power identity as a polynomial identity,
including its precise coefficient normalization. -/
private theorem chebyshev_half_prime (p : ℕ) [Fact p.Prime] (hodd : p % 2 = 1) :
    let m := (p+1)/2
    let half := Polynomial.C ((2 : ZMod p)⁻¹)
    T (ZMod p) (m : ℤ) = ((X+1)*half)^m+((X-1)*half)^m := by
  let m := (p+1)/2
  let f : (ZMod p)[X] →+* Ambient p := algebraMap _ _
  let g : ZMod p →+* Ambient p := f.comp Polynomial.C
  let x := f (X : (ZMod p)[X])
  let ω : Ambient p := QuadraticAlgebra.omega
  let half := g ((2 : ZMod p)⁻¹)
  let z := x+ω
  let w := x-ω
  have hm : m+m = p+1 := by dsimp [m]; omega
  have hf : Function.Injective f := QuadraticAlgebra.C_injective
  have hp0 : (p : Ambient p) = 0 := by rw [← map_natCast g, ZMod.natCast_self, map_zero]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdiv
    have hp : p.Prime := Fact.out
    have hge := hp.two_le
    omega
  have hhalf : half*2 = 1 := by
    dsimp only [half]
    rw [← map_ofNat g 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  have h4base : (4 : ZMod p)^m = 4 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num, ← pow_mul,
      show 2*m=p+1 by omega, pow_succ, ZMod.pow_card]
    ring
  have h4 : (4 : Ambient p)^m = 4 := by
    simpa only [map_pow, map_ofNat] using congrArg g h4base
  have hω : ω^2 = x^2-1 := by
    dsimp only [ω,x]
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    simp only [zero_smul, add_zero, ← QuadraticAlgebra.C_mul_eq_smul, mul_one,
      QuadraticAlgebra.C_eq_algebraMap, map_sub, map_pow, map_one]
    rfl
  have hsum : z+w = 2*x := by dsimp only [z,w]; ring
  have hprod : z*w = 1 := by dsimp only [z,w]; linear_combination -hω
  have hT := NativeCircleChebyshevFrobenius.eval_T_half_prime_of_reciprocal_pair p m
    (Fact.out : p.Prime) hm hp0 x z w half hsum hprod hhalf h4
  have evalT : (T (Ambient p) (m : ℤ)).eval x = f (T (ZMod p) (m : ℤ)) := by
    rw [← map_T g, eval_map]
    change _ = f (T (ZMod p) (m : ℤ))
    have h := hom_eval₂ (T (ZMod p) (m : ℤ)) Polynomial.C f (X : (ZMod p)[X])
    rw [eval₂_C_X] at h
    exact h.symm
  change T (ZMod p) (m : ℤ) =
    ((X+1)*Polynomial.C ((2 : ZMod p)⁻¹))^m+((X-1)*Polynomial.C ((2 : ZMod p)⁻¹))^m
  apply hf
  rw [← evalT]
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, x, half, g, RingHom.comp_apply] using hT


end NativeCircleShiftedPolynomial

open Polynomial Polynomial.Chebyshev


namespace NativeCircleShiftedPrimitive

variable (p : ℕ) [Fact p.Prime]

private abbrev K := ZMod p
private abbrev R := (K p)[X]

/-- The two shifted coordinates used by the endpoint antiderivative. -/
def plusCoordinate : R p := (X+1)*C ((2 : K p)⁻¹)
def minusCoordinate : R p := (X-1)*C ((2 : K p)⁻¹)

private theorem nonzero_nat_lt (n : ℕ) (hn : 0 < n) (h : n < p) :
    (n : K p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt h) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hz))

private theorem shifted_derivatives :
    derivative (plusCoordinate p) = C ((2 : K p)⁻¹) ∧
    derivative (minusCoordinate p) = C ((2 : K p)⁻¹) := by
  constructor <;> simp [plusCoordinate,minusCoordinate,derivative_mul]

/-- The shifted power formula for the second-kind Chebyshev polynomial,
obtained by formally differentiating the first-kind identity. -/
private theorem second_kind_half_prime (h7 : 7 ≤ p) (hodd : p % 2 = 1) :
    let m := (p+1)/2
    U (K p) (↑(m-1) : ℤ) =
      C ((2 : K p)⁻¹)*(plusCoordinate p ^ (m-1) + minusCoordinate p ^ (m-1)) := by
  let m := (p+1)/2
  let W := plusCoordinate p
  let V := minusCoordinate p
  have hm0 : 0 < m := by dsimp [m]; omega
  have hmp : m < p := by dsimp [m]; omega
  have hmn := nonzero_nat_lt p m hm0 hmp
  have ht := NativeCircleShiftedPolynomial.chebyshev_half_prime p hodd
  change T (K p) (m : ℤ) = W^m + V^m at ht
  have hd := congrArg derivative ht
  rw [T_derivative_eq_U, derivative_add, derivative_pow, derivative_pow] at hd
  simp only [W,V,(shifted_derivatives p).1,(shifted_derivatives p).2] at hd
  rw [show (m : ℤ) - 1 = (↑(m-1):ℤ) by omega] at hd
  have key : C (m : K p) * U (K p) (↑(m-1) : ℤ) =
      C (m : K p) * (C ((2 : K p)⁻¹)*(W^(m-1)+V^(m-1))) := by
    push_cast at hd
    rw [← C_eq_natCast] at hd
    simp only [W,V]
    linear_combination hd
  exact mul_left_cancel₀ (fun hz => hmn (Polynomial.C_injective (hz.trans C_0.symm))) key

/-- A characteristic-p antiderivative of the native first-coordinate
obstruction polynomial. -/
def shiftedPrimitive : R p :=
  let m := (p+1)/2
  let W := plusCoordinate p
  let V := minusCoordinate p
  (C ((8 : K p)/5)*W^(m+2)-C ((8 : K p)/3)*W^(m+1)) +
    (C ((8 : K p)/5)*V^(m+2)+C ((8 : K p)/3)*V^(m+1))

theorem shiftedPrimitive_derivative (h7 : 7 ≤ p) (hodd : p % 2 = 1) :
    (shiftedPrimitive p).derivative =
      (X^2-1) * U (K p) (↑((p+1)/2-1) : ℤ) := by
  let m := (p+1)/2
  let W := plusCoordinate p
  let V := minusCoordinate p
  have h2 := nonzero_nat_lt p 2 (by decide) (by omega)
  have h3 := nonzero_nat_lt p 3 (by decide) (by omega)
  have h5 := nonzero_nat_lt p 5 (by decide) (by omega)
  change (2 : K p) ≠ 0 at h2
  change (3 : K p) ≠ 0 at h3
  change (5 : K p) ≠ 0 at h5
  have htwo : (2 : R p) = C (2 : K p) := (C_eq_natCast 2).symm
  have hmp : m+m = p+1 := by dsimp [m]; omega
  have hmc := congrArg (fun n : ℕ => (n : K p)) hmp
  simp only [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add] at hmc
  have hW : W = V+1 := by
    dsimp only [W,V,plusCoordinate,minusCoordinate]
    have hh : (2 : R p)*C ((2 : K p)⁻¹) = 1 := by
      rw [htwo, ← map_mul, mul_inv_cancel₀ h2, map_one]
    linear_combination hh
  have hWV : (X^2-1 : R p)*C ((2 : K p)⁻¹) = 2*W*V := by
    dsimp only [W,V,plusCoordinate,minusCoordinate]
    have hh : (2 : R p)*C ((2 : K p)⁻¹) = 1 := by
      rw [htwo, ← map_mul, mul_inv_cancel₀ h2, map_one]
    linear_combination -((X: R p)^2-1)*C ((2 : K p)⁻¹)*hh
  have hc3 : (8/3 : K p)*((m+1 : ℕ) : K p)*(2 : K p)⁻¹ = 2 := by
    push_cast
    field_simp [h2,h3,h5]
    linear_combination 4*hmc
  have hc5 : (8/5 : K p)*((m+2 : ℕ) : K p)*(2 : K p)⁻¹ = 2 := by
    push_cast
    field_simp [h2,h3,h5]
    linear_combination 4*hmc
  have dscaled (c : K p) (Y : R p) (n : ℕ)
      (hy : derivative Y = C ((2 : K p)⁻¹)) :
      derivative (C c*Y^n) = C (c*(n : K p)*(2 : K p)⁻¹)*Y^(n-1) := by
    rw [derivative_C_mul, derivative_pow, hy]
    simp only [map_mul]
    ring
  have hdW : derivative W = C ((2 : K p)⁻¹) := (shifted_derivatives p).1
  have hdV : derivative V = C ((2 : K p)⁻¹) := (shifted_derivatives p).2
  unfold shiftedPrimitive
  change derivative ((C ((8 : K p)/5)*W^(m+2)-C ((8 : K p)/3)*W^(m+1)) +
    (C ((8 : K p)/5)*V^(m+2)+C ((8 : K p)/3)*V^(m+1))) =
    (X^2-1) * U (K p) (↑(m-1) : ℤ)
  simp only [derivative_add, derivative_sub, dscaled _ W _ hdW, dscaled _ V _ hdV,
    hc3,hc5, ← htwo,
    show m+2-1=m+1 by omega, Nat.add_sub_cancel]
  have hU := second_kind_half_prime p h7 hodd
  change U (K p) (↑(m-1) : ℤ) = C ((2 : K p)⁻¹)*(W^(m-1)+V^(m-1)) at hU
  rw [hU, ← mul_assoc, hWV, pow_succ W m, pow_succ V m]
  have hWpow : W^m = W^(m-1)*W := by
    rw [← pow_succ, Nat.sub_add_cancel (by dsimp [m]; omega : 1 ≤ m)]
  have hVpow : V^m = V^(m-1)*V := by
    rw [← pow_succ, Nat.sub_add_cancel (by dsimp [m]; omega : 1 ≤ m)]
  rw [hWpow,hVpow]
  linear_combination (2*(W^(m-1)*W)-2*(V^(m-1)*V))*hW


end NativeCircleShiftedPrimitive

open Polynomial Polynomial.Chebyshev


namespace NativeCirclePrimitiveComparison

variable (p : ℕ) [Fact p.Prime]

private abbrev K := ZMod p
private abbrev R := (K p)[X]
private abbrev Endpoint := QuadraticAlgebra (K p) 7 0

/-- Two polynomial antiderivatives of degree below the characteristic differ
by a constant. -/
private theorem eq_add_const_of_derivative {F G : R p} (hF : F.natDegree < p)
    (hG : G.natDegree < p) (h : F.derivative = G.derivative) :
    F = G + C (F.coeff 0 - G.coeff 0) := by
  apply Polynomial.ext
  intro k
  rcases k with _ | n
  · simp
  · simp only [coeff_add, coeff_C_succ, add_zero]
    by_cases hn : n+1 < p
    · have hz : (↑(n+1) : K p) ≠ 0 := by
        intro hh
        exact (not_le_of_gt hn) (Nat.le_of_dvd (Nat.succ_pos n)
          ((ZMod.natCast_eq_zero_iff (n+1) p).mp hh))
      have hh := congrArg (fun q : R p => q.coeff n) h
      simp only [coeff_derivative] at hh
      rw [Nat.cast_add, Nat.cast_one] at hz
      exact mul_right_cancel₀ hz hh
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < n+1),
        coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < n+1)]

/-- The coefficient of the endpoint difference depends only on the derivative. -/
theorem same_imaginary_endpoint {F G : R p} (hF : F.natDegree < p)
    (hG : G.natDegree < p) (h : F.derivative = G.derivative)
    (x : Endpoint p) :
    (F.eval₂ (algebraMap _ _) x).im = (G.eval₂ (algebraMap _ _) x).im := by
  have hh := eq_add_const_of_derivative p hF hG h
  rw [hh, eval₂_add, eval₂_C]
  simp

private theorem four_times_obstruction {S : Type*} [CommRing S] (n : ℤ) :
    4*(X^2-1)*U S n = U S (n+2)-2*U S n+U S (n-2) := by
  have h₁ := U_add_two S n
  have h₂ := U_add_two S (n-1)
  have h₃ := U_add_two S (n-2)
  rw [show n-1+2=n+1 by ring, show n-1+1=n by ring] at h₂
  rw [show n-2+2=n by ring, show n-2+1=n-1 by ring] at h₃
  linear_combination -h₁-2*(X : S[X])*h₂-h₃

/-- The three first-kind terms whose primitive is used for the six explicit
exceptional computations. -/
def recurrencePrimitive : R p :=
  let m := (p+1)/2
  let scaled (i : ℕ) := C ((i : K p)⁻¹)*T (K p) (i : ℤ)
  C ((4 : K p)⁻¹) * (scaled (m+2) - 2*scaled m + scaled (m-2))

theorem recurrencePrimitive_derivative (h7 : 7 ≤ p) :
    (recurrencePrimitive p).derivative =
      (X^2-1)*U (K p) (↑((p+1)/2-1) : ℤ) := by
  let m := (p+1)/2
  have h4 : (4 : K p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 4 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < (4 : ℕ)) hd
    omega
  have dscaled (i : ℕ) (hi : 0 < i) (hip : i < p) :
      derivative (C ((i : K p)⁻¹)*T (K p) (i : ℤ)) = U (K p) (↑(i-1) : ℤ) := by
    have hin : (i : K p) ≠ 0 := by
      intro hz
      exact (not_le_of_gt hip) (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff i p).mp hz))
    rw [derivative_C_mul, T_derivative_eq_U, Int.cast_natCast,
      show (i:ℤ)-1 = (↑(i-1):ℤ) by omega, ← mul_assoc, ← C_eq_natCast, ← map_mul,
      inv_mul_cancel₀ hin, map_one, one_mul]
  have hmlo : 2 < m := by dsimp [m]; omega
  have hmhi : m+2 < p := by dsimp [m]; omega
  unfold recurrencePrimitive
  change derivative (C ((4 : K p)⁻¹) *
      (C (((m+2 : ℕ) : K p)⁻¹)*T (K p) (↑(m+2):ℤ) -
        2*(C ((m : K p)⁻¹)*T (K p) (m:ℤ)) +
          C (((m-2 : ℕ) : K p)⁻¹)*T (K p) (↑(m-2):ℤ))) =
    (X^2-1)*U (K p) (↑(m-1):ℤ)
  rw [derivative_C_mul, derivative_add, derivative_sub,
    show (2 : R p) = C (2 : K p) from (C_eq_natCast 2).symm,
    derivative_C_mul (2 : K p) (C ((m : K p)⁻¹)*T (K p) (m:ℤ)),
    dscaled (m+2) (by omega) (by omega), dscaled m (by omega) (by omega),
    dscaled (m-2) (by omega) (by omega)]
  have h := four_times_obstruction (S := K p) (↑(m-1):ℤ)
  rw [show (↑(m-1):ℤ)+2 = (↑(m+2-1):ℤ) by omega,
    show (↑(m-1):ℤ)-2 = (↑(m-2-1):ℤ) by omega,
    show (2 : R p) = C (2 : K p) from (C_eq_natCast 2).symm] at h
  rw [← h]
  have hu : C ((4 : K p)⁻¹)*C (4 : K p) = (1 : R p) := by
    rw [← map_mul, inv_mul_cancel₀ h4, map_one]
  rw [show (4 : R p) = C (4 : K p) from (C_eq_natCast 4).symm]
  calc
    _ = (C ((4 : K p)⁻¹)*C (4 : K p))*((X^2-1)*U (K p) (↑(m-1):ℤ)) := by ring
    _ = _ := by rw [hu, one_mul]


end NativeCirclePrimitiveComparison

open QuadraticAlgebra

namespace NativeCircleEndpointTable

variable (p : ℕ) [Fact p.Prime]

abbrev Space := QuadraticAlgebra (ZMod p) 7 0

def W : Space p := ⟨12/16,1/16⟩
def V : Space p := ⟨-4/16,1/16⟩

def Wquad : Space p := W p * (QuadraticAlgebra.C (8/5)*W p-QuadraticAlgebra.C (8/3))
def Vquad : Space p := V p * (QuadraticAlgebra.C (8/5)*V p+QuadraticAlgebra.C (8/3))

private theorem small_nonzero (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (h : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt h) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp hz))

theorem h16 (p : ℕ) [Fact p.Prime] (h7 : 7 < p) : (16 : ZMod p) ≠ 0 := by
  rw [show (16 : ZMod p) = 2^4 by norm_num]
  exact pow_ne_zero _ (small_nonzero p 2 (by decide) (by omega))

/-- Coefficient arithmetic in the quadratic endpoint algebra. Integer
multipliers clear the denominators in the four endpoint expansions. -/
theorem table_coefficients (h7 : 7 < p) :
    (QuadraticAlgebra.C 7680 * (W p*Wquad p) : Space p) = ⟨-6140,-603⟩ ∧
    (QuadraticAlgebra.C 7680 * (V p*Vquad p) : Space p) = ⟨1396,-475⟩ ∧
    (QuadraticAlgebra.C 480 * Wquad p : Space p) = ⟨-507,-8⟩ ∧
    (QuadraticAlgebra.C 480 * Vquad p : Space p) = ⟨-251,56⟩ := by
  have h3 : (3 : ZMod p) ≠ 0 := small_nonzero p 3 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := small_nonzero p 5 (by decide) (by omega)
  have h16 := h16 p h7
  refine ⟨?_,?_,?_,?_⟩ <;> ext <;>
    simp [-mk_zero_eq_C, W,V,Wquad,Vquad,QuadraticAlgebra.C,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub] <;>
    field_simp [h3,h5,h16] <;> ring


end NativeCircleEndpointTable

open QuadraticAlgebra NativeCircleEndpointTable

namespace NativeCircleEndpointPhases

variable (p : ℕ) [Fact p.Prime]

private abbrev K := ZMod p

/-- In the endpoint algebra, the norm and square of a nonzero-square
factor determine how conjugation acts on it. -/
theorem star_of_square_norm (u : Space p) (N ε : K p) (hN : N ≠ 0)
    (hsq : u^2 = QuadraticAlgebra.C N)
    (hnorm : u*star u = QuadraticAlgebra.C (N*ε)) :
    star u = QuadraticAlgebra.C ε*u := by
  have hc : (QuadraticAlgebra.C N : Space p) * QuadraticAlgebra.C N⁻¹ = 1 := by
    rw [← QuadraticAlgebra.C_mul, mul_inv_cancel₀ hN]
    rfl
  have hi : u*(u*QuadraticAlgebra.C N⁻¹) = 1 := by
    rw [← mul_assoc, ← pow_two, hsq, hc]
  have hu : IsUnit u := ⟨⟨u,u*QuadraticAlgebra.C N⁻¹,hi,by simpa only [mul_comm] using hi⟩,rfl⟩
  apply hu.mul_left_cancel
  rw [hnorm]
  calc
    _ = QuadraticAlgebra.C ε*QuadraticAlgebra.C N := by
      rw [← QuadraticAlgebra.C_mul, mul_comm]
    _ = _ := by rw [← hsq, pow_two]; ring

private theorem two_nonzero (h7 : 7 < p) : (2 : K p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hd
  omega

/-- The conjugation sign identifies the pure real or pure t coefficient,
and the square fixes the square of the surviving coefficient. -/
theorem pieces (h7 : 7 < p) (u : Space p) (N : K p)
    (hSq : u^2 = QuadraticAlgebra.C N) :
    (star u = u → u.im = 0 ∧ u.re^2 = N) ∧
      (star u = -u → u.re = 0 ∧ 7*u.im^2 = N) := by
  have h2 := two_nonzero p h7
  have hc := congrArg (fun z : Space p => z.re) hSq
  simp [-mk_zero_eq_C, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.C] at hc
  constructor
  · intro h
    have hIm := congrArg (fun z : Space p => z.im) h
    have hIm' : -u.im = u.im := by simpa using hIm
    have hz : (2 : K p)*u.im = 0 := by linear_combination -hIm'
    have hi := (mul_eq_zero.mp hz).resolve_left h2
    exact ⟨hi, by simpa [hi,pow_two] using hc⟩
  · intro h
    have hRe := congrArg (fun z : Space p => z.re) h
    have hRe' : u.re = -u.re := by simpa using hRe
    have hz : (2 : K p)*u.re = 0 := by linear_combination hRe'
    have hr := (mul_eq_zero.mp hz).resolve_left h2
    exact ⟨hr, by simpa [hr,pow_two,mul_comm,mul_left_comm,mul_assoc] using hc⟩


end NativeCircleEndpointPhases

open QuadraticAlgebra NativeCircleEndpointTable NativeCircleEndpointPhases

namespace NativeCircleEndpointFrobenius

variable (p : ℕ) [Fact p.Prime]

private abbrev K := ZMod p

private theorem cast_prime_zero : (p : Space p) = 0 := by
  let f : K p →+* Space p := algebraMap _ _
  rw [← map_natCast f, ZMod.natCast_self, map_zero]

/-- In the quadratic endpoint algebra Frobenius fixes or negates the second
coordinate according to the Euler power of seven. -/
theorem endpoint_power (hodd : p % 2 = 1) (z : Space p) :
    z^p = (⟨z.re,z.im*(7 : K p)^((p-1)/2)⟩ : Space p) := by
  let f : K p →+* Space p := algebraMap _ _
  let t : Space p := QuadraticAlgebra.omega
  let k := (p-1)/2
  have h2t : t^2 = f (7 : K p) := by
    change QuadraticAlgebra.omega ^ 2 = f (7 : K p)
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    simp only [zero_smul, add_zero, ← QuadraticAlgebra.C_mul_eq_smul, mul_one]
    rfl
  have hpt : t^p = f ((7 : K p)^k)*t := by
    calc
      _ = t^(2*k+1) := congrArg (fun n : ℕ => t^n) (by dsimp [k]; omega)
      _ = _ := by rw [pow_succ, pow_mul, h2t, map_pow]
  have hfun (x : K p) : (f x)^p = f x := by rw [← map_pow, ZMod.pow_card]
  have hz : z = f z.re + f z.im*t := by
    cases z with
    | mk x y =>
      have h := QuadraticAlgebra.mk_eq_add_smul_omega (a := (7:K p)) (b := 0) x y
      rw [← QuadraticAlgebra.C_mul_eq_smul] at h
      exact h
  calc
    _ = (f z.re+f z.im*t)^p := congrArg (fun x : Space p => x^p) hz
    _ = f z.re+(f z.im*f ((7 : K p)^k))*t := by
      rw [add_pow_prime_eq (Fact.out : p.Prime), cast_prime_zero p]
      simp only [zero_mul, add_zero, mul_pow,hfun,hpt,mul_assoc]
    _ = _ := by
      rw [← map_mul, QuadraticAlgebra.mk_eq_add_smul_omega, ← QuadraticAlgebra.C_mul_eq_smul]
      rfl

private theorem fermat_pow_sub_one (a : K p) (ha : a ≠ 0) :
    a^(p-1) = 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  apply mul_right_cancel₀ ha
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp, ZMod.pow_card]

/-- Euler's power is either one or minus one at any nonzero field point. -/
theorem euler_sign (hodd : p % 2 = 1) (a : K p) (ha : a ≠ 0) :
    a^((p-1)/2) = 1 ∨ a^((p-1)/2) = -1 := by
  let k := (p-1)/2
  have he : a^k*a^k = 1 := by
    rw [← pow_add, show k+k=p-1 by dsimp [k]; omega, fermat_pow_sub_one p a ha]
  have hz : (a^k-1)*(a^k+1) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)


end NativeCircleEndpointFrobenius

end

end D5.S3.Quantum.AURICOmega.NativeClock
