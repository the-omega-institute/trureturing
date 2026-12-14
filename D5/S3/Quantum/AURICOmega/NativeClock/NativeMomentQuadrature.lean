/- GID: D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentQuadrature
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive rational quadrature for the native circle target. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeLocalCircle
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic
import D5.S3.Analytic.PolynomialL2Derivative
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Positive rational quadrature for the native circle target.

[Manuscript and proof](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section

open Polynomial Set

namespace NativeCircleGaussNodes

private def primitive (n : ℕ) : ℝ[X] := X ^ n * (1-X)^n

private theorem endpoint_zero {n j : ℕ} (hj : j < n) :
    (derivative^[j] (primitive n)).eval 0 = 0 ∧
    (derivative^[j] (primitive n)).eval 1 = 0 := by
  constructor
  · obtain ⟨q, hq⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j
      (show (X : ℝ[X]) ^ n ∣ primitive n from dvd_mul_right _ _)
    rw [hq, eval_mul, eval_pow, eval_X, zero_pow (Nat.sub_ne_zero_of_lt hj), zero_mul]
  · obtain ⟨q, hq⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j
      (show (1-(X : ℝ[X])) ^ n ∣ primitive n from dvd_mul_left _ _)
    rw [hq, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self,
      zero_pow (Nat.sub_ne_zero_of_lt hj), zero_mul]

private theorem derivative_roots {k : ℕ} (P : ℝ[X]) (r : Fin (k+1) → ℝ)
    (hs : StrictMono r) (hz : ∀ i, P.eval (r i) = 0) :
    ∃ z : Fin k → ℝ, StrictMono z ∧ ∀ i,
      z i ∈ Ioo (r i.castSucc) (r i.succ) ∧ P.derivative.eval (z i) = 0 := by
  have h (i : Fin k) : ∃ z ∈ Ioo (r i.castSucc) (r i.succ), P.derivative.eval z = 0 := by
    obtain ⟨z, hm, hdy⟩ := exists_deriv_eq_zero (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
      P.continuousOn ((hz i.castSucc).trans (hz i.succ).symm)
    exact ⟨z, hm, by simpa only [(P.hasDerivAt z).deriv] using hdy⟩
  choose z hz' hzero using h
  refine ⟨z, ?_, fun i => ⟨hz' i, hzero i⟩⟩
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    change i.val < j.val at hij
    change i.val + 1 ≤ j.val
    omega
  exact (hz' i).2.trans_le (hs.monotone hle) |>.trans (hz' j).1

private theorem primitive_roots (n j : ℕ) (hj : j ≤ n) :
    ∃ r : Fin j → ℝ, StrictMono r ∧ ∀ i,
      r i ∈ Ioo (0:ℝ) 1 ∧ (derivative^[j] (primitive n)).eval (r i) = 0 := by
  induction j with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
  | succ j ih =>
    obtain ⟨r, hmono, hr⟩ := ih (by omega)
    let P := derivative^[j] (primitive n)
    let ext : Fin (j+2) → ℝ := Fin.cons (0:ℝ) (Fin.snoc r 1)
    have ext_strict : StrictMono ext := by
      -- The two endpoint values extend the increasing interior roots.
      dsimp only [ext]
      apply Fin.strictMono_cons.mpr
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp
        · simpa using (hr k).1.1
      · intro x y hxy
        obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hxy)
        rcases y.eq_castSucc_or_eq_last with ⟨y, rfl⟩ | rfl
        · simpa using hmono (Fin.castSucc_lt_castSucc_iff.mp hxy)
        · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (hr x).1.2
    have ext_zero (i : Fin (j+2)) : P.eval (ext i) = 0 := by
      have he := endpoint_zero (n := n) (j := j) (by omega)
      refine Fin.cases ?_ (fun i => ?_) i
      · exact he.1
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · simpa [ext] using he.2
        · simpa [ext] using (hr k).2
    obtain ⟨z, hzmono, hz⟩ := derivative_roots P ext ext_strict ext_zero
    refine ⟨z, hzmono, fun i => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have h : ext 0 ≤ ext i.castSucc := ext_strict.monotone (Fin.zero_le _)
      exact h.trans_lt (hz i).1.1
    · have h : ext i.succ ≤ ext (Fin.last (j+1)) := ext_strict.monotone (Fin.le_last _)
      simpa [ext] using (hz i).1.2.trans_le h
    · rw [Function.iterate_succ_apply']
      exact (hz i).2

/-- The degree-n shifted Legendre polynomial has n distinct roots strictly
inside the unit interval. They are obtained from the endpoint zeros by Rolle. -/
private theorem shifted_legendre_interior_nodes (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i,
      r i ∈ Ioo (0:ℝ) 1 ∧ ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval (r i) = 0 := by
  obtain ⟨r, hmono, hr⟩ := primitive_roots n n le_rfl
  refine ⟨r, hmono, fun i => ⟨(hr i).1, ?_⟩⟩
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast] at h
  rw [← Polynomial.iterate_derivative_map
    ((X : ℤ[X]) ^ n * (1-X)^n) (Int.castRingHom ℝ) n] at h
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one] at h
  have hval := congrArg (Polynomial.eval (r i)) h
  change (C (n.factorial : ℝ) * _).eval _ = (derivative^[n] (primitive n)).eval _ at hval
  rw [(hr i).2, eval_mul, eval_C] at hval
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact (mul_eq_zero.mp hval).resolve_left hn


end NativeCircleGaussNodes

open Finset Polynomial MeasureTheory Set
open scoped Interval ComplexConjugate
open D5.S3.Analytic.PolynomialL2Derivative

namespace NativeCircleGaussOrthogonality

private theorem complex_orthogonality (n : ℕ) (q : ℂ[X])
    (hdegree : q.degree < (n : WithBot ℕ)) : moment (legendreC n) q = 0 := by
  obtain ⟨a, ha⟩ := exists_expansion n q hdegree
  let b (j : ℕ) := if j < n then conj (a j) else 0
  have hb : expansion (n+1) (fun j => conj (b j)) = q := by
    rw [← ha]
    unfold expansion
    rw [sum_range_succ]
    simp only [b, lt_irrefl, ite_false, map_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left (mem_range.mp hj)]
    rw [Complex.conj_conj]
  have h := moment_expansion_row (n+1) n b (mem_range.mpr (Nat.lt_succ_self n))
  rw [hb] at h
  simpa [b] using h

/-- The shifted Legendre polynomial is orthogonal to every real polynomial of
smaller degree on the unit interval. -/
private theorem shifted_legendre_orthogonal (n : ℕ) (q : ℝ[X])
    (hdegree : q.degree < (n : WithBot ℕ)) :
    (∫ x : ℝ in 0..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x * q.eval x) = 0 := by
  let f : ℝ →+* ℂ := Complex.ofRealHom
  let L := (shiftedLegendre n).map (Int.castRingHom ℝ)
  have hL : L.map f = legendreC n := by
    unfold L legendreC
    rw [Polynomial.map_map]
    congr 1
  have hQ : (q.map f).degree < (n : WithBot ℕ) := by
    rw [degree_map_eq_of_injective Complex.ofReal_injective]
    exact hdegree
  have h := complex_orthogonality n (q.map f) hQ
  unfold moment at h
  rw [← hL] at h
  have heval (x : ℝ) (P : ℝ[X]) : (P.map f).eval (x : ℂ) = f (P.eval x) := by
    exact P.eval_map_apply f x
  have heq : (fun x : ℝ => (L.map f).eval (x : ℂ) * (q.map f).eval (x : ℂ)) =
      fun x : ℝ => f (L.eval x * q.eval x) := by
    funext x
    rw [heval, heval, map_mul]
  rw [heq] at h
  have hint : IntervalIntegrable (fun x : ℝ => f (L.eval x * q.eval x)) volume 0 1 :=
    (Complex.continuous_ofReal.comp (L.continuous.mul q.continuous)).intervalIntegrable 0 1
  have hre := congrArg Complex.re h
  change RCLike.re (∫ x : ℝ in 0..1, f (L.eval x * q.eval x)) = Complex.re 0 at hre
  rw [← intervalIntegral.intervalIntegral_re hint] at hre
  change (∫ x : ℝ in 0..1, Complex.re (f (L.eval x * q.eval x))) = Complex.re 0 at hre
  change (∫ x : ℝ in 0..1, ((L.eval x * q.eval x : ℝ) : ℂ).re) = Complex.re 0 at hre
  simpa only [L, Complex.ofReal_re, Complex.zero_re] using hre


end NativeCircleGaussOrthogonality

open Finset Polynomial MeasureTheory Set
open scoped Interval
open NativeCircleGaussNodes NativeCircleGaussOrthogonality

namespace NativeCircleGaussRule

/-- Integration of real polynomials over the unit interval is linear. -/
def unitIntegral : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∫ x : ℝ in 0..1, P.eval x
  map_add' P Q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add (P.continuous.intervalIntegrable 0 1)
      (Q.continuous.intervalIntegrable 0 1)
  map_smul' a P := by
    simp only [smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply, smul_eq_mul]
    exact intervalIntegral.integral_const_mul _ _

private def lagrangeWeight {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  unitIntegral (Lagrange.basis univ r i)

private theorem integrate_interpolant {n : ℕ} (r : Fin n → ℝ) (y : Fin n → ℝ) :
    unitIntegral (Lagrange.interpolate univ r y) = ∑ i, y i * lagrangeWeight r i := by
  rw [Lagrange.interpolate_apply, map_sum]
  simp only [← smul_eq_C_mul, map_smul, smul_eq_mul, lagrangeWeight]

private theorem degree_quotient {P Q : ℝ[X]} {n : ℕ} (hQ : Q.Monic)
    (hQd : Q.degree = (n : WithBot ℕ)) (hPd : P.degree < ((2*n : ℕ) : WithBot ℕ)) :
    (P /ₘ Q).degree < (n : WithBot ℕ) := by
  by_cases h : P.degree < Q.degree
  · simp [(divByMonic_eq_zero_iff hQ).mpr h]
  · have hq0 : P /ₘ Q ≠ 0 := fun hz => h ((divByMonic_eq_zero_iff hQ).mp hz)
    have hP0 : P ≠ 0 := fun hz => h (by simp [hz,hQd])
    have heq := degree_add_divByMonic hQ (le_of_not_gt h)
    rw [hQd, degree_eq_natDegree hq0, degree_eq_natDegree hP0, ← Nat.cast_add] at heq
    rw [degree_eq_natDegree hP0] at hPd
    rw [degree_eq_natDegree hq0]
    norm_cast at heq hPd ⊢
    omega

private theorem gauss_eval {n : ℕ} (r : Fin n → ℝ) (hmono : StrictMono r)
    (hroot : ∀ i, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval (r i) = 0)
    (P : ℝ[X]) (hP : P.degree < ((2*n : ℕ) : WithBot ℕ)) :
    unitIntegral P = ∑ i, lagrangeWeight r i * P.eval (r i) := by
  let L := (shiftedLegendre n).map (Int.castRingHom ℝ)
  have hL : L.degree = (n : WithBot ℕ) := by
    unfold L
    rw [degree_map_eq_of_injective Int.cast_injective, degree_shiftedLegendre]
  have hL0 : L ≠ 0 := by intro h; simp [h] at hL
  let Q := L * C L.leadingCoeff⁻¹
  have hQ : Q.Monic := monic_mul_leadingCoeff_inv hL0
  have hQd : Q.degree = (n : WithBot ℕ) := by
    unfold Q
    rw [degree_mul, degree_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hL0)), add_zero, hL]
  let q := P /ₘ Q
  let m := P %ₘ Q
  have hq := degree_quotient hQ hQd hP
  have hm : m.degree < (n : WithBot ℕ) := by
    rw [← hQd]
    exact degree_modByMonic_lt P hQ
  have hoff : unitIntegral (Q*q) = 0 := by
    change (∫ x : ℝ in 0..1, (Q*q).eval x) = 0
    have h := shifted_legendre_orthogonal n q hq
    simp only [Q, eval_mul, eval_C]
    calc
      (∫ x : ℝ in 0..1, (L.eval x * L.leadingCoeff⁻¹) * q.eval x) =
          ∫ x : ℝ in 0..1, L.leadingCoeff⁻¹ * (L.eval x * q.eval x) := by
        congr 1
        funext x
        ring
      _ = 0 := by rw [intervalIntegral.integral_const_mul, h, mul_zero]
  have hins : Set.InjOn r ↑(univ : Finset (Fin n)) := hmono.injective.injOn
  have hmd : m.degree < (↑((univ : Finset (Fin n)).card) : WithBot ℕ) := by
    simpa only [card_univ, Fintype.card_fin] using hm
  have hmvals (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : m.eval (r i) = P.eval (r i) := by
    have hz : Q.eval (r i) = 0 := by
      change (L * C L.leadingCoeff⁻¹).eval (r i) = 0
      have hroot' : L.eval (r i) = 0 := hroot i
      rw [eval_mul,hroot',zero_mul]
    have he := congrArg (Polynomial.eval (r i)) (modByMonic_add_div P Q)
    change (m+Q*q).eval _ = _ at he
    simpa only [eval_add, eval_mul, hz, zero_mul, add_zero] using he
  have heq : m = Lagrange.interpolate univ r (fun i => P.eval (r i)) :=
    Lagrange.eq_interpolate_of_eval_eq (fun i => P.eval (r i)) hins hmd hmvals
  calc
    unitIntegral P = unitIntegral (m+Q*q) := by rw [modByMonic_add_div]
    _ = unitIntegral m := by rw [map_add,hoff,add_zero]
    _ = ∑ i, lagrangeWeight r i * P.eval (r i) := by
      rw [heq, integrate_interpolant]
      simp only [mul_comm]

/-- With n shifted Legendre nodes, Gaussian weights are strictly positive
and integrate every polynomial of degree at most 2n-1 exactly. -/
private theorem positive_gauss_rule (n : ℕ) :
    ∃ (r : Fin n → ℝ) (w : Fin n → ℝ), StrictMono r ∧
      (∀ i, r i ∈ Ioo (0:ℝ) 1 ∧ 0 < w i) ∧
      ∀ P : ℝ[X], P.degree < ((2*n : ℕ) : WithBot ℕ) →
        unitIntegral P = ∑ i, w i * P.eval (r i) := by
  obtain ⟨r,hmono,hr⟩ := shifted_legendre_interior_nodes n
  have hGauss := gauss_eval r hmono (fun i => (hr i).2)
  refine ⟨r,lagrangeWeight r,hmono,fun i => ⟨(hr i).1,?_⟩,hGauss⟩
  let ell := Lagrange.basis univ r i
  have hins : Set.InjOn r ↑(univ : Finset (Fin n)) := hmono.injective.injOn
  have hevals (j : Fin n) : ell.eval (r j) = if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact Lagrange.eval_basis_self hins (mem_univ i)
    · simp [ell,Lagrange.eval_basis_of_ne e (mem_univ _),e]
  have hd := Lagrange.degree_basis hins (mem_univ i)
  have hd2 : (ell^2).degree < ((2*n : ℕ) : WithBot ℕ) := by
    rw [degree_pow]
    change (2 : ℕ) • ell.degree < _
    rw [show ell.degree = ((n-1 : ℕ) : WithBot ℕ) by simpa using hd]
    rw [two_nsmul, ← Nat.cast_add]
    norm_cast
    have := i.isLt
    omega
  have hid := hGauss (ell^2) hd2
  simp only [eval_pow, hevals] at hid
  rw [sum_eq_single i] at hid
  · simp only [ite_true, one_pow, mul_one] at hid
    rw [← hid]
    change 0 < ∫ x : ℝ in 0..1, (ell^2).eval x
    simp only [eval_pow]
    apply intervalIntegral.integral_pos (by norm_num) (ell.continuous.pow 2).continuousOn
    · intro x _
      exact sq_nonneg _
    · refine ⟨r i,Ioo_subset_Icc_self (hr i).1,?_⟩
      change 0 < (ell.eval (r i))^2
      rw [hevals, ite_eq_left rfl]
      norm_num
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hni
    exact (hni (mem_univ i)).elim


end NativeCircleGaussRule

open Finset MeasureTheory
open scoped Interval
open PrimeLocalCircle

namespace NativeCircleUniformMoments

private theorem sum_even_terms {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ range (n+1), if j%2=0 then f j else 0) =
      ∑ j ∈ range (n/2+1), f (2*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : (n+1)%2=0
    · have hdiv : (n+1)/2=n/2+1 := by omega
      have hidx : n+1=2*(n/2+1) := by omega
      rw [ite_eq_left h, hdiv]
      conv_rhs => rw [sum_range_succ]
      exact congrArg (fun x => (∑ j ∈ range (n/2+1), f (2*j)) + f x) hidx
    · have hdiv : (n+1)/2=n/2 := by omega
      rw [ite_eq_right h, hdiv, add_zero]

private theorem centered_power_average (j : ℕ) :
    (1/2 : ℝ) * (∫ u : ℝ in (-1)..1, u^j) = if j%2=0 then 1/(j+1:ℝ) else 0 := by
  rw [integral_pow]
  by_cases h : j%2=0
  · have he : j=2*(j/2) := by omega
    have hev : (-1:ℝ)^j = 1 := by
      conv_lhs => rw [he]
      simp [pow_mul]
    have hneg : (-1:ℝ)^(j+1) = -1 := by
      rw [pow_succ,hev,one_mul]
    rw [ite_eq_left h, hneg, one_pow]
    ring
  · have he : j+1=2*((j+1)/2) := by omega
    have hneg : (-1:ℝ)^(j+1)=1 := by
      conv_lhs => rw [he]
      simp [pow_mul]
    rw [ite_eq_right h, hneg, one_pow, sub_self, zero_div, mul_zero]

/-- The rational moment formula is the actual expectation under the
uniform affine law on the prescribed interval. -/
theorem raw_moment_integral (k : ℕ) :
    (nativeTargetMoment k : ℝ) =
      (1/2 : ℝ) * (∫ u : ℝ in (-1)..1, ((4+√(7:ℝ)*u)/8)^k) := by
  let A : ℝ := 4/8
  let B : ℝ := √(7:ℝ)/8
  let c (j : ℕ) := B^j*A^(k-j)*(k.choose j : ℝ)
  have hPoly :
      (fun u : ℝ => ((4+√(7:ℝ)*u)/8)^k) =
      fun u : ℝ => ∑ j ∈ range (k+1), c j * u^j := by
    funext u
    have hu : (4+√(7:ℝ)*u)/8 = B*u+A := by unfold A B; ring
    rw [hu, add_pow]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    unfold c
    ring
  have hint (j : ℕ) (_ : j ∈ range (k+1)) :
      IntervalIntegrable (fun u : ℝ => c j*u^j) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow j)).intervalIntegrable (-1) 1
  rw [hPoly, intervalIntegral.integral_finsetSum hint, mul_sum]
  simp_rw [intervalIntegral.integral_const_mul, mul_left_comm (1/2 : ℝ), centered_power_average]
  have hsum (j : ℕ) :
      c j * (if j%2=0 then 1/(j+1:ℝ) else 0) =
      if j%2=0 then c j * (1/(j+1:ℝ)) else 0 := by
    split <;> simp
  simp_rw [hsum]
  rw [sum_even_terms]
  unfold nativeTargetMoment
  push_cast [Rat.cast_sum, Rat.cast_div]
  apply sum_congr rfl
  intro j hj
  have hjk : 2*j ≤ k := by have := mem_range.mp hj; omega
  have hsq : √(7:ℝ)^2 = 7 := Real.sq_sqrt (by norm_num)
  have hB : B^(2*j) = (7:ℝ)^j / 8^(2*j) := by
    unfold B
    rw [div_pow]
    congr 1
    rw [pow_mul, hsq]
  have ht : (8:ℝ)^(2*j) * 8^(k-2*j) = 8^k := by
    rw [← pow_add,Nat.add_sub_of_le hjk]
  unfold c A
  rw [hB, div_pow]
  have hn : (2*(j:ℝ)+1) ≠ 0 := by positivity
  have h8 : (8:ℝ)^(2*j) ≠ 0 := by positivity
  have h8' : (8:ℝ)^(k-2*j) ≠ 0 := by positivity
  rw [← ht]
  field_simp [hn,h8,h8']


end NativeCircleUniformMoments

open Finset Polynomial

namespace NativeCircleInterpolation

variable {F : Type*} [Field F] {n : ℕ}

/-- The moment functional on polynomials represented by their first n coefficients. -/
def momentFunctional (mom : Fin n → F) : F[X] →ₗ[F] F where
  toFun P := ∑ k : Fin n, P.coeff k * mom k
  map_add' P Q := by
    simp only [coeff_add,add_mul,sum_add_distrib]
  map_smul' a P := by
    simp only [smul_eq_C_mul,coeff_C_mul,RingHom.id_apply,smul_eq_mul,mul_assoc,mul_sum]

/-- The weights are the target averages of the Lagrange basis. -/
def weight (mom : Fin n → F) (x : Fin n → F) (i : Fin n) : F :=
  momentFunctional mom (Lagrange.basis univ x i)

private theorem moment_on_monomial (mom : Fin n → F) (k : Fin n) :
    momentFunctional mom ((X : F[X])^k.val) = mom k := by
  change (∑ j : Fin n, ((X : F[X])^k.val).coeff j * mom j) = _
  rw [sum_eq_single k]
  · simp
  · intro j _ h
    have hne : j.val ≠ k.val := fun e => h (Fin.ext e)
    simp [coeff_X_pow,hne]
  · intro h
    exact (h (mem_univ k)).elim

/-- The interpolatory weights solve all raw moment equations of degree below n. -/
theorem exact_moments (mom : Fin n → F) (x : Fin n → F) (hx : Function.Injective x) (k : Fin n) :
    (∑ i, weight mom x i * x i^k.val) = mom k := by
  have hdeg : ((X : F[X])^k.val).degree < (↑((univ : Finset (Fin n)).card) : WithBot ℕ) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast k.isLt
  have he := Lagrange.eq_interpolate hx.injOn hdeg
  have ha := congrArg (momentFunctional mom) he
  rw [moment_on_monomial, Lagrange.interpolate_apply, map_sum] at ha
  calc
    (∑ i, weight mom x i * x i^k.val) =
        ∑ i, x i^k.val * weight mom x i := by
      apply sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = mom k := by
      simpa only [← smul_eq_C_mul,map_smul,smul_eq_mul,eval_pow,eval_X,weight] using ha.symm


end NativeCircleInterpolation

open Finset Polynomial

namespace NativeCircleWeightContinuity

open NativeCircleInterpolation

private theorem continuousAt_sum {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (x : X)
    (hf : ∀ j ∈ s, ContinuousAt (f j) x) :
    ContinuousAt (fun y => ∑ j ∈ s, f j y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (continuousAt_const (y := (0:ℝ)))
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hf j (mem_insert_self _ _)).add (ih (fun k hk => hf k (mem_insert_of_mem hk)))

private theorem continuousAt_product_coeff {ι : Type*} [DecidableEq ι] {n : ℕ}
    (s : Finset ι) (P : ι → (Fin n → ℝ) → ℝ[X]) (x : Fin n → ℝ)
    (hP : ∀ j ∈ s, ∀ k, ContinuousAt (fun y => (P j y).coeff k) x) (k : ℕ) :
    ContinuousAt (fun y => (∏ j ∈ s, P j y).coeff k) x := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using (continuousAt_const (y := (1 : ℝ[X]).coeff k))
  | @insert j s hj ih =>
    have hi := ih (fun m hm => hP m (mem_insert_of_mem hm))
    have hj' := hP j (mem_insert_self _ _)
    simp only [prod_insert hj,coeff_mul]
    apply continuousAt_sum
    intro a ha
    exact (hj' a.1).mul (hi a.2)

private theorem continuousAt_basis_coeff {n : ℕ} (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) (k : ℕ) :
    ContinuousAt (fun y => (Lagrange.basis univ y i).coeff k) x := by
  unfold Lagrange.basis
  apply continuousAt_product_coeff
  intro j hj m
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  have hi : ContinuousAt (fun y : Fin n → ℝ => y i) x := (continuous_apply i).continuousAt
  have hjc : ContinuousAt (fun y : Fin n → ℝ => y j) x := (continuous_apply j).continuousAt
  have hinv : ContinuousAt (fun y : Fin n → ℝ => (y i-y j)⁻¹) x :=
    (hi.sub hjc).inv₀ (sub_ne_zero.mpr (fun h => hij (hx h)))
  have hC : ContinuousAt (fun y : Fin n → ℝ => (C (y j)).coeff m) x := by
    by_cases hm : m=0
    · subst m
      simpa only [coeff_C_zero] using hjc
    · simpa only [coeff_C,ite_eq_right hm] using (continuousAt_const (y := (0:ℝ)))
  simp only [Lagrange.basisDivisor,coeff_C_mul,coeff_sub]
  exact hinv.mul (continuousAt_const.sub hC)

/-- At any set of distinct real nodes, all the interpolatory weights depend
continuously on those nodes. -/
theorem continuousAt_weight {n : ℕ} (mom : Fin n → ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (i : Fin n) :
    ContinuousAt (fun y => weight mom y i) x := by
  change ContinuousAt (fun y => ∑ j : Fin n, (Lagrange.basis univ y i).coeff j * mom j) x
  apply continuousAt_sum
  intro j _
  exact (continuousAt_basis_coeff x hx i j.val).mul continuousAt_const

/-- The interpolatory weight calculated rationally agrees with its real
value at the same nodes and moments. -/
theorem weight_cast {n : ℕ} (mom x : Fin n → ℚ) (i : Fin n) :
    ((weight mom x i : ℚ) : ℝ) = weight (fun j => (mom j : ℝ)) (fun j => (x j : ℝ)) i := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have hmap : (Lagrange.basis univ x i).map f = Lagrange.basis univ (fun j => f (x j)) i := by
    unfold Lagrange.basis
    rw [Polynomial.map_prod]
    apply prod_congr rfl
    intro j _
    simp only [Lagrange.basisDivisor, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_sub,Polynomial.map_X, map_inv₀, map_sub]
  change f (∑ j : Fin n, (Lagrange.basis univ x i).coeff j * mom j) =
    ∑ j : Fin n, (Lagrange.basis univ (fun k => f (x k)) i).coeff j * f (mom j)
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul, ← hmap, coeff_map]


end NativeCircleWeightContinuity

open Finset Polynomial MeasureTheory Set
open scoped Interval
open PrimeLocalCircle NativeCircleUniformMoments
open NativeCircleGaussRule NativeCircleInterpolation

namespace NativeCircleGaussTarget

/-- The affine image of the unit interval is the prescribed support. -/
def affine (x : ℝ) : ℝ := (4+√(7:ℝ)*(2*x-1))/8

/-- Membership in the open support of the native circle target law. -/
def interior (x : ℝ) : Prop := (8*x-4)^2 < 7

theorem interior_subset_unit {x : ℝ} (hx : interior x) : 0 < x ∧ x < 1 := by
  unfold interior at hx
  constructor
  · by_contra h
    have hn := le_of_not_gt h
    nlinarith [mul_nonneg (neg_nonneg.mpr hn) (by linarith : 0 ≤ 4-8*x)]
  · by_contra h
    have hn := le_of_not_gt h
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (by linarith : 0 ≤ 8*x+4)]

theorem interior_open : IsOpen {x : ℝ | interior x} :=
  isOpen_lt (((continuous_const.mul continuous_id).sub continuous_const).pow 2) continuous_const

private theorem affine_strictMono : StrictMono affine := by
  intro x y hxy
  have hs : 0 < √(7 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold affine
  have hm := mul_lt_mul_of_pos_left (show 2*x-1 < 2*y-1 by linarith) hs
  linarith only [hm]

private theorem affine_interior {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : interior (affine x) := by
  unfold affine interior
  have harg : 8*((4+√(7:ℝ)*(2*x-1))/8)-4 = √(7:ℝ)*(2*x-1) := by ring
  rw [harg,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hx' := hx.1
  have hx'' := hx.2
  nlinarith [mul_pos hx' (sub_pos.mpr hx'')]

private theorem moment_on_affine_unit_interval (k : ℕ) :
    (nativeTargetMoment k : ℝ) = (∫ t : ℝ in 0..1, (affine t)^k) := by
  rw [raw_moment_integral]
  have h := intervalIntegral.integral_comp_mul_add
    (f := fun u : ℝ => ((4+√(7:ℝ)*u)/8)^k) (a := 0) (b := 1)
    (c := 2) (by norm_num : (2:ℝ) ≠ 0) (-1)
  norm_num [smul_eq_mul] at h
  simpa only [affine, sub_eq_add_neg, one_div] using h.symm

private theorem momentFunctional_eq_affine_integral {n : ℕ} (P : ℝ[X])
    (hP : P.natDegree < n) :
    momentFunctional (fun k : Fin n => (nativeTargetMoment k.val : ℝ)) P =
      ∫ t : ℝ in 0..1, P.eval (affine t) := by
  have hAffine : Continuous affine := by unfold affine; fun_prop
  simp_rw [eval_eq_sum_range' hP]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, ← moment_on_affine_unit_interval]
    change (∑ k : Fin n, P.coeff k.val * (nativeTargetMoment k.val : ℝ)) = _
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ => P.coeff k * (nativeTargetMoment k : ℝ)) n
  · intro j hj
    exact (continuous_const.mul (hAffine.pow j)).intervalIntegrable 0 1

/-- There are n distinct nodes in the prescribed open interval at which the
interpolatory weights for the actual target moments are strictly positive. -/
theorem positive_target_weights (n : ℕ) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧ ∀ i,
      interior (x i) ∧ 0 < weight (fun k : Fin n => (nativeTargetMoment k.val : ℝ)) x i := by
  obtain ⟨r,w,hr,hpos,hGauss⟩ := positive_gauss_rule n
  let x := affine ∘ r
  have hx : Function.Injective x := affine_strictMono.injective.comp hr.injective
  refine ⟨x,hx,fun i => ⟨affine_interior (hpos i).1,?_⟩⟩
  let Q := Lagrange.basis univ x i
  have hQ := Lagrange.degree_basis hx.injOn (mem_univ i)
  have hn : 0 < n := i.isLt.pos
  have hQdeg : Q.natDegree < n := by
    have hEq : Q.natDegree = n-1 := natDegree_eq_of_degree_eq_some (by simpa using hQ)
    omega
  let T : ℝ[X] := C ((4-√(7:ℝ))/8) + C ((2*√(7:ℝ))/8)*X
  have hT : T.natDegree ≤ 1 := by
    unfold T
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_mul_le.trans
      simp
  have hTe (t : ℝ) : T.eval t = affine t := by
    simp only [T,affine,eval_add,eval_mul,eval_C,eval_X]
    ring
  have hcomp : (Q.comp T).degree < ((2*n : ℕ) : WithBot ℕ) := by
    have hNat := natDegree_comp_le (p := Q) (q := T)
    have hNat' := hNat.trans (Nat.mul_le_mul_left _ hT)
    rw [Nat.mul_one] at hNat'
    exact (degree_le_natDegree (p := Q.comp T)).trans_lt (by exact_mod_cast (show (Q.comp T).natDegree < 2*n by omega))
  have hGauss' := hGauss (Q.comp T) hcomp
  change (∫ t : ℝ in 0..1, (Q.comp T).eval t) = _ at hGauss'
  simp_rw [eval_comp,hTe] at hGauss'
  change (∫ t : ℝ in 0..1, Q.eval (affine t)) = ∑ j, w j * Q.eval (x j) at hGauss'
  have hsum : (∑ j, w j * Q.eval (x j)) = w i := by
    rw [sum_eq_single i]
    · have hi : Q.eval (x i) = 1 := Lagrange.eval_basis_self hx.injOn (mem_univ i)
      rw [hi,mul_one]
    · intro j _ hji
      have hj : Q.eval (x j) = 0 :=
        Lagrange.eval_basis_of_ne hji.symm (mem_univ j)
      rw [hj,mul_zero]
    · intro hin
      exact (hin (mem_univ i)).elim
  change 0 < momentFunctional (fun k : Fin n => (nativeTargetMoment k.val : ℝ)) Q
  rw [momentFunctional_eq_affine_integral Q hQdeg,hGauss',hsum]
  exact (hpos i).2


end NativeCircleGaussTarget

open Finset
open NativeMomentPopulations PrimeLocalCircle

namespace NativeCircleWeightPopulation

/-- Positive rational quadrature weights with all denominators prime to p
can be cleared to an exact positive population whose size avoids p. -/
theorem population_of_positive_local_weights (p : ℕ) (hp : p.Prime) {n d : ℕ}
    (x w : Fin n → ℚ) (hx : ∀ i, InteriorNative (x i)) (hw : ∀ i, 0 < w i)
    (hwlocal : ∀ i, w i ∈ localRationals p hp)
    (hexact : ∀ k ≤ d, (∑ i, w i * x i^k) = nativeTargetMoment k) :
    ∃ N ∈ addressCounts d, 0 < N ∧ ¬ p ∣ N := by
  classical
  let D := ∏ i, (w i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (w i).pos
  have hpD : ¬p ∣ D := by
    intro hh
    obtain ⟨i, _, h⟩ := (hp.prime.dvd_finsetProd_iff (fun j : Fin n => (w j).den)).mp hh
    exact hwlocal i h
  let m (i : Fin n) := (w i).num.toNat * (D/(w i).den)
  have hscaled (i : Fin n) : (m i : ℚ) = (D : ℚ) * w i := by
    have hden : (w i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (w j).den) (mem_univ i)
    have hden0 : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_nz
    have hnum0 := (Rat.num_pos.mpr (hw i)).le
    have hcast : (((w i).num.toNat : ℕ) : ℚ) = ((w i).num : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hnum0)
    have hdiv : ((D/(w i).den : ℕ) : ℚ) * ((w i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hden
    have hdiv' := (eq_div_iff hden0).mpr hdiv
    simp only [m,Nat.cast_mul,hcast,hdiv']
    conv_rhs => rw [← Rat.num_div_den (w i)]
    ring
  have hw1 : ∑ i, w i = 1 := by
    have h := hexact 0 (Nat.zero_le d)
    simp only [pow_zero,mul_one] at h
    rw [h]
    norm_num [nativeTargetMoment,Finset.sum_range_succ]
  have hm : ∑ i, m i = D := by
    exact_mod_cast (show (∑ i, (m i : ℚ)) = (D : ℚ) by
      simp only [hscaled,← mul_sum,hw1,mul_one])
  let xs := (List.ofFn fun i => List.replicate (m i) (x i)).flatten
  have hlen : xs.length = D := by
    simp only [xs, List.length_flatten, List.map_ofFn, Function.comp_apply, List.length_replicate,
      List.sum_ofFn, hm]
  have hxs : HasMoments d xs := by
    refine ⟨?_,?_⟩
    · intro y hy
      rcases List.mem_flatten.mp hy with ⟨ys,hys,hy⟩
      rcases List.mem_ofFn.mp hys with ⟨i,rfl⟩
      exact ((List.mem_replicate.mp hy).2 ▸ hx i)
    · intro k hk
      simp only [xs,List.map_flatten,List.sum_flatten,List.map_ofFn,Function.comp_apply,
        List.map_replicate,List.sum_replicate,List.sum_ofFn,nsmul_eq_mul]
      rw [show (List.ofFn (fun i => List.replicate (m i) (x i))).flatten.length = D from hlen]
      simp only [hscaled, mul_assoc, ← mul_sum, hexact k hk]
  exact ⟨D,⟨xs,hlen,hxs⟩,hD,hpD⟩


end NativeCircleWeightPopulation

namespace NativeCircleResidueDensity

/-- A rational aperture can approximate any interior real aperture while
its numerator and denominator lie in two prescribed congruence classes. -/
theorem approximate_mod_class (M : ℕ) (hM : 0 < M) (a₀ b₀ : ℕ)
    {x ε : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hε : 0 < ε) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a ≡ a₀ [MOD M] ∧ b ≡ b₀ [MOD M] ∧
      |(a : ℝ)/(b : ℝ)-x| < ε := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨k, hk⟩ := exists_nat_gt (max ((M : ℝ)/x) ((M : ℝ)/ε))
  let b : ℕ := b₀+M*k
  have hb : (k : ℝ) ≤ b := by
    exact_mod_cast (show k ≤ b from
      (Nat.le_mul_of_pos_left k hM).trans (Nat.le_add_left _ _))
  have hbx : (M : ℝ)/x < b := (lt_of_le_of_lt (le_max_left _ _) hk).trans_le hb
  have hbε : (M : ℝ)/ε < b := (lt_of_le_of_lt (le_max_right _ _) hk).trans_le hb
  have hb0 : (0 : ℝ) < b := (by positivity : (0 : ℝ) < M/x).trans hbx
  let z : ℝ := ((b : ℝ)*x-a₀)/M
  let A : ℤ := a₀+(M : ℤ)*⌊z⌋
  have hAval : (A : ℝ) = a₀+(M : ℝ)*(⌊z⌋ : ℤ) := by
    simp only [A, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hl := Int.floor_le z
  have hh := Int.lt_floor_add_one z
  have hl' := (le_div_iff₀ hMR).mp hl
  have hh' := (div_lt_iff₀ hMR).mp hh
  have hA_le : (A : ℝ) ≤ (b : ℝ)*x := by
    rw [hAval]
    dsimp only [z] at hl' 
    linarith only [hl']
  have hA_gt : (b : ℝ)*x-M < (A : ℝ) := by
    rw [hAval]
    dsimp only [z] at hh'
    linarith only [hh']
  have hA0R : (0 : ℝ) < A := by
    have h := (div_lt_iff₀ hx0).mp hbx
    linarith only [h,hA_gt]
  have hA0 : (0 : ℤ) < A := by exact_mod_cast hA0R
  let a := A.toNat
  have haCast : (a : ℤ) = A := Int.toNat_of_nonneg hA0.le
  have haCastR : (a : ℝ) = (A : ℝ) := by exact_mod_cast haCast
  have ha0 : 0 < a := by exact_mod_cast haCastR ▸ hA0R
  have hbound : (A : ℝ) < b := hA_le.trans_lt (by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx1 hb0)
  have hab : a < b := by exact_mod_cast (haCastR.symm ▸ hbound)
  have haMod : a ≡ a₀ [MOD M] := by
    apply Int.natCast_modEq_iff.mp
    rw [haCast, Int.modEq_iff_dvd]
    change (M : ℤ) ∣ (a₀ : ℤ)-((a₀ : ℤ)+M*⌊z⌋)
    refine ⟨-⌊z⌋, by ring⟩
  have hbMod : b ≡ b₀ [MOD M] := by
    change (b₀+M*k) % M = b₀ % M
    simp
  have hdiv : (a : ℝ)/(b : ℝ) ≤ x := by
    apply (div_le_iff₀ hb0).mpr
    simpa only [haCastR,mul_comm] using hA_le
  refine ⟨a,b,ha0,hab,haMod,hbMod,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hdiv),neg_sub,
    sub_lt_iff_lt_add, ← sub_lt_iff_lt_add']
  apply (lt_div_iff₀ hb0).mpr
  have h := (div_lt_iff₀ hε).mp hbε
  rw [haCastR]
  linarith only [h, hA_gt]


end NativeCircleResidueDensity

open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
open NativeCircleResidueDensity PrimeLocalCircle PrimeLocalCircle


namespace NativeCircleApertureApproximation

def speed (t : ℝ) : ℝ := (1-t^2)/(1+t^2)

theorem speed_continuous : Continuous speed :=
  (continuous_const.sub (continuous_id.pow 2)).div
    (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity)

theorem exists_real_aperture {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ speed t = r := by
  have hd : 0 < 1+r := by linarith
  have hn : 0 < (1-r)/(1+r) := div_pos (sub_pos.mpr hr1) hd
  let t := √((1-r)/(1+r))
  have ht0 : 0 < t := Real.sqrt_pos.2 hn
  have hsq : t^2 = (1-r)/(1+r) := Real.sq_sqrt hn.le
  have hsq_lt : t^2 < 1 := by
    rw [hsq, div_lt_iff₀ hd]
    linarith
  have ht1 : t < 1 := by
    nlinarith only [hsq_lt, sq_nonneg (t-1)]
  refine ⟨t,ht0,ht1,?_⟩
  unfold speed
  apply (div_eq_iff (by positivity : (1+t^2 : ℝ) ≠ 0)).mpr
  rw [hsq]
  field_simp [hd.ne']
  ring

theorem clock_native {a b : ℕ} (ha : 0 < a) (hab : a < b) : Native (clock a b) := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let a' := a/g
  let b' := b/g
  have ha' : a'*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb' : b'*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hmul : a'*g < b'*g := by simpa only [ha',hb'] using hab
  have hlt : a' < b' := Nat.lt_of_mul_lt_mul_right hmul
  have hc : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨a',b',Nat.zero_lt_of_lt hlt,hlt.le,hc,?_⟩
  calc
    clock a b = clock (a'*g) (b'*g) := by rw [ha',hb']
    _ = clock a' b' := by
      unfold clock
      push_cast
      rw [mul_pow,mul_pow,← sub_mul,← add_mul]
      exact mul_div_mul_right _ _ (pow_ne_zero 2 (by exact_mod_cast hg.ne'))

theorem cast_clock {a b : ℕ} (hb : 0 < b) :
    (clock a b : ℝ) = speed ((a:ℝ)/b) := by
  unfold clock speed
  push_cast
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hden : (0:ℝ) < (b:ℝ)^2+(a:ℝ)^2 := by positivity
  field_simp [hbr.ne', hden.ne']

/-- Close native circle speeds are available in every residue of a
homogeneous parameter whose circle denominator is a unit. -/
theorem approximate_speed_in_residue (p : ℕ) [Fact p.Prime]
    (a₀ b₀ : ZMod p) (hunit : b₀^2+a₀^2 ≠ 0)
    {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ x : localRationals p Fact.out, Native x ∧
      |((x : ℚ) : ℝ) - r| < ε ∧ reduce x = (b₀^2-a₀^2)/(b₀^2+a₀^2) := by
  obtain ⟨t,ht0,ht1,ht⟩ := exists_real_aperture hr0 hr1
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp speed_continuous.continuousAt ε hε
  have hp : p.Prime := Fact.out
  obtain ⟨a,b,ha,hab,hacon,hbcon,htclose⟩ :=
    approximate_mod_class p hp.pos a₀.val b₀.val ht0 ht1 hδ
  have haR : (a : ZMod p) = a₀ :=
    ((ZMod.natCast_eq_natCast_iff a a₀.val p).mpr hacon).trans (ZMod.natCast_zmod_val a₀)
  have hbR : (b : ZMod p) = b₀ :=
    ((ZMod.natCast_eq_natCast_iff b b₀.val p).mpr hbcon).trans (ZMod.natCast_zmod_val b₀)
  let num := (b:ℤ)^2-(a:ℤ)^2
  let den := b^2+a^2
  have hden : ¬p ∣ den := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff den p).mpr hd
    exact hunit (by simpa only [den,Nat.cast_add,Nat.cast_pow,haR,hbR] using hz)
  have hratio : clock a b = (num : ℚ)/den := by
    simp only [clock, num, den, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Nat.cast_add, Nat.cast_pow]
  have hlocal : clock a b ∈ localRationals p hp := by
    have hd := Rat.den_dvd num (den : ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast,← hratio] at hd
    intro he
    exact hden (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr he).trans hd))
  let x : localRationals p Fact.out := ⟨clock a b,hlocal⟩
  refine ⟨x,clock_native ha hab,?_,?_⟩
  · have hdist : dist ((a : ℝ)/b) t < δ := by rw [Real.dist_eq]; exact htclose
    have h := hclose hdist
    rw [Real.dist_eq,ht] at h
    change |(clock a b : ℝ)-r| < ε
    rw [cast_clock (ha.trans hab)]
    exact h
  · rw [reduce_of_ratio x num den hden hratio]
    simp only [num,den,Nat.cast_pow,Nat.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_natCast,haR,hbR]


end NativeCircleApertureApproximation

end

end D5.S3.Quantum.AURICOmega.NativeClock
