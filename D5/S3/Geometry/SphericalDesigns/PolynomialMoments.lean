/- GID: D5/S3/Geometry/SphericalDesigns/PolynomialMoments
   generality: G
   mirror-B: D5/B/S3/Geometry/SphericalDesigns/PolynomialMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directional moments determine every polynomial average of bounded total degree. -/

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.MvPolynomial

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace D5.S3.Geometry.SphericalDesigns.PolynomialMoments


open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The homogeneous linear polynomial with coefficient vector `a`. -/
def linearForm (a : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ i, a i • X i

private theorem linearForm_pow_expansion (a : ι → ℝ) (k : ℕ) :
    linearForm a ^ k =
      ∑ d ∈ Finset.univ.finsuppAntidiag k,
        monomial d ((d.multinomial : ℝ) * d.prod (fun i e ↦ a i ^ e)) := by
  classical
  ext d
  rw [linearForm, coeff_linearCombination_X_pow_of_fintype, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_finsuppAntidiag',
    Finset.subset_univ, and_true]

/-- A coordinate monomial is in the span of powers of linear forms of its own degree. -/
theorem monomial_mem_span_powers (d : ι →₀ ℕ) :
    monomial d (1 : ℝ) ∈ Submodule.span ℝ
      (Set.range fun a : ι → ℝ ↦ linearForm a ^ (d.sum fun _ e ↦ e)) := by
  classical
  by_contra h
  obtain ⟨L, hLd, hL⟩ := Submodule.exists_le_ker_of_notMem h
  let k : ℕ := d.sum fun _ e ↦ e
  let degrees : Finset (ι →₀ ℕ) := Finset.univ.finsuppAntidiag k
  let q : MvPolynomial ι ℝ :=
    ∑ e ∈ degrees, monomial e ((e.multinomial : ℝ) * L (monomial e 1))
  have hq : q = 0 := by
    apply MvPolynomial.funext
    intro a
    have ha : L (linearForm a ^ k) = 0 :=
      hL (Submodule.subset_span ⟨a, rfl⟩)
    rw [linearForm_pow_expansion, map_sum] at ha
    simp only [q, map_sum, map_zero, eval_monomial]
    convert ha using 1
    apply Finset.sum_congr rfl
    intro e _
    have hsmul (c : ℝ) : L (monomial e c) = c * L (monomial e 1) := by
      calc
        L (monomial e c) = L (c • monomial e 1) := by simp [smul_monomial, smul_eq_mul]
        _ = c * L (monomial e 1) := by rw [map_smul, smul_eq_mul]
    rw [hsmul ((e.multinomial : ℝ) * _)]
    ring
  have hd : d ∈ degrees := Finset.mem_finsuppAntidiag'.mpr ⟨rfl, Finset.subset_univ _⟩
  have hcoeff := congrArg (fun p : MvPolynomial ι ℝ ↦ p.coeff d) hq
  simp only [q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', hd, ite_true,
    AddMonoidAlgebra.coeff_zero] at hcoeff
  have hmult : (d.multinomial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos d.support d).ne'
  exact hLd ((mul_eq_zero.mp hcoeff).resolve_left hmult)

/-- All polynomials of total degree at most `t` are spanned by the directional powers
of degrees at most `t`. -/
theorem mem_span_powers_of_totalDegree_le {t : ℕ} (p : MvPolynomial ι ℝ)
    (hp : p.totalDegree ≤ t) :
    p ∈ Submodule.span ℝ
      {q | ∃ (k : ℕ) (_ : k ≤ t) (a : ι → ℝ), q = linearForm a ^ k} := by
  classical
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro d hd
  have hk := (MvPolynomial.le_totalDegree hd).trans hp
  have hspan : Submodule.span ℝ (Set.range fun a : ι → ℝ ↦ linearForm a ^ (d.sum fun _ e ↦ e))
      ≤ Submodule.span ℝ {q | ∃ (k : ℕ) (_ : k ≤ t) (a : ι → ℝ), q = linearForm a ^ k} := by
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨_, hk, a, rfl⟩
  have hm := Submodule.smul_mem _ (p.coeff d) (hspan (monomial_mem_span_powers d))
  simpa only [smul_monomial, smul_eq_mul, mul_one] using hm

/-- Two real linear functionals agreeing on directional powers agree on every polynomial
of the same degree bound. -/
theorem linearMap_eq_of_powers {t : ℕ} (F G : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ (a : ι → ℝ) (k : ℕ), k ≤ t → F (linearForm a ^ k) = G (linearForm a ^ k))
    (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ t) : F p = G p := by
  have hs : Submodule.span ℝ
      {q | ∃ (k : ℕ) (_ : k ≤ t) (a : ι → ℝ), q = linearForm a ^ k} ≤
      LinearMap.ker (F - G) := by
    rw [Submodule.span_le]
    rintro q ⟨k, hk, a, rfl⟩
    exact sub_eq_zero.mpr (h a k hk)
  exact sub_eq_zero.mp (hs (mem_span_powers_of_totalDegree_le p hp))



variable {ι : Type*} [Fintype ι]

/-- The Euclidean unit sphere as a subtype. -/
abbrev UnitSphere (ι : Type*) [Fintype ι] :=
  Metric.sphere (0 : EuclideanSpace ℝ ι) 1

/-- Euclidean spherical surface measure, normalized to total mass one in positive dimension.

For a measurable set on the Euclidean unit sphere, `Measure.toSphere_apply'` expresses
its surface area as the ambient dimension times the volume of its radial cone in the unit ball.
This is the surface measure in the Euclidean polar-coordinate formula. -/
def roundMeasure (ι : Type*) [Fintype ι] : Measure (UnitSphere ι) :=
  let σ := (volume : Measure (EuclideanSpace ℝ ι)).toSphere
  (σ Set.univ)⁻¹ • σ

theorem roundMeasure_isProbabilityMeasure [Nonempty ι] :
    IsProbabilityMeasure (roundMeasure ι) := by
  let : NeZero (volume : Measure (EuclideanSpace ℝ ι)).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  unfold roundMeasure
  infer_instance

/-- The equal-weight mean of the values at the points of a finite set. -/
def empiricalAverage (s : Finset (UnitSphere ι)) (f : UnitSphere ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x

private def polynomialValue (p : MvPolynomial ι ℝ) (x : UnitSphere ι) : ℝ :=
  MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ ι) i) p

private theorem integrable_polynomialValue (μ : Measure (UnitSphere ι)) [IsFiniteMeasure μ]
    (p : MvPolynomial ι ℝ) : Integrable (polynomialValue p) μ := by
  have hcoord : Continuous (fun x : UnitSphere ι ↦ fun i ↦ (x : EuclideanSpace ℝ ι) i) :=
    (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_subtype_val
  exact (p.continuous_eval.comp hcoord).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def empiricalFunctional (s : Finset (UnitSphere ι)) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun p := empiricalAverage s (polynomialValue p)
  map_add' p q := by
    simp only [empiricalAverage, polynomialValue, map_add, Finset.sum_add_distrib, mul_add]
  map_smul' c p := by
    simp only [empiricalAverage, polynomialValue, MvPolynomial.smul_eval,
      ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

private def integralFunctional (μ : Measure (UnitSphere ι)) [IsFiniteMeasure μ] :
    MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, polynomialValue p x ∂μ
  map_add' p q := by
    simp only [polynomialValue, map_add]
    exact integral_add (integrable_polynomialValue μ p) (integrable_polynomialValue μ q)
  map_smul' c p := by
    simp only [polynomialValue, MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul _ _

private theorem eval_linearForm_pow (u x : EuclideanSpace ℝ ι) (k : ℕ) :
    MvPolynomial.eval (fun i ↦ x i) (linearForm (fun i ↦ u i) ^ k) =
      (inner ℝ u x) ^ k := by
  simp only [linearForm, map_pow, map_sum, MvPolynomial.smul_eval,
    MvPolynomial.eval_X, PiLp.inner_apply, Real.inner_apply]

/-- Agreement of empirical and normalized round moments through degree four gives agreement
for every polynomial of total degree at most four. The degree-zero hypothesis accounts for
the constant moment, including when the sample is presented without a nonemptiness proof. -/
theorem polynomial_average_eq_of_moments_four [Nonempty ι]
    (s : Finset (UnitSphere ι))
    (hmom : ∀ (u : EuclideanSpace ℝ ι) (k : ℕ), k ≤ 4 →
      empiricalAverage s (fun x ↦ (inner ℝ u (x : EuclideanSpace ℝ ι)) ^ k) =
        ∫ x : UnitSphere ι, (inner ℝ u (x : EuclideanSpace ℝ ι)) ^ k ∂roundMeasure ι)
    (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ 4) :
    empiricalAverage s (fun x ↦ MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ ι) i) p) =
      ∫ x : UnitSphere ι, MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ ι) i) p ∂roundMeasure ι := by
  classical
  let : IsProbabilityMeasure (roundMeasure ι) := roundMeasure_isProbabilityMeasure
  change empiricalFunctional s p = integralFunctional (roundMeasure ι) p
  apply linearMap_eq_of_powers _ _ ?_ p hp
  intro a k hk
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  change empiricalAverage s (fun x ↦ MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ ι) i)
      (linearForm a ^ k)) =
    ∫ x : UnitSphere ι, MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ ι) i)
      (linearForm a ^ k) ∂roundMeasure ι
  have heval (x : UnitSphere ι) :
      MvPolynomial.eval (fun i ↦ (x : EuclideanSpace ℝ ι) i) (linearForm a ^ k) =
        (inner ℝ u (x : EuclideanSpace ℝ ι)) ^ k :=
    eval_linearForm_pow u x k
  simpa only [heval] using hmom u k hk

end D5.S3.Geometry.SphericalDesigns.PolynomialMoments
