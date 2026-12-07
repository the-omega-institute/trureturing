/- GID: D5/S3/Geometry/Lorentz/CenteredEinsteinCauchy
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/CenteredEinsteinCauchy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The centered Einstein Hamiltonian identity and propagation of the four-slice Cauchy gauge. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Omega original.

Algebraic Cauchy identities for the centered linearized Einstein stencil.

The ring elements denoting spatial differences commute. Time is either an
independent symbol or an integer index, depending on the identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy

variable {R I : Type*} [CommRing R] [Fintype I]

/-- The time index is `none` and the spatial indices are `some i`. -/
abbrev Tensor (I R : Type*) := Option I → Option I → R

/-- The symbol of the positive spatial Laplacian. -/
def spatialLaplace (D : I → R) : R :=
  -∑ i, D i ^ 2

/-- Differentiate each entry of a tensor column along its corresponding spatial axis. -/
def spatialDivergence (D : I → R) (H : Tensor I R) (ν : Option I) : R :=
  ∑ i, D i * H (some i) ν

private def differenceSymbol (t : R) (D : I → R) : Option I → R
  | none => t
  | some i => D i

private def lorentzDivergence (t : R) (D : I → R) (C : Option I → R) : R :=
  -(t * C none) + ∑ i, D i * C (some i)

/-- The symbol of the trace-reversed centered linearized Einstein operator. -/
def einsteinSymbol [DecidableEq I] (t : R) (D : I → R) (H : Tensor I R)
    (μ ν : Option I) : R :=
  let C := fun j => lorentzDivergence t D (fun i => H i j)
  let η : R := if μ = ν then if μ = none then -1 else 1 else 0
  (t ^ 2 + spatialLaplace D) * H μ ν +
    differenceSymbol t D μ * C ν + differenceSymbol t D ν * C μ -
    η * lorentzDivergence t D C

private theorem einsteinSymbol_time_time [DecidableEq I] (t : R) (D : I → R) (H : Tensor I R)
    (symm : ∀ μ ν, H μ ν = H ν μ) :
    einsteinSymbol t D H none none =
      spatialLaplace D * H none none + ∑ j, D j * spatialDivergence D H (some j) := by
  have mixed : (∑ j, D j * (t * H none (some j))) = t * spatialDivergence D H none := by
    unfold spatialDivergence
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [symm none (some j)]
    ring
  simp only [spatialDivergence] at mixed ⊢
  simp only [einsteinSymbol, ite_true, differenceSymbol, lorentzDivergence,
    mul_neg, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [mixed]
  ring

/-- The numerator of the symmetric spatial divergence right inverse. -/
private def spatialNumerator [DecidableEq I] (D q : I → R) (i j : I) : R :=
  -D i * q j - D j * q i + if i = j then ∑ k, D k * q k else 0

private theorem spatialNumerator_divergence [DecidableEq I] (D q : I → R) (j : I) :
    (∑ i, D i * spatialNumerator D q i j) = spatialLaplace D * q j := by
  simp only [spatialNumerator, spatialLaplace, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have diag : (∑ i, D i * (-D i * q j)) = -(∑ i, D i ^ 2) * q j := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have cross : (∑ i, D i * (D j * q i)) = D j * ∑ i, D i * q i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [diag, cross]
  ring

private def slice (energy : R) (spatial : I → I → R) : Tensor I R
  | none, none => energy
  | some i, some j => spatial i j
  | _, _ => 0

/-- The four initial slices of `K = L H`. The time width is `step = 2τ`. -/
def initialImage [DecidableEq I] (D : I → R) (step : R)
    (T₁ T₂ : Tensor I R) : Fin 4 → Tensor I R :=
  ![slice (T₂ none none) (spatialNumerator D (fun j => -step * T₁ none (some j))),
    slice (T₁ none none) (fun _ _ => 0),
    slice (T₂ none none) (fun _ _ => 0),
    slice (T₁ none none) (spatialNumerator D (fun j => step * T₂ none (some j)))]

/-- The temporal width times the full divergence of a tensor sequence. -/
def gaugeNumerator (D : I → R) (step : R) (K : ℤ → Tensor I R)
    (n : ℤ) (ν : Option I) : R :=
  -(K (n + 1) none ν - K (n - 1) none ν) +
    step * spatialDivergence D (K n) ν

/-- The middle coefficient of the centered step-two wave recurrence. -/
def waveCoefficient (D : I → R) (step : R) : R :=
  2 - step ^ 2 * spatialLaplace D

private theorem four_initial_gauge_slices [DecidableEq I] (D : I → R) (step : R)
    (T₁ T₂ : Tensor I R) (K : ℤ → Tensor I R)
    (initial : ∀ n : Fin 4, K (n.val : ℤ) = initialImage D step T₁ T₂ n)
    (previous : ∀ μ ν, K (-1) μ ν =
      waveCoefficient D step * K 1 μ ν - K 3 μ ν + step ^ 2 * spatialLaplace D * T₁ μ ν)
    (next : ∀ μ ν, K 4 μ ν =
      waveCoefficient D step * K 2 μ ν - K 0 μ ν + step ^ 2 * spatialLaplace D * T₂ μ ν) :
    ∀ n : Fin 4, ∀ ν, gaugeNumerator D step K (n.val : ℤ) ν = 0 := by
  have k0 : K 0 = initialImage D step T₁ T₂ 0 := initial 0
  have k1 : K 1 = initialImage D step T₁ T₂ 1 := initial 1
  have k2 : K 2 = initialImage D step T₁ T₂ 2 := initial 2
  have k3 : K 3 = initialImage D step T₁ T₂ 3 := initial 3
  have leftEnergy : K (-1) none none = T₁ none none := by
    rw [previous, k1, k3]
    simp [initialImage, slice, waveCoefficient]
    ring
  have rightEnergy : K 4 none none = T₂ none none := by
    rw [next, k2, k0]
    simp [initialImage, slice, waveCoefficient]
    ring
  have leftMomentum (j : I) :
      K (-1) none (some j) = step ^ 2 * spatialLaplace D * T₁ none (some j) := by
    rw [previous, k1, k3]
    simp [initialImage, slice]
  have rightMomentum (j : I) :
      K 4 none (some j) = step ^ 2 * spatialLaplace D * T₂ none (some j) := by
    rw [next, k2, k0]
    simp [initialImage, slice]
  intro n ν
  fin_cases n <;> cases ν <;>
    norm_num [gaugeNumerator, k0, k1, k2, k3, initialImage, slice, spatialDivergence,
      leftEnergy, rightEnergy, leftMomentum, rightMomentum, spatialNumerator_divergence] <;>
    ring

/-- The centered wave recurrence residual with all temporal denominators cleared. -/
def waveResidual (coefficient : R) (v : ℤ → R) (n : ℤ) : R :=
  v (n + 2) - coefficient * v n + v (n - 2)

/-- The scalar wave recurrence commutes with the complete centered divergence. -/
private theorem waveResidual_gaugeNumerator (D : I → R) (step coefficient : R)
    (K : ℤ → Tensor I R) (n : ℤ) (ν : Option I) :
    waveResidual coefficient (fun t => gaugeNumerator D step K t ν) n =
      gaugeNumerator D step (fun t μ ν => waveResidual coefficient (fun s => K s μ ν) t) n ν := by
  simp only [waveResidual, gaugeNumerator, spatialDivergence]
  simp only [show n + 2 + 1 = n + 3 by omega, show n + 1 + 2 = n + 3 by omega,
    show n + 2 - 1 = n + 1 by omega, show n - 1 + 2 = n + 1 by omega,
    show n - 2 + 1 = n - 1 by omega, show n + 1 - 2 = n - 1 by omega,
    show n - 2 - 1 = n - 3 by omega, show n - 1 - 2 = n - 3 by omega,
    mul_add, mul_sub, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm]
  ring

private theorem gaugeNumerator_mul (D : I → R) (step a : R) (K : ℤ → Tensor I R)
    (n : ℤ) (ν : Option I) :
    gaugeNumerator D step (fun t μ ν => a * K t μ ν) n ν =
      a * gaugeNumerator D step K n ν := by
  simp only [gaugeNumerator, spatialDivergence, mul_add, mul_sub, mul_neg, Finset.mul_sum,
    mul_left_comm]

private theorem waveResidual_zero_on_int (coefficient : R) (v : ℤ → R)
    (recurrence : ∀ n, waveResidual coefficient v n = 0)
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) (h3 : v 3 = 0) (n : ℤ) :
    v n = 0 := by
  let P (m : ℤ) := v m = 0 ∧ v (m + 1) = 0 ∧ v (m + 2) = 0 ∧ v (m + 3) = 0
  have result : P n := Int.induction_on (motive := P) n ⟨h0, h1, h2, h3⟩
    (fun i h => by
      have r := recurrence ((i : ℤ) + 2)
      simp only [waveResidual, Int.add_sub_cancel, h.1, h.2.2.1, mul_zero, sub_zero, add_zero] at r
      exact ⟨h.2.1, by simpa only [show (i : ℤ) + 1 + 1 = i + 2 by omega] using h.2.2.1,
        by simpa only [show (i : ℤ) + 1 + 2 = i + 3 by omega] using h.2.2.2,
        by simpa only [show (i : ℤ) + 1 + 3 = i + 2 + 2 by omega] using r⟩)
    (fun i h => by
      have r := recurrence (-(i : ℤ) + 1)
      simp only [waveResidual, show -(i : ℤ) + 1 + 2 = -(i : ℤ) + 3 by omega,
        h.2.2.2, h.2.1, mul_zero, sub_zero, zero_add] at r
      exact ⟨by simpa only [show -(i : ℤ) - 1 = -(i : ℤ) + 1 - 2 by omega] using r,
        by simpa only [Int.sub_add_cancel] using h.1,
        by simpa only [show -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 by omega] using h.2.1,
        by simpa only [show -(i : ℤ) - 1 + 3 = -(i : ℤ) + 2 by omega] using h.2.2.1⟩)
  exact result.1

/-- A conserved source and the prescribed initial data enforce the gauge
on every time slice of the centered wave solution for `K = L H`. -/
private theorem gauge_of_conserved_source [DecidableEq I] (D : I → R) (step : R)
    (T K : ℤ → Tensor I R)
    (initial : ∀ n : Fin 4, K (n.val : ℤ) = initialImage D step (T 1) (T 2) n)
    (wave : ∀ n μ ν, waveResidual (waveCoefficient D step) (fun t => K t μ ν) n =
      step ^ 2 * spatialLaplace D * T n μ ν)
    (conserved : ∀ n ν, gaugeNumerator D step T n ν = 0) (n : ℤ) (ν : Option I) :
    gaugeNumerator D step K n ν = 0 := by
  have previous μ ν : K (-1) μ ν =
      waveCoefficient D step * K 1 μ ν - K 3 μ ν + step ^ 2 * spatialLaplace D * T 1 μ ν := by
    have h := wave 1 μ ν
    change K 3 μ ν - waveCoefficient D step * K 1 μ ν + K (-1) μ ν =
      step ^ 2 * spatialLaplace D * T 1 μ ν at h
    calc
      _ = (K 3 μ ν - waveCoefficient D step * K 1 μ ν + K (-1) μ ν) +
        (waveCoefficient D step * K 1 μ ν - K 3 μ ν) := by ring
      _ = _ := by rw [h]; ring
  have next μ ν : K 4 μ ν =
      waveCoefficient D step * K 2 μ ν - K 0 μ ν + step ^ 2 * spatialLaplace D * T 2 μ ν := by
    have h := wave 2 μ ν
    change K 4 μ ν - waveCoefficient D step * K 2 μ ν + K 0 μ ν =
      step ^ 2 * spatialLaplace D * T 2 μ ν at h
    calc
      _ = (K 4 μ ν - waveCoefficient D step * K 2 μ ν + K 0 μ ν) +
        (waveCoefficient D step * K 2 μ ν - K 0 μ ν) := by ring
      _ = _ := by rw [h]; ring
  have starts := four_initial_gauge_slices D step (T 1) (T 2) K initial previous next
  apply waveResidual_zero_on_int (waveCoefficient D step) (fun t => gaugeNumerator D step K t ν)
    _ (starts 0 ν) (starts 1 ν) (starts 2 ν) (starts 3 ν) n
  intro t
  rw [waveResidual_gaugeNumerator]
  have equation : (fun s μ ν => waveResidual (waveCoefficient D step) (fun r => K r μ ν) s) =
      (fun s μ ν => (step ^ 2 * spatialLaplace D) * T s μ ν) := by
    funext s μ ν
    exact wave s μ ν
  rw [equation, gaugeNumerator_mul, conserved, mul_zero]

/-- The centered Hamiltonian symbol cancels all temporal and mixed terms.
The four prescribed wave slices and source conservation identify the temporal
difference with the spatial divergence at every integer time. -/
theorem centered_einstein_cauchy (D : Fin 3 → ℂ) (step : ℂ)
    (T K : ℤ → Tensor (Fin 3) ℂ) (n : ℤ) (ν : Option (Fin 3)) :
    (∀ (t : ℂ) (H : Tensor (Fin 3) ℂ), (∀ μ j, H μ j = H j μ) →
      einsteinSymbol t D H none none =
        spatialLaplace D * H none none + ∑ j, D j * spatialDivergence D H (some j)) ∧
    ((∀ j : Fin 4, K (j.val : ℤ) = initialImage D step (T 1) (T 2) j) →
      (∀ r μ j, waveResidual (waveCoefficient D step) (fun t => K t μ j) r =
        step ^ 2 * spatialLaplace D * T r μ j) →
      (∀ r j, gaugeNumerator D step T r j = 0) →
      K (n + 1) none ν - K (n - 1) none ν = step * spatialDivergence D (K n) ν) := by
  refine ⟨fun t H symm => einsteinSymbol_time_time t D H symm, ?_⟩
  intro initial wave conserved
  have h := gauge_of_conserved_source D step T K initial wave conserved n ν
  exact (sub_eq_zero.mp (show step * spatialDivergence D (K n) ν -
    (K (n + 1) none ν - K (n - 1) none ν) = 0 by
      simpa only [gaugeNumerator, sub_eq_add_neg, add_comm] using h)).symm

end D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy
