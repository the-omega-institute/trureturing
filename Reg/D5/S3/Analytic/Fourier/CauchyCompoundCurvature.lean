import D5.S3.Analytic.Fourier.CauchyCompoundCurvature
import Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment
import Batteries.Tactic.OpenPrivate

/-! Source observations for the determinant derivatives and its log curvature. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchyCompoundCurvature

open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundMoment
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundCurvature
open _root_.D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open private increasingPair increasingPair_mem compound_at_pair_pos from
  Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment
open private a c density from D5.S3.Analytic.Fourier.CauchyCompoundCurvature

private abbrev profileSignature : Signature :=
  signature (Σ k : ℕ, Σ _ : ℝ, Fin k → ℝ)
    (fun p => Fin p.1 → ℝ) (fun _ => ℝ → ℝ)

private def kernelActual : Realization profileSignature :=
  realize profileSignature (fun _ p X t => continuedCauchyCompound p.2.1 t p.2.2 X)
    (fun e => nomatch e)

private def logActual : Realization profileSignature :=
  realize profileSignature (fun _ p X t => Real.log (continuedCauchyCompound p.2.1 t p.2.2 X))
    (fun e => nomatch e)

private def kernelRejected : Realization profileSignature :=
  realize profileSignature (fun _ p X t => continuedCauchyCompound p.2.1 t p.2.2 X + t)
    (fun e => nomatch e)

private def logRejected : Realization profileSignature :=
  realize profileSignature (fun _ p X t => Real.log (continuedCauchyCompound p.2.1 t p.2.2 X) + t)
    (fun e => nomatch e)

private def zeroProfile : Realization profileSignature :=
  realize profileSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem zero_mem_interval : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num

private theorem zero_kernel (t : ℝ) :
    continuedCauchyCompound 1 t increasingPair 0 = 0 := by
  unfold continuedCauchyCompound
  exact Matrix.det_zero_of_column_eq (show (0 : Fin 2) ≠ 1 by decide) (fun _ => rfl)

private theorem kernel_dependence : ObservationalDependence profileSignature kernelActual := by
  intro role
  cases role
  refine ⟨⟨2, 1, increasingPair⟩, increasingPair, 0, ?_⟩
  intro heq
  have h := congrFun heq 0
  change continuedCauchyCompound 1 0 increasingPair increasingPair =
    continuedCauchyCompound 1 0 increasingPair 0 at h
  exact compound_at_pair_pos.ne' (h.trans (zero_kernel 0))

private theorem deficit_nonneg :
    0 ≤ (compactMean (0 : Fin 2 → ℝ) 0 (fun y => ∑ j, y j ^ 4) / (1 + 3) ^ 2) *
      (∑ i, ((a 1 3 increasingPair 0 i) ^ 2 + (c 1 3 increasingPair 0 i) ^ 2)) := by
  have hm : 0 ≤ compactMean (0 : Fin 2 → ℝ) 0 (fun y => ∑ j, y j ^ 4) := by
    apply div_nonneg
    · apply integral_nonneg
      intro y
      change 0 ≤ (orderedDifferences y ^ 2 * compactTilt 0 0 y) * ∑ j, y j ^ 4
      have ht : compactTilt (0 : Fin 2 → ℝ) 0 y = 1 := by
        simp [compactTilt, reciprocalFactor]
      rw [ht, mul_one]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
    · exact (compactNormalizer_pos (0 : Fin 2 → ℝ) 0 (by simp) (by simp)).le
  exact mul_nonneg (div_nonneg hm (sq_nonneg (1 + 3 : ℝ)))
    (Finset.sum_nonneg (fun i _ => add_nonneg (sq_nonneg (a 1 3 increasingPair 0 i))
      (sq_nonneg (c 1 3 increasingPair 0 i))))

private theorem gap_at_pair :
    (1 / 6 : ℝ) ≤
      deriv (deriv (fun t => Real.log
        (continuedCauchyCompound 1 t increasingPair increasingPair))) 0 := by
  have h := continuedCauchyCompound_logCurvature_gap (k := 2) 1 3 increasingPair increasingPair
    (by decide) (by norm_num) (by norm_num) zero_mem_interval increasingPair_mem increasingPair_mem
  have hn := deficit_nonneg
  norm_num at h hn
  linarith only [h, hn]

private theorem log_dependence : ObservationalDependence profileSignature logActual := by
  intro role
  cases role
  refine ⟨⟨2, 1, increasingPair⟩, increasingPair, 0, ?_⟩
  intro heq
  change (fun t => Real.log (continuedCauchyCompound 1 t increasingPair increasingPair)) =
    (fun t => Real.log (continuedCauchyCompound 1 t increasingPair 0)) at heq
  have h := gap_at_pair
  rw [heq] at h
  norm_num [zero_kernel] at h

private def derivativeArena : Arena where
  signature := profileSignature
  Law R := ∀ {k : ℕ} (N m : ℝ) (U X : Fin k → ℝ), 0 < k → 0 < N → 0 < m →
    ∀ {b : ℝ}, b ∈ Icc (-N) N → U ∈ orderedChamber m → X ∈ orderedChamber m →
    HasDerivAt (R.readout () ⟨k, N, U⟩ X)
      ((N + m)⁻¹ ^ (k * k) * orderedDifferences U * orderedDifferences X *
        ∫ y in orderedChamber 1, density N m U X b y *
          compactScore (N + m) (a N m U b) (c N m X b) y) b ∧
    HasDerivAt (deriv (fun t => continuedCauchyCompound N t U X))
      ((N + m)⁻¹ ^ (k * k) * orderedDifferences U * orderedDifferences X *
        ∫ y in orderedChamber 1, density N m U X b y *
          ((compactScore (N + m) (a N m U b) (c N m X b) y) ^ 2 +
            compactHessian (N + m) (a N m U b) (c N m X b) y)) b

private theorem derivatives_rejected : ¬ derivativeArena.Law kernelRejected := by
  intro h
  have hbad := (h 1 3 increasingPair increasingPair (by decide) (by norm_num) (by norm_num)
    zero_mem_interval increasingPair_mem increasingPair_mem).1
  have hactual := (continuedCauchyCompound_derivatives 1 3 increasingPair increasingPair
    (by decide) (by norm_num) (by norm_num) zero_mem_interval
    increasingPair_mem increasingPair_mem).1
  have heq := hbad.unique (hactual.add (hasDerivAt_id 0))
  exact (by linarith only [heq] : False)

def derivativeFamily : Registration derivativeArena
    (type_of% @continuedCauchyCompound_derivatives) where
  actual := kernelActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_derivatives, kernelRejected, derivatives_rejected⟩
  sensitivity := sensitivity derivativeArena.Law kernelActual kernelRejected derivatives_rejected
  dependence := kernel_dependence

private def logArena : Arena where
  signature := profileSignature
  Law R := ∀ {k : ℕ} (N m : ℝ) (U X : Fin k → ℝ), 0 < k → 0 < N → 0 < m →
    ∀ {b : ℝ}, b ∈ Icc (-N) N → U ∈ orderedChamber m → X ∈ orderedChamber m →
    let mean := compactMean (a N m U b) (c N m X b)
    let score := compactScore (N + m) (a N m U b) (c N m X b)
    HasDerivAt (R.readout () ⟨k, N, U⟩ X) (mean score) b ∧
    HasDerivAt (deriv (fun t => Real.log (continuedCauchyCompound N t U X)))
      (mean (compactHessian (N + m) (a N m U b) (c N m X b)) +
        mean (fun y => (score y - mean score) ^ 2)) b ∧
    0 ≤ mean (fun y => (score y - mean score) ^ 2)

private theorem log_rejected : ¬ logArena.Law logRejected := by
  intro h
  have hbad := (h 1 3 increasingPair increasingPair (by decide) (by norm_num) (by norm_num)
    zero_mem_interval increasingPair_mem increasingPair_mem).1
  have hactual := (continuedCauchyCompound_logCurvature 1 3 increasingPair increasingPair
    (by decide) (by norm_num) (by norm_num) zero_mem_interval
    increasingPair_mem increasingPair_mem).1
  have heq := hbad.unique (hactual.add (hasDerivAt_id 0))
  exact (by linarith only [heq] : False)

def logFamily : Registration logArena (type_of% @continuedCauchyCompound_logCurvature) where
  actual := logActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_logCurvature, logRejected, log_rejected⟩
  sensitivity := sensitivity logArena.Law logActual logRejected log_rejected
  dependence := log_dependence

private def gapArena : Arena where
  signature := profileSignature
  Law R := ∀ {k : ℕ} (N m : ℝ) (U X : Fin k → ℝ), 0 < k → 0 < N → 0 < m →
    ∀ {b : ℝ}, b ∈ Icc (-N) N → U ∈ orderedChamber m → X ∈ orderedChamber m →
    ((k : ℝ) ^ 2 * (3 * (k : ℝ) ^ 2 - 1)) / ((4 * (k : ℝ) ^ 2 - 1) * (N + m) ^ 2) +
      (compactMean (0 : Fin k → ℝ) 0 (fun y => ∑ j, y j ^ 4) / (N + m) ^ 2) *
        (∑ i, ((a N m U b i) ^ 2 + (c N m X b i) ^ 2)) <
        deriv (deriv (R.readout () ⟨k, N, U⟩ X)) b

private theorem gap_rejected : ¬ gapArena.Law zeroProfile := by
  intro h
  have hbad := h 1 3 increasingPair increasingPair (by decide) (by norm_num) (by norm_num)
    zero_mem_interval increasingPair_mem increasingPair_mem
  simp only [zeroProfile, realize] at hbad
  have hn := deficit_nonneg
  norm_num at hbad hn
  linarith only [hbad, hn]

def gapFamily : Registration gapArena (type_of% @continuedCauchyCompound_logCurvature_gap) where
  actual := logActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_logCurvature_gap, zeroProfile, gap_rejected⟩
  sensitivity := sensitivity gapArena.Law logActual zeroProfile gap_rejected
  dependence := log_dependence

def derivativeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_derivatives) (Realization profileSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundCurvature.continuedCauchyCompound_derivatives.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundCurvature.derivativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨derivativeArena⟩
  objectArena := .source ⟨derivativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source derivativeArena ⟨derivativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature
    (fun _ p X t => continuedCauchyCompound p.2.1 t p.2.2 X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundCurvature
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def logAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_logCurvature) (Realization profileSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundCurvature.continuedCauchyCompound_logCurvature.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundCurvature.logFamily
  realizationSource := none
  generated := false
  arena := .source ⟨logArena⟩
  objectArena := .source ⟨logArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source logArena ⟨logFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature
    (fun _ p X t => Real.log (continuedCauchyCompound p.2.1 t p.2.2 X)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundCurvature
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def gapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_logCurvature_gap) (Realization profileSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundCurvature.continuedCauchyCompound_logCurvature_gap.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundCurvature.gapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨gapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature
    (fun _ p X t => Real.log (continuedCauchyCompound p.2.1 t p.2.2 X)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundCurvature
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCompoundCurvature
