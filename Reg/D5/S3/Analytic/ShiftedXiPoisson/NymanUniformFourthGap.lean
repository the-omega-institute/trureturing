import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The fourth geometric rate changes the actual lattice sum. Replacing the
readout by zero leaves a fixed positive discrepancy at zero exponents and
unit fourth rate, which violates the uniform inverse-cutoff bound. -/

set_option autoImplicit false

open LeanInformationAudit MeasureTheory
open scoped ENNReal

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap
  (fourthGap_uniform_lattice_error)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
  (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (rate)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplex_volume)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev gridSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Fin 3 → ℝ, ℕ)
    (fun _ => ℝ) (fun _ => ℝ)

private def actualGrid : Realization gridSignature :=
  realize gridSignature
    (fun _ p r => positiveRemainder [r, rate (p.1 0) p.2, rate (p.1 1) p.2,
      rate (p.1 2) p.2] p.2 0)
    (fun e => nomatch e)

private def zeroGrid : Realization gridSignature :=
  realize gridSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def gridArena : Arena where
  signature := gridSignature
  Law R := ∀ a : Fin 3 → ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
      let lam := (k : ℝ) * (1 - r)
      (1 + lam) * |R.readout () ⟨a, k⟩ r / (k : ℝ) ^ 3 -
        tetrahedronAverage (a 0) (a 1) (a 2) (-lam) / 6| ≤ C / k

private theorem zero_face_average : tetrahedronAverage 0 0 0 0 = 1 := by
  have hv : volume (simplexCoords 4) = (6 : ℝ≥0∞)⁻¹ := by
    simpa [Nat.factorial_succ] using simplex_volume 3
  have hf : tetrahedronExp 0 0 0 0 = fun _ => 1 := by
    funext x
    simp [tetrahedronExp]
  rw [tetrahedronAverage_eq, hf, setIntegral_const, measureReal_def, hv, ENNReal.toReal_inv]
  norm_num

private theorem zero_grid_rejected : ¬ gridArena.Law zeroGrid := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 0
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * C + 1)
  have hkreal : 0 < (k : ℝ) := by linarith
  have hkpos : 0 < k := by exact_mod_cast hkreal
  have hlim : (1 : ℝ) / 6 ≤ C / (k : ℝ) := by
    simpa [zeroGrid, realize, zero_face_average] using hbound k 1 hkpos zero_le_one le_rfl
  have hlimit := (le_div_iff₀ hkreal).mp hlim
  linarith

private theorem actual_grid_dependence : ObservationalDependence gridSignature actualGrid := by
  intro role
  cases role
  by_contra! h
  have hsame := h ⟨(0 : Fin 3 → ℝ), 1⟩ (0 : ℝ) 1
  norm_num [actualGrid, realize, rate, positiveRemainder, reciprocalProduct] at hsame

def gridFamily : Registration gridArena (type_of% @fourthGap_uniform_lattice_error) where
  actual := actualGrid
  bridge := Iff.rfl
  variation := ⟨@fourthGap_uniform_lattice_error, zeroGrid, zero_grid_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gridArena.Law
    actualGrid zeroGrid zero_grid_rejected
  dependence := actual_grid_dependence

def gridAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourthGap_uniform_lattice_error) (Realization gridSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap.gridAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap.gridFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gridArena⟩
  objectArena := .source ⟨gridArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gridArena ⟨gridFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gridSignature actualGrid.readout actualGrid.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap
