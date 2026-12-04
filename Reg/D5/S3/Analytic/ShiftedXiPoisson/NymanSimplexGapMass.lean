import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The simplex formula with a single dependent readout indexed by gap count. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
  (gapDefectMass gap_defect_mass_properties)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open _root_.D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing (chart)
open MeasureTheory

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun r => Fin (r + 1) → ℝ)
    (fun _ => ℝ)

private def mass : Realization massSignature :=
  realize massSignature (fun _ _ p => gapDefectMass p) (fun e => nomatch e)

private def negativeMass : Realization massSignature :=
  realize massSignature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem mass_dependence : ObservationalDependence massSignature mass := by
  intro _
  refine ⟨0, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  change gapDefectMass (fun _ : Fin (1) => (0 : ℝ)) =
    gapDefectMass (fun _ => 1) at h
  have hzero : gapDefectMass (fun _ : Fin (1) => (0 : ℝ)) ≤ 0 := by
    simpa using (gap_defect_mass_properties 0 (fun _ => 0)).2.2.1
  have hone : 1 ≤ gapDefectMass (fun _ : Fin (1) => (1 : ℝ)) := by
    simpa using (gap_defect_mass_properties 0 (fun _ => 1)).2.1 0
  linarith


private def simplexArena : Arena where
  signature := massSignature
  Law R := ∀ n : ℕ,
    let M := R.readout () n
    ∀ p : Fin (n + 1) → ℝ, M p =
      ∫ w in simplexCoords (n + 1),
        iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + 1 / 2))
          (∑ i, (p i)^2 * (chart (n := n + 1)) w i)

private theorem simplex_negative_rejected : ¬ simplexArena.Law negativeMass := by
  intro h
  have hn := h 0 (fun _ => 0)
  change (-1 : ℝ) = _ at hn
  simp [iteratedDeriv_zero, Real.zero_rpow] at hn

def simplexFamily : Registration simplexArena (type_of% @mass_eq_simplex_integral) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@mass_eq_simplex_integral, negativeMass, simplex_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity simplexArena.Law
    (mass) (negativeMass) simplex_negative_rejected
  dependence := mass_dependence

def simplexAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mass_eq_simplex_integral) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.simplexAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.simplexFamily
  realizationSource := none
  generated := false
  arena := .source ⟨simplexArena⟩
  objectArena := .source ⟨simplexArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source simplexArena ⟨simplexFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature (mass).readout (mass).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
