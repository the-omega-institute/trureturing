import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the normalized cost near unit scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
  (near_unit_gap_strict_comparison)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev comparisonSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def comparisonActual : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def comparisonZero : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ _ => 0) (fun e => nomatch e)


private def comparisonArena : Arena where
  signature := comparisonSignature
  Law R :=
    let profile := R.readout () ()
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
        IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∀ t ∈ Ico (0.9999 : ℝ) 1,
        quadraticGapQuotient (profile 1) (a 1) (b 1) <
          quadraticGapQuotient (profile t) (a t) (b t)

private theorem comparisonZero_rejected : ¬ comparisonArena.Law comparisonZero := by
  intro law
  let a (_ : ℝ) : ℝ := 1 / 2
  let b (_ : ℝ) : ℝ := 1 / 4
  have ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) (a t) := by
    intro t _
    refine ⟨by norm_num [a], ?_⟩
    intro x _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t))
        (Ioo 0 1) (b t) := by
    intro t _
    refine ⟨by norm_num [b], ?_⟩
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) x
    simp [quadraticGapQuotient]
  have h := law a b ha hb 0.9999 (by norm_num)
  change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a 1) (b 1) <
    quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a 0.9999) (b 0.9999) at h
  simp [quadraticGapQuotient, a, b] at h

private theorem comparisonDependence : ObservationalDependence comparisonSignature comparisonActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def comparisonFamily : Registration comparisonArena (type_of% @near_unit_gap_strict_comparison) where
  actual := comparisonActual
  bridge := Iff.rfl
  variation := ⟨near_unit_gap_strict_comparison, comparisonZero, comparisonZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity comparisonArena.Law
    comparisonActual comparisonZero comparisonZero_rejected
  dependence := comparisonDependence

set_option linter.style.longLine false in
def comparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@near_unit_gap_strict_comparison) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison.near_unit_gap_strict_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison.comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature comparisonActual.readout comparisonActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
