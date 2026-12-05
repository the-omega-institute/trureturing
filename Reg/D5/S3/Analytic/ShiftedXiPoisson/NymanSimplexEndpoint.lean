import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
import Reg.Support.SingleDependentReadout

/-! The fourth exponent is the state of the tetrahedral average. At zero face exponents,
the scaled actual average tends to one, which excludes a constant readout. -/

set_option autoImplicit false

open Filter LeanInformationAudit MeasureTheory
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail (tetrahedronAverage)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint
  (tetrahedronAverage_endpoint_limit)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (simplexExp triangle)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (unitSimplexIntegral)

private abbrev endpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization endpointSignature :=
  realize endpointSignature
    (fun _ p lam => tetrahedronAverage p.1 p.2.1 p.2.2 (-lam)) (fun e => nomatch e)

private def constantOne : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def endpointArena : Arena where
  signature := endpointSignature
  Law R := ∀ α β γ : ℝ,
    Tendsto (fun lam : ℝ => lam * R.readout () ⟨α, β, γ⟩ lam / 3) atTop
      (𝓝 (2 * (∫ u in triangle, simplexExp α β γ u)))

private theorem zero_exponents_endpoint :
    Tendsto (fun lam : ℝ => lam * tetrahedronAverage 0 0 0 (-lam) / 3) atTop (𝓝 1) := by
  convert tetrahedronAverage_endpoint_limit 0 0 0 using 2
  rw [unitSimplexIntegral]
  norm_num

private theorem scaled_constant_rejected (c : ℝ) :
    ¬ Tendsto (fun lam : ℝ => lam * c / 3) atTop (𝓝 1) := by
  intro h
  have hinv : Tendsto (fun lam : ℝ => 3 * lam⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (3 : ℝ))
  have hzero : Tendsto (fun _ : ℝ => c) atTop (𝓝 0) := by
    have hscaled := h.mul hinv
    rw [mul_zero] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    field_simp [hlam.ne']
  have hc := tendsto_nhds_unique hzero (tendsto_const_nhds (x := c))
  subst c
  have h' : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 1) := by simpa using h
  have hz := tendsto_nhds_unique h' (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at hz

private theorem constant_one_rejected : ¬ endpointArena.Law constantOne := by
  intro h
  apply scaled_constant_rejected 1
  simpa [constantOne, realize, unitSimplexIntegral] using h 0 0 0

private theorem actual_dependence : ObservationalDependence endpointSignature actual := by
  intro role
  cases role
  by_contra! h
  have hconst (lam : ℝ) :
      tetrahedronAverage 0 0 0 (-lam) = tetrahedronAverage 0 0 0 0 := by
    simpa [actual, realize] using h ⟨0, 0, 0⟩ lam 0
  apply scaled_constant_rejected (tetrahedronAverage 0 0 0 0)
  simpa only [hconst] using zero_exponents_endpoint

def endpointFamily : Registration endpointArena (type_of% @tetrahedronAverage_endpoint_limit)
    where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tetrahedronAverage_endpoint_limit, constantOne, constant_one_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law actual
    constantOne constant_one_rejected
  dependence := actual_dependence

def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tetrahedronAverage_endpoint_limit) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint.endpointAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint
