import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer

open _root_.D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℝ → ℝ)
    (fun _ => (ℝ → ℝ) → Filter ℝ → Set ℝ → Prop)

private def actual : Realization signature :=
  realize _ (fun _ _ F f l s => TendstoUniformlyOn F f l s) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize _ (fun _ _ _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (fun _ _ => 0), (fun _ _ => 1), ?_⟩
  intro h
  have hEq := congrFun (congrFun (congrFun h (fun _ => 0)) (𝓝[>] (0 : ℝ))) (Icc 0 1)
  have hZero : TendstoUniformlyOn (fun _ _ : ℝ => (0 : ℝ)) (fun _ => 0)
      (𝓝[>] (0 : ℝ)) (Icc 0 1) := tendsto_const_nhds.tendstoUniformlyOn_const _
  have hOne := (Eq.mp hEq hZero).tendsto_at (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hOne)

private def firstOrderArena : Arena where
  signature := signature
  Law R := R.readout () () (fun e k => halflineEnergy e k / e)
    (fun k => (1 + k) * poissonCoefficient (k / (1 + k))) (𝓝[>] (0 : ℝ)) (Icc 0 1)

private def remainderArena : Arena where
  signature := signature
  Law R := R.readout () () (fun e k => (halflineEnergy e k - poissonEnergy e k) / (e * Real.sqrt e))
    (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1)

def firstOrderFamily : Registration firstOrderArena (type_of% weighted_nyman_halfline_first_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨weighted_nyman_halfline_first_order, rejected, id⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity firstOrderArena.Law actual rejected id
  dependence := dependence

def remainderFamily : Registration remainderArena (type_of% halfline_poisson_gap_uniform_little_o) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨halfline_poisson_gap_uniform_little_o, rejected, id⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity remainderArena.Law actual rejected id
  dependence := dependence

def firstOrderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    weighted_nyman_halfline_first_order (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer.weighted_nyman_halfline_first_order.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer.firstOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨firstOrderArena⟩
  objectArena := .source ⟨firstOrderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstOrderArena ⟨firstOrderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F f l s => TendstoUniformlyOn F f l s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def remainderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    halfline_poisson_gap_uniform_little_o (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer.halfline_poisson_gap_uniform_little_o.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer.remainderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨remainderArena⟩
  objectArena := .source ⟨remainderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source remainderArena ⟨remainderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F f l s => TendstoUniformlyOn F f l s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanHalflinePoissonTransfer
