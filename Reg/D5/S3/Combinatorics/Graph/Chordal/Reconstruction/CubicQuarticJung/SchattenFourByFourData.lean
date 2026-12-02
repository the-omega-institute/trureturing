import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourData
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourData

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open SimpleGraph.CubicQuarticJung

noncomputable section


private abbrev eqSig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def eqActual : Realization eqSig :=
  realize eqSig (fun _ _ a b => a = b) (fun e => nomatch e)

private def eqRejected : Realization eqSig :=
  realize eqSig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem eqDependence : ObservationalDependence eqSig eqActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) = 0) = ((1 : ℝ) = 0) := congrFun h 0
  exact one_ne_zero (Eq.mp he rfl)

private abbrev traceDataArena : Arena where
  signature := eqSig
  Law R := (∀ i, (schattenFourByFourSite i).IsHermitian) ∧
    (∀ i, R.readout () () ((schattenFourByFourSite i) ^ 4).trace.re 288 ∧
      ((schattenFourByFourSite i) ^ 6).trace.re = 3456) ∧
    (∀ i j, i ≠ j →
      ((schattenFourByFourSite i - schattenFourByFourSite j) ^ 4).trace.re = 1792 ∧
      ((schattenFourByFourSite i - schattenFourByFourSite j) ^ 6).trace.re = 53248) ∧
    (∑ i : Fin 4, (schattenFourByFourSite i) ^ 3 = 0) ∧
    (∑ i : Fin 4, (schattenFourByFourSite i) ^ 5 = 0)

private theorem traceData_rejected : ¬ traceDataArena.Law eqRejected := by
  intro h
  exact (h.2.1 0).1

def traceDataFamily : Registration traceDataArena (type_of% @schatten_four_by_four_trace_data) where
  actual := eqActual
  bridge := Iff.rfl
  variation := ⟨@schatten_four_by_four_trace_data, eqRejected, traceData_rejected⟩
  sensitivity := sensitivity traceDataArena.Law eqActual eqRejected traceData_rejected
  dependence := eqDependence

def traceData : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten_four_by_four_trace_data) (Realization eqSig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.schatten_four_by_four_trace_data.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourData.traceDataFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceDataArena⟩
  objectArena := .source ⟨traceDataArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceDataArena ⟨traceDataFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize eqSig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourData
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourData
