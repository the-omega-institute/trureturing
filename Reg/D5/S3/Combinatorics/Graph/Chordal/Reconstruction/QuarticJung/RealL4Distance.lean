import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Distance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Distance

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung
open SimpleGraph.LpHullGap (CoordinateSpace)
open scoped SimpleGraph.QuarticJung

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a = b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) = 0) = ((1 : ℝ) = 0) := congrFun h 0
  exact one_ne_zero (Eq.mp he rfl)

private abbrev normPowerArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (x y : CoordinateSpace 4 d),
    R.readout () () (quarticDistance (fun t => x t) (fun t => y t)) (‖x - y‖ ^ 4)

private theorem normPower_rejected : ¬ normPowerArena.Law rejected := by
  intro h
  exact h (0 : CoordinateSpace 4 1) 0

def normPowerFamily : Registration normPowerArena (type_of% @quarticDistance_eq_norm_pow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quarticDistance_eq_norm_pow, rejected, normPower_rejected⟩
  sensitivity := sensitivity normPowerArena.Law actual rejected normPower_rejected
  dependence := dependence

def normPower : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quarticDistance_eq_norm_pow) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.quarticDistance_eq_norm_pow.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Distance.normPowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normPowerArena⟩
  objectArena := .source ⟨normPowerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normPowerArena ⟨normPowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Distance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Distance
