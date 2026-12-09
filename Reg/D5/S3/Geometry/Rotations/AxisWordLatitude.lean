import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.Rotations.AxisWordLatitude

/-! Source-bound observation of the ordered pair of reachable colatitude endpoints. -/

noncomputable section

open LeanInformationAudit Real Set InnerProductGeometry
open _root_.D5.S3.Geometry.TwoAxisFiniteRotation (Space)
open _root_.D5.S3.Geometry.Rotations.AxisWordLatitude
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Geometry.Rotations.AxisWordLatitude

abbrev signature : Signature where
  Params := Space
  State _ := List Space
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ × ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ x axes => latitudeBand (links x axes)) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => (π, π)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ (axes : List Space) (x : Space), ‖x‖ = 1 → (∀ a ∈ axes, ‖a‖ = 1) →
    O.readout () x axes = foldedBand (links x axes) ∧
      (let a := axes.getLastD x
       let band := O.readout () x axes
       (∀ y : Space, ‖y‖ = 1 → (Reachable axes x y ↔ angle a y ∈ Icc band.1 band.2)) ∧
         (∀ t ∈ Icc band.1 band.2,
           ∃ y : Space, ‖y‖ = 1 ∧ Reachable axes x y ∧ angle a y = t) ∧
         band.1 ≤ band.2)

private def pole : Space := WithLp.toLp 2 ![1, 0, 0]

private theorem pole_unit : ‖pole‖ = 1 := by
  norm_num [pole, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh : (π, π) = foldedBand (links pole []) := (h [] pole pole_unit (by simp)).1
  have hfirst := congrArg Prod.fst hh
  exact pi_ne_zero (show π = 0 from (by simpa only [links, foldedBand, List.map_nil,
    List.sum_nil, List.foldl_nil, List.countP_nil, Nat.not_odd_zero, ite_false,
    mul_zero, sub_zero, max_self] using hfirst))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨pole, [], [-pole], ?_⟩
  change (0, 0) ≠ latitudeBand [angle pole (-pole)]
  rw [angle_self_neg_of_nonzero (norm_ne_zero_iff.mp (by rw [pole_unit]; norm_num))]
  intro h
  have hfirst := congrArg Prod.fst h
  change 0 = max 0 (max (0 - π) (π - 0)) at hfirst
  have hbound : π - 0 ≤ max 0 (max (0 - π) (π - 0)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith [pi_pos]

def source : Registration arena (type_of% (@prescribed_axis_word)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨prescribed_axis_word, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prescribed_axis_word) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Rotations.AxisWordLatitude.prescribed_axis_word.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.AxisWordLatitude.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x axes => latitudeBand (links x axes))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.AxisWordLatitude
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Rotations.AxisWordLatitude
