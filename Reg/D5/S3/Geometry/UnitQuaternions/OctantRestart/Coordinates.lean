import D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates
import Batteries.Tactic.OpenPrivate
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound registrations for corner and central projective coordinates. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.OctantRestart
open _root_.Reg.Support.SingleDependentReadout renaming signature → singleSignature
open LeanInformationAudit Set

open private projectToRoot markedTriangle from
  D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Point := ℝ × ℝ
private abbrev signature := singleSignature ℕ (fun _ => Point) (fun _ => Point)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable abbrev family (map : ℕ → Point → Point) : Realization signature :=
  realize signature (fun _ n => map n) (fun e => nomatch e)

private theorem dependenceOfZeroIteration (map : ℕ → Point → Point)
    (h0 : ∀ z, map 0 z = z) : ObservationalDependence signature (family map) := by
  rintro ⟨⟩
  refine ⟨0, (0, 0), (1, 0), ?_⟩
  change map 0 (0, 0) ≠ map 0 (1, 0)
  simp [h0]

private theorem centralZero (z : Point) : oppositeEdgeCentralProjective 0 z = z := by
  rw [central_projective_map]
  simp [centeredScale]

private theorem cornerZero (z : Point) : cornerCoordinates 0 z = z := by
  simp [cornerCoordinates]

private noncomputable abbrev centralArena : Arena.{0,0,0,0,0} where
  signature := signature
  Law r := ∀ n : ℕ, r.readout () n = centeredScale ((-1/2)^n) restartBarycenter

private theorem rejectsZeroCentral : ¬ centralArena.Law zeroReadout := by
  intro law
  have h := congrFun (law 0) (1, 0)
  change (0 : Point) = centeredScale ((-1/2)^0) restartBarycenter (1, 0) at h
  have h₁ := congrArg Prod.fst h
  simp [centeredScale] at h₁

noncomputable def centralSource : Registration centralArena (type_of% @central_projective_map) where
  actual := family oppositeEdgeCentralProjective
  bridge := Iff.rfl
  variation := ⟨central_projective_map, zeroReadout, rejectsZeroCentral⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    centralArena.Law (family oppositeEdgeCentralProjective) zeroReadout rejectsZeroCentral
  dependence := dependenceOfZeroIteration _ centralZero

private noncomputable abbrev cornerArena : Arena.{0,0,0,0,0} where
  signature := signature
  Law r := ∀ (n : ℕ) (z : Point), projectToRoot (markedTriangle n) z = r.readout () n z

private theorem rejectsZeroCorner : ¬ cornerArena.Law zeroReadout := by
  intro law
  have h := law 0 (1, 0)
  change projectToRoot (markedTriangle 0) (1, 0) = (0 : Point) at h
  rw [marked_corner_projective_map, cornerZero] at h
  exact one_ne_zero (congrArg Prod.fst h)

noncomputable def cornerSource : Registration cornerArena (type_of% @marked_corner_projective_map) where
  actual := family cornerCoordinates
  bridge := Iff.rfl
  variation := ⟨marked_corner_projective_map, zeroReadout, rejectsZeroCorner⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    cornerArena.Law (family cornerCoordinates) zeroReadout rejectsZeroCorner
  dependence := dependenceOfZeroIteration _ cornerZero

private noncomputable abbrev capArena : Arena.{0,0,0,0,0} where
  signature := signature
  Law r := ∀ (n : ℕ) {a : ℝ}, 0 ≤ a →
    r.readout () n '' planarCap a = planarCap (a / (1 + n*a))

private theorem rejectsZeroCap : ¬ capArena.Law zeroReadout := by
  intro law
  have he := law 0 (a := 1) zero_le_one
  have hx : (1, 0) ∈ planarCap (1 / (1 + (0 : ℕ) * (1 : ℝ))) := by
    norm_num [planarCap]
  rw [← he] at hx
  rcases hx with ⟨_, _, h⟩
  exact zero_ne_one (congrArg Prod.fst h)

noncomputable def capSource : Registration capArena (type_of% @cornerCoordinates_image_cap) where
  actual := family cornerCoordinates
  bridge := Iff.rfl
  variation := ⟨@cornerCoordinates_image_cap, zeroReadout, rejectsZeroCap⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    capArena.Law (family cornerCoordinates) zeroReadout rejectsZeroCap
  dependence := dependenceOfZeroIteration _ cornerZero


noncomputable def centralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@central_projective_map) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantRestart.central_projective_map.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates.centralSource
  realizationSource := none
  generated := false
  arena := .source ⟨centralArena⟩
  objectArena := .source ⟨centralArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centralArena ⟨centralSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n => oppositeEdgeCentralProjective n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


noncomputable def cornerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marked_corner_projective_map) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantRestart.marked_corner_projective_map.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates.cornerSource
  realizationSource := none
  generated := false
  arena := .source ⟨cornerArena⟩
  objectArena := .source ⟨cornerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cornerArena ⟨cornerSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n => cornerCoordinates n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


noncomputable def capAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cornerCoordinates_image_cap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantRestart.cornerCoordinates_image_cap.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates.capSource
  realizationSource := none
  generated := false
  arena := .source ⟨capArena⟩
  objectArena := .source ⟨capArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source capArena ⟨capSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n => cornerCoordinates n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates
