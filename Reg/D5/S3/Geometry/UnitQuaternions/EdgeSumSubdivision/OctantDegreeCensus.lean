import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus

/-! Audit of the radical degrees of the octant faces: the observed value is the degree of the
radical field of a labelled face as a function of its address. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame (root)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry (Digit)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantAddressAction (octantFace asTriangle)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields (faceField)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantVertexCensus (faces)
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus

noncomputable section

abbrev degreeSignature : Signature.{0, 0, 0, 0, 0} :=
  signature ℕ (fun m => Fin m → Digit) (fun _ => ℕ)

def degree (m : ℕ) (w : Fin m → Digit) : ℕ :=
  Module.finrank ℚ (faceField (asTriangle (octantFace w)))

def actual : Realization degreeSignature :=
  realize degreeSignature (fun _ => degree) (fun e => nomatch e)

/-- The family that reports the degree zero for every face. -/
def bad : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := degreeSignature
  Law r := ∀ m : ℕ,
    (∀ w : Fin m → Digit, r.readout () m w =
      2 ^ min 2 (List.ofFn w).reduceOption.toFinset.card) ∧
    ([1, 2, 4].map fun d =>
      ((faces m root).filter fun t => Module.finrank ℚ (faceField t) == d).length) =
        [1, 3 * (2 ^ m - 1), (2 ^ m - 1) * (2 ^ m - 2)]

theorem badFails : ¬ arena.Law bad := by
  intro h
  have h0 := (h 0).1 fun i => i.elim0
  change 0 = _ at h0
  exact (pow_pos two_pos _).ne h0

theorem dependence : ObservationalDependence degreeSignature actual := by
  intro _
  refine ⟨(1 : ℕ), fun _ => none, fun _ => some 0, ?_⟩
  change Module.finrank ℚ (faceField (asTriangle (octantFace fun _ : Fin 1 => none))) ≠
    Module.finrank ℚ (faceField (asTriangle (octantFace fun _ : Fin 1 => some 0)))
  rw [(octant_radical_degrees 1).1, (octant_radical_degrees 1).1]
  simp [List.reduceOption]

def evidence : Registration arena (type_of% (@octant_radical_degrees)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@octant_radical_degrees, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octant_radical_degrees) (Realization degreeSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus.octant_radical_degrees.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize degreeSignature (fun _ => degree) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus
