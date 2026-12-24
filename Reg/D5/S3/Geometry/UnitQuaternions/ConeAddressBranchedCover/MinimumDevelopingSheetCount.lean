import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! A closed developing walk and its starting tetrahedral direction give one observable reading. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => List Edge) (fun _ => Vertex → Option Reading)

private def actual : Realization signature :=
  realize signature (fun _ _ walk vertex =>
    follow (normalLabels false false) ⟨0, false, tetrahedron vertex⟩ walk) (fun e => nomatch e)

private def blank : Realization signature :=
  realize signature (fun _ _ _ _ => none) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (endpoint : ClosedReferenceWalk → Fin n),
    (∀ ⦃a b : ClosedReferenceWalk⦄, endpoint a = endpoint b →
      ∀ v : Vertex, R.readout () () a.val v = R.readout () () b.val v) → 24 ≤ n

private theorem blank_rejected : ¬ arena.Law blank := by
  intro h
  have tooFew : 24 ≤ 1 := h (n := 1) (fun _ => 0) (by intros; rfl)
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  let different : Equiv.Perm Vertex := Equiv.swap 0 1
  obtain ⟨path, observed⟩ := normalized_cover_full_holonomy false false different
  obtain ⟨identityPath, identityObserved⟩ :=
    normalized_cover_full_holonomy false false (Equiv.refl Vertex)
  refine ⟨(), path, identityPath, ?_⟩
  intro equal
  have atZero := congrFun equal (0 : Vertex)
  change follow (normalLabels false false) ⟨0, false, tetrahedron 0⟩ path =
    follow (normalLabels false false) ⟨0, false, tetrahedron 0⟩ identityPath at atZero
  rw [observed, identityObserved] at atZero
  have sameSigns := congrArg Reading.signs (Option.some.inj atZero)
  have differentSigns : tetrahedron (different 0) ≠ tetrahedron ((Equiv.refl Vertex) 0) := by
    decide +kernel
  exact differentSigns sameSigns

def family : Registration arena (type_of% @necessary_single_valued_cover_degree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@necessary_single_valued_cover_degree, blank, blank_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual blank blank_rejected
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@necessary_single_valued_cover_degree) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount.auditUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ walk vertex =>
    follow (normalLabels false false) ⟨0, false, tetrahedron vertex⟩ walk) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDevelopingSheetCount
