import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Of the already frozen holonomy proofs, the tetrahedral injectivity lemma
is exposed so the minimum-sheet proof can apply it through its owner. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Vertex) (fun _ => Signs)

private def actual : Realization signature :=
  realize signature (fun _ _ v => tetrahedron v) (fun impossible => nomatch impossible)

private def blank : Realization signature :=
  realize signature (fun _ _ _ => tetrahedron 0) (fun impossible => nomatch impossible)

abbrev injectivityArena : Arena where
  signature := signature
  Law r := Function.Injective (r.readout () ())

private theorem blank_rejected : ¬ injectivityArena.Law blank := by
  intro injective
  exact (by decide : (0 : Vertex) ≠ 1) (injective (a₁ := 0) (a₂ := 1) rfl)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(),0,1,?_⟩
  intro equal
  exact (by decide : (0 : Vertex) ≠ 1) (tetrahedron_injective equal)

def injectivityFamily : Registration injectivityArena (type_of% @tetrahedron_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tetrahedron_injective, blank, blank_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    injectivityArena.Law actual blank blank_rejected
  dependence := actual_dependence

def injectivityAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@tetrahedron_injective) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy.injectivityUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy.injectivityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨injectivityArena⟩
  objectArena := .source ⟨injectivityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source injectivityArena ⟨injectivityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => tetrahedron v)
    (fun impossible => nomatch impossible))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg"], stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopingHolonomy
