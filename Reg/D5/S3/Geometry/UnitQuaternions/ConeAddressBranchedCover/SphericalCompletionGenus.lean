import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletionGenus
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalActualSurfaceAtlas
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! A readout for the relation between Euler characteristic and genus. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletionGenus

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Topology Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ g => orientableSurfaceEulerValue g) (fun impossible => nomatch impossible)

private def blank : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun impossible => nomatch impossible)

abbrev genusArena : Arena where
  signature := signature
  Law R :=
    let value := R.readout () ()
    CompactSpace CompletedFrameSpace ∧ T2Space CompletedFrameSpace ∧
    PathConnectedSpace CompletedFrameSpace ∧ SecondCountableTopology CompletedFrameSpace ∧
    Nonempty (ChartedSpace EuclideanPlane CompletedFrameSpace) ∧
    CoherentlyOrientedOctantGluing ∧
    ∃ cw : CWComplex (univ : Set CompletedFrameSpace),
      let _instCW := cw
      CWComplex.Finite (univ : Set CompletedFrameSpace) ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 0) = 48 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 1) = 288 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) 2) = 192 ∧
      (∀ n ≥ 3, IsEmpty (Topology.CWComplex.cell (univ : Set CompletedFrameSpace) n)) ∧
      cellEulerCharacteristic cw = -48 ∧
      ∀ g : ℕ, value g = cellEulerCharacteristic cw ↔ g = 25

private theorem blank_rejected : ¬ genusArena.Law blank := by
  rintro ⟨_,_,_,_,_,_,cw,_,_,_,_,_,euler,unique⟩
  have zero : (0 : ℤ) = cellEulerCharacteristic cw := (unique 25).2 rfl
  rw [euler] at zero
  norm_num at zero

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(),0,1,?_⟩
  intro same
  change orientableSurfaceEulerValue 0 = orientableSurfaceEulerValue 1 at same
  norm_num [orientableSurfaceEulerValue] at same

def genusFamily : Registration genusArena (type_of% @spherical_development_oriented_euler_genus) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spherical_development_oriented_euler_genus, blank, blank_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    genusArena.Law actual blank blank_rejected
  dependence := actual_dependence

def genusAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@spherical_development_oriented_euler_genus) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletionGenus.genusUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletionGenus.genusFamily
  realizationSource := none
  generated := false
  arena := .source ⟨genusArena⟩
  objectArena := .source ⟨genusArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source genusArena ⟨genusFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ g => orientableSurfaceEulerValue g)
    (fun impossible => nomatch impossible))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletionGenus
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["arg", "arg", "arg", "arg", "arg", "arg", "arg", "body", "body", "arg", "arg", "arg",
          "arg", "arg", "arg", "body", "fn", "arg", "fn", "arg", "fn"],
        stateBinder := 0, functionOperand := true, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCompletionGenus
