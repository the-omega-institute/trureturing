import D5.S3.HomologicalAlgebra.SurfaceCurl.ConnectedFaceRemoval
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.SurfaceCurl.TwoFaceSurface
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the curl of the edge functions that are closed at the remaining faces. The rejected
realization replaces the curl by zero. One edge between two removed faces refutes it. -/

compile_only_with_mathlib

namespace Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.ConnectedFaceRemoval

open _root_.D5.S3.HomologicalAlgebra.SurfaceCurl.ConnectedFaceRemoval
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (Multigraph GroupOps)
open _root_.Reg.Support.SurfaceCurl.TwoFaceSurface

noncomputable section

namespace RemovedFaces

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ E : Type u, Σ F : Type v, Σ _ : Multigraph E F, Σ A : Type w,
  Σ relation : A → A → Prop, Σ _ : GroupOps A relation, F → Omega.Bool

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v, w} (fun p =>
    Omega.Subtype (p.2.2.1.ClosedOff p.2.2.2.2.2.1
      (fun f => Omega.Eq (p.2.2.2.2.2.2 f) Omega.Bool.true)))
    (fun p => p.2.1 → p.2.2.2.1)

private def actual : Realization sig.{u, v, w} :=
  realize sig (fun _ p c => p.2.2.1.curl p.2.2.2.2.2.1 c.val)
    (fun e => nomatch e)

/-- The curl is replaced by zero. -/
private def rejected : Realization sig.{u, v, w} :=
  realize sig (fun _ p _ _ => p.2.2.2.2.2.1.zero) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law R := ∀ {E : Type u} {F : Type v} (M : Multigraph E F)
    {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)
    (connected : ∀ f g, M.Linked f g) (S : F → Omega.Bool) (f₀ : F)
    (removed : Omega.Eq (S f₀) Omega.Bool.true),
    Omega.And
      ((M.closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
        (fun c => M.Closed G c.val)).CommLaws
      (((M.closedOffGroup law (fun f => Omega.Eq (S f) Omega.Bool.true)).quotient
          (fun c => M.Closed G c.val)).IsIso
        (G.functionsOn (fun f => Omega.And (Omega.Eq (S f) Omega.Bool.true)
          (Omega.Not (Omega.Eq f f₀))))
        (fun c => R.readout () ⟨E, F, M, A, relation, G, S⟩ c)
        (M.removedLift law (M.enumerationOfConnected connected f₀) connected S f₀ removed))

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  have g := (h surface.{u, v} bits_laws.{w} linked (fun _ => true) ⟨false⟩ rfl).2.2.2.2
    (fun _ => one) ⟨true⟩ ⟨rfl, fun e => nomatch e⟩
  exact bit_ne_zero g.symm

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨PUnit, ULift Bool, surface, ULift Bool, Eq, bits, fun _ => true⟩,
    ⟨fun _ => one, fun _ outside => (outside rfl).elim⟩,
    ⟨fun _ => bits.zero, fun _ outside => (outside rfl).elim⟩, fun h => ?_⟩
  exact bit_ne_zero (congrFun h ⟨false⟩)

def source : Registration arena.{u, v, w} (type_of% @curl_coordinates_on_removed_faces.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@curl_coordinates_on_removed_faces, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@curl_coordinates_on_removed_faces.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``curl_coordinates_on_removed_faces "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p c => p.2.2.1.curl p.2.2.2.2.2.1 c.val)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceCurl.ConnectedFaceRemoval
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "body"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RemovedFaces

end

end Reg.D5.S3.HomologicalAlgebra.SurfaceCurl.ConnectedFaceRemoval
