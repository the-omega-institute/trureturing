import D5.S3.ObserverMemory.CellNetworks.StaggeredCube
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The relabellings of the cube by a translation and a staggered rotation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.ObserverMemory.CellNetworks.StaggeredCube

open Equiv
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.ObserverMemory.CellNetworks.Symmetries
open _root_.D5.S3.ObserverMemory.CellNetworks.StaggeredCube

private theorem cubeSymmetry_ne : cubeSymmetry 0 0 ≠ cubeSymmetry 0 1 := by
  intro h
  have h0 : (0 : ZMod 3) + ((-1 : ℤˣ) ^ (0 + 0)) • (0 : ZMod 3) =
    0 + ((-1 : ℤˣ) ^ (0 + 0)) • (1 : ZMod 3) := congrArg (fun g => g.axes 0 0) h
  exact absurd h0 (by decide)

namespace MemCubeNetworkSymmetriesIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Cube)
    (fun _ => ZMod 3)
    (fun _ => Relabelling 3 Cube)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p a => cubeSymmetry p a)
    (fun e => nomatch e)

/-- Only one relabelling is declared to be a symmetry. -/
private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => cubeSymmetry 0 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ g : Relabelling 3 Cube,
    g ∈ cubeNetwork.symmetries ↔ ∃ a b, g = F.readout () a b

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, h⟩ := (law _).1 ((mem_cubeNetwork_symmetries_iff _).2 ⟨0, 1, rfl⟩)
  exact cubeSymmetry_ne h.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨0, 0, 1, cubeSymmetry_ne⟩

noncomputable def source : Registration arena (type_of% @mem_cubeNetwork_symmetries_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_cubeNetwork_symmetries_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_cubeNetwork_symmetries_iff)
    (Realization signature) Unit Unit where
  unitName := .str ``mem_cubeNetwork_symmetries_iff "__information_unit"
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
  readout := some
    (realize signature (fun _ p a => cubeSymmetry p a)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.StaggeredCube
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemCubeNetworkSymmetriesIff

namespace ExistsUniqueCubeNetworkSymmetry

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Cube)
    (fun _ => Relabelling 3 Cube)
    (fun _ => Cube)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p a => a.cells p)
    (fun e => nomatch e)

/-- Every cell is declared to be moved to the corner at the origin. -/
private noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ (i j : Cube) (k l : ZMod 3),
    ∃! g : Relabelling 3 Cube, g ∈ cubeNetwork.symmetries ∧ F.readout () i g = j ∧
      g.axes i k = l

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, ⟨_, h, _⟩, _⟩ := law 0 1 0 0
  have h0 : (0 : ZMod 2) = 1 := congrFun h 0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, cubeSymmetry 0 0, cubeSymmetry 1 0, fun h => ?_⟩
  have h0 : (0 : ZMod 2) + 0 = 0 + 1 := congrFun h 0
  exact absurd h0 (by decide)

noncomputable def source : Registration arena (type_of% @existsUnique_cubeNetwork_symmetry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_cubeNetwork_symmetry, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@existsUnique_cubeNetwork_symmetry)
    (Realization signature) Unit Unit where
  unitName := .str ``existsUnique_cubeNetwork_symmetry "__information_unit"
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
  readout := some
    (realize signature (fun _ p a => a.cells p)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.CellNetworks.StaggeredCube
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsUniqueCubeNetworkSymmetry

end Reg.D5.S3.ObserverMemory.CellNetworks.StaggeredCube
