import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts
open _root_.D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts
open _root_.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity (cutSign indicator)
open _root_.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh (Route fourier)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev cutSignature := SingleDependentReadout.signature Experiment (fun e => Route e.length) (fun _ => ℝ)
def actual : Realization cutSignature :=
  realize cutSignature (fun _ e i => measured e i) (fun e => nomatch e)

def erased : Realization cutSignature :=
  realize cutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def input : Experiment := ⟨1,{∅}⟩

private theorem depends : ObservationalDependence cutSignature actual := by
  intro _
  refine ⟨input,(∅:Route 1),({0}:Route 1),?_⟩
  change SharpSpectrum.sign ({∅}:Finset (Route 1)) ∅ ≠ SharpSpectrum.sign ({∅}:Finset (Route 1)) {0}
  norm_num [SharpSpectrum.sign,cutSign,indicator]

abbrev cutArena : Arena where
  signature := cutSignature
  Law observer := ∀ e, cutLaw e (observer.readout () e)

private theorem erased_fails : ¬cutArena.Law erased := by
  intro H
  have bare : sharp input := (H input).1.mpr (by
    intro B _
    change fourier (fun _ : Route 1 => (0:ℝ)) B=0
    simp [fourier])
  have contra := bare.2.1 (∅:Route 1)
  change (∅:Route 1)∈({∅}:Finset (Route 1)) ↔ (∅:Route 1)ᶜ∈({∅}:Finset (Route 1)) at contra
  exact (by decide : ¬((∅:Route 1)∈({∅}:Finset (Route 1)) ↔ (∅:Route 1)ᶜ∈({∅}:Finset (Route 1)))) contra

def registrationEvidence : Registration cutArena (type_of% (@folded_cube_sharp_cuts)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@folded_cube_sharp_cuts, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cutArena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@folded_cube_sharp_cuts) (Realization cutSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts.folded_cube_sharp_cuts.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cutArena⟩
  objectArena := .source ⟨cutArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cutSignature (fun _ e i => measured e i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects which exposure route is tested for membership in the cut.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts
