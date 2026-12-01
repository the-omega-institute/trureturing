import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Observer.Tomography.PaletteCovariance
import Mathlib.Algebra.Ring.ULift

namespace Reg.D5.S3.Observer.Tomography.PaletteCovariance

open LeanInformationAudit
open _root_.D5.S3.Observer.Tomography.PaletteCovariance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open Finset Matrix
open scoped BigOperators Matrix

noncomputable section
universe u
abbrev Params := Σ I : Type u, Σ _ : Fintype I, DecidableEq I
def States (p : Params.{u}) : Type u :=
  letI := p.2.1
  letI := p.2.2
  (Preparation p.1 → ℝ) × (Preparation p.1 → ℝ)
def Profiles (p : Params.{u}) : Type u :=
  letI := p.2.1
  {w : p.1 → ℝ // ∑ a, w a = 1} → Matrix p.1 p.1 ℝ → Matrix p.1 p.1 ℝ → ℝ
abbrev sig := signature Params.{u} States Profiles

def actual : Realization sig.{u} :=
  realize sig (fun _ ⟨_,fin,eq⟩ p => letI := fin; letI := eq; contrastProfile p)
    (fun e => nomatch e)
def direct : Realization sig.{u} :=
  realize sig (fun _ ⟨_,fin,eq⟩ _ => letI := fin; letI := eq; fun _ _ _ => (1 : ℝ))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {I : Type u} [fin : Fintype I] [eq : DecidableEq I] [Nonempty I],
    ∃ p : (Preparation I → ℝ) × (Preparation I → ℝ),
      IsProbability p.1 ∧ IsProbability p.2 ∧ p.1 ≠ p.2 ∧ r.readout () ⟨I,fin,eq⟩ p = (fun _ _ _ => (0 : ℝ))

private abbrev Index := ULift.{u} Unit
private theorem direct_law : ¬ arena.{u}.Law direct := by
  intro h
  obtain ⟨p,_,_,ne,same⟩ := h (I := Index)
  let w : {w : Index → ℝ // ∑ a, w a = 1} := ⟨fun _ => 1, by simp [Index]⟩
  exact one_ne_zero (congrFun (congrFun (congrFun same w) 0) 0)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  let _ : Nonempty (Preparation Index.{u}) := ⟨⟨matchingKey 1 ∅, 1, ∅, rfl⟩⟩
  let z : Preparation Index.{u} → ℝ := fun _ => 0
  let o : Preparation Index.{u} → ℝ := fun _ => 1
  refine ⟨⟨Index, inferInstance, inferInstance⟩, (z,z), (z,o), ?_⟩
  change contrastProfile (z,z) ≠ contrastProfile (z,o)
  intro he
  let E : Matrix Index Index ℝ := Matrix.of fun _ _ => 1
  have hm (t : Preparation Index) : response t (fun _ => 1) E E = 1 := by
    simp [response,mean,shared,E,Index]
    split <;> rfl
  let w : {w : Index → ℝ // ∑ a, w a = 1} := ⟨fun _ => 1, by simp [Index]⟩
  have impossible := congrFun (congrFun (congrFun he w) E) E
  simp [contrastProfile,reading,z,o,w,hm] at impossible

def source_registration : Registration arena.{u} (type_of% (@matching_obstruction.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@matching_obstruction.{u}, direct, direct_law⟩
  sensitivity := sensitivity _ actual direct direct_law
  dependence := dependence

def matching_obstruction_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@matching_obstruction.{u}) (Realization sig.{u}) Type Unit where
  unitName := `D5.S3.Observer.Tomography.PaletteCovariance.matching_obstruction.__information_unit
  realizationName := `Reg.D5.S3.Observer.Tomography.PaletteCovariance.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Tomography.PaletteCovariance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg","body","arg","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Observer.Tomography.PaletteCovariance
