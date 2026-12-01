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
universe u v
-- The two source types have independent universes. Their pair lives in the maximum.
set_option linter.checkUnivs false in
abbrev Params := Σ I : Type u, Σ R : Type v, Σ _ : Fintype I, Σ _ : DecidableEq I, CommRing R
abbrev sig := signature Params.{u,v} (fun p => Matrix p.1 p.1 p.2.1) (fun p => p.2.1)

def actual : Realization sig.{u,v} :=
  realize sig (fun _ ⟨_,_,fin,eq,ringR⟩ M => letI := fin; letI := eq; letI := ringR; M.det) (fun e => nomatch e)

def stuck : Realization sig.{u,v} :=
  realize sig (fun _ ⟨_,R,_,_,ringR⟩ _ => @OfNat.ofNat R 1 (letI := ringR; inferInstance)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig.{u,v}
  Law r := ∀ {I : Type u} {R : Type v} [fin : Fintype I] [eq : DecidableEq I] [ringR : CommRing R]
    [Nonempty I] (w : I → R) (_ : ∑ a, w a = 1) (L B : Matrix I I R),
    r.readout () ⟨I,R,fin,eq,ringR⟩ (contrast w L B) = 0 ∧
    (∀ σ : Equiv.Perm I, (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (∅ : Finset I).card ≠ 0) ∧
    (∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ : R) *
      ∑ S ∈ (Finset.univ : Finset I).powerset, (-1 : R) ^ S.card *
        (∏ i ∈ Finset.univ \ S, shared w (L (σ i)) (B i)) *
        ∏ i ∈ S, independent w (L (σ i)) (B i)) = 0

private abbrev Index := ULift.{u} Unit
private abbrev Z := ULift.{v} ℤ

private theorem stuck_law : ¬ arena.{u,v}.Law stuck := by
  intro h
  have bad := (h (I := Index.{u}) (R := Z.{v}) (fun _ => 1) (by simp [Index]) 0 0).1
  exact one_ne_zero bad

private theorem dependence : ObservationalDependence sig.{u,v} actual := by
  intro i
  refine ⟨⟨Index, Z, inferInstance, inferInstance, inferInstance⟩, 0, 1, ?_⟩
  change (0 : Matrix Index.{u} Index Z.{v}).det ≠ (1 : Matrix Index Index Z).det
  simp

def source_registration : Registration arena.{u,v} (type_of% (@matching_obstruction.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@matching_obstruction.{u,v}, stuck, stuck_law⟩
  sensitivity := sensitivity _ actual stuck stuck_law
  dependence := dependence

def matching_obstruction_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@matching_obstruction.{u,v}) (Realization sig.{u,v}) Type Unit where
  unitName := `D5.S3.Observer.Tomography.PaletteCovariance.matching_obstruction.__information_unit
  realizationName := `Reg.D5.S3.Observer.Tomography.PaletteCovariance.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u,v} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Tomography.PaletteCovariance
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Observer.Tomography.PaletteCovariance
