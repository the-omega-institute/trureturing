import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Reg.D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation

open LeanInformationAudit
open _root_.D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped InnerProductSpace
open Module

noncomputable section
universe u v

abbrev Params := Σ E : Type u, Σ n : NormedAddCommGroup E, @InnerProductSpace ℝ E _ n.toSeminormedAddCommGroup

abbrev sig := signature Params.{u} (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization sig.{u} := realize sig (fun _ _ x => |x|) (fun e => nomatch e)
def stuck : Realization sig.{u} := realize sig (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law r := ∀ {E : Type u} {ι : Type v} [n : NormedAddCommGroup E] [ip : InnerProductSpace ℝ E]
    [Finite ι] (A : ι → E ≃ₗᵢ[ℝ] E), 2 ≤ Module.rank ℝ E →
    ((∃ a b : E, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫_ℝ = 0 ∧
      ∀ i j, r.readout () ⟨E,n,ip⟩ ⟪A i a, A j b⟫_ℝ = 0 ↔ i = j) ↔
      ∀ i j, i ≠ j → (∃ x, A i x ≠ A j x) ∧ (∃ x, A i x ≠ -(A j x)))

private theorem stuck_law : ¬ arena.{u,v}.Law stuck := by
  intro law
  let E := EuclideanSpace ℝ (ULift.{u} (Fin 2))
  let I := ULift.{v} Unit
  let A : I → E ≃ₗᵢ[ℝ] E := fun _ => LinearIsometryEquiv.refl ℝ E
  have dim : 2 ≤ Module.rank ℝ E := by rw [← finrank_eq_rank]; simp [E, finrank_euclideanSpace]
  have h := (law A dim).mpr (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  obtain ⟨a,b,_,_,_,separates⟩ := h
  exact one_ne_zero ((separates (ULift.up ()) (ULift.up ())).mpr rfl)

def source_registration : Registration arena.{u,v} (type_of% (@orthonormal_separation_iff.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orthonormal_separation_iff.{u,v}, stuck, stuck_law⟩
  sensitivity := sensitivity _ actual stuck stuck_law
  dependence := by
    intro _
    let V := EuclideanSpace ℝ (ULift.{u} (Fin 2))
    refine ⟨⟨V, inferInstance, inferInstance⟩, 0, 1, ?_⟩
    change |(0:ℝ)| ≠ |1|
    norm_num

def orthonormal_separation_iff_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@orthonormal_separation_iff.{u,v}) (Realization sig.{u}) Type Unit where
  unitName := `D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation.orthonormal_separation_iff.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.LinearAlgebra.LinearMap.FiniteFamilySeparation
