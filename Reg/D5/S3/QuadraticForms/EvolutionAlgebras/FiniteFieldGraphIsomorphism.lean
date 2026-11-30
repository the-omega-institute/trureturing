import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout

/-! The degree of the input matrix in the finite-graph size bound. -/

set_option autoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n * n + 1) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena.{u} : Arena where
  signature := signature
  Law A := ∀ {K : Type u} [Field K] [Finite K] {n : ℕ} (g : Kˣ)
    (C : Matrix (Fin n) (Fin n) K),
    Nat.card (GraphVertex (relations g C)) ≤ 35 * Nat.card Kˣ * A.readout () () n

private theorem rejectedLaw.{u} : ¬ arena.{u}.Law rejected := by
  intro h
  let K := ULift.{u} (ZMod 2)
  let C : Matrix (Fin 1) (Fin 1) K := 0
  let : Nonempty (GraphVertex (relations (1 : Kˣ) C)) :=
    ⟨Sum.inl (Sum.inl (0, 1))⟩
  have hpos : 0 < Nat.card (GraphVertex (relations (1 : Kˣ) C)) := Nat.card_pos
  have hz := h (1 : Kˣ) C
  change Nat.card (GraphVertex (relations (1 : Kˣ) C)) ≤ 35 * Nat.card Kˣ * 0 at hz
  exact (not_le_of_gt hpos) (by simpa only [Nat.mul_zero] using hz)

def graphSizeEvidence.{u} :
    Registration arena.{u} (type_of% @graph_vertex_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@graph_vertex_bound.{u}, rejected, rejectedLaw.{u}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw.{u}
  dependence := by
    intro _
    exact ⟨(), 0, 1, by change (1 : ℕ) ≠ 2; omega⟩


open LeanInformationAudit

def graphSizeRegistration.{u} :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@graph_vertex_bound.{u}) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism.graphSizeUnit
  realizationName := ``graphSizeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨graphSizeEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n * n + 1) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism
