import D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.Rat

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
  (shear diagonalMaps shear_closure)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open private triangularMaps from D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators

universe u v
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

private abbrev Coordinates := Σ _ : Type u, Σ K : Type v, Field K
private abbrev State (ι : Type u) (K : Type v) := K × K × (ι → K)

private abbrev closureSignature : Signature where
  Params := Coordinates.{u,v}
  State p := Set (Function.End (State p.1 p.2.1))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Submonoid (Function.End (State p.1 p.2.1))
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization closureSignature.{u,v} :=
  realize closureSignature (fun _ _ generators => Submonoid.closure generators) (fun e => nomatch e)

private def rejected : Realization closureSignature.{u,v} :=
  realize closureSignature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := closureSignature.{u,v}
  Law R := ∀ {ι : Type u} {K : Type v} [Field K],
    R.readout () ⟨ι, K, ‹Field K›⟩ (insert (shear : Function.End (State ι K)) diagonalMaps) =
      triangularMaps

private theorem closure_not_bot {ι : Type u} {K : Type v} [Field K] :
    Submonoid.closure (insert (shear : Function.End (State ι K)) diagonalMaps) ≠ ⊥ := by
  intro eq
  have member : (shear : Function.End (State ι K)) ∈
      Submonoid.closure (insert shear diagonalMaps) :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  rw [eq, Submonoid.mem_bot] at member
  have e := congrArg (fun f : Function.End (State ι K) => (f (0, 1, fun _ => 0)).1) member
  change (0 : K) + 1 = 0 at e
  simp at e

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have bad : (⊥ : Submonoid (Function.End (State (ULift.{u} Unit) (ULift.{v} ℚ)))) =
      triangularMaps := law
  exact (closure_not_bot (ι := ULift.{u} Unit) (K := ULift.{v} ℚ))
    (shear_closure.trans bad.symm)

private theorem actual_dependence : ObservationalDependence closureSignature.{u,v} actual := by
  intro role
  cases role
  refine ⟨⟨ULift.{u} Unit, ULift.{v} ℚ, inferInstance⟩,
    insert shear diagonalMaps, ∅, ?_⟩
  change Submonoid.closure (insert (shear : Function.End (State (ULift.{u} Unit) (ULift.{v} ℚ)))
    diagonalMaps) ≠ Submonoid.closure ∅
  rw [Submonoid.closure_empty]
  exact closure_not_bot

def family : Registration arena (type_of% @shear_closure.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shear_closure.{u,v}, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other different
      exact False.elim (different (Subsingleton.elim _ _))
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shear_closure.{u,v}) (Realization closureSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.shear_closure.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize closureSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
    definition := none
    -- The original inserted generator also captures the Field dictionary.
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.CoupledLaneGenerators
