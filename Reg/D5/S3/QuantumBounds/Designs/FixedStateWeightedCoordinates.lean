import D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuantumBounds.Designs.FixedStateObservableGram (densityMatrix)
open _root_.D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates

noncomputable section

universe u

private abbrev dimensionSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization dimensionSignature :=
  realize dimensionSignature (fun _ _ n => n - 1) (fun e => nomatch e)

private def rejected : Realization dimensionSignature :=
  realize dimensionSignature (fun _ _ n => n - 1 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := dimensionSignature
  Law R := ∀ {d : Type u} [Fintype d] [LinearOrder d]
    (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1),
    let r := (densityMatrix (diagonalState p hp ht)).rank
    Module.finrank ℝ (Coordinates p) = R.readout () () (r * (2 * Fintype.card d - r))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  let p : ULift.{u} (Fin 1) → ℝ := fun _ => 1
  have hp : ∀ i, 0 ≤ p i := fun _ => zero_le_one
  have ht : ∑ i, p i = 1 := by simp [p]
  have hbad := h p hp ht
  have hgood := coordinate_finrank p hp ht
  dsimp only at hbad hgood
  change Module.finrank ℝ (Coordinates p) = _ - 1 + 1 at hbad
  omega

def source : Registration arena.{u} (type_of% @coordinate_finrank.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coordinate_finrank.{u}, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law
    actual rejected rejected_fails
  dependence := by
    intro role
    exact ⟨(), 1, 2, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coordinate_finrank.{u}) (Realization dimensionSignature) Unit Unit where
  unitName := `D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates.coordinate_finrank.audit
  realizationName := `Reg.D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimensionSignature (fun _ _ n => n - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates
