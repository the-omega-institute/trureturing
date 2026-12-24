import D5.S3.Combinatorics.Permutations.DeltaSwapTranspose
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutations.DeltaSwapTranspose

open _root_.D5.S3.Combinatorics.Permutations.DeltaSwapTranspose
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def two : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

/-- The observation is the side of the matrix in the count `2 * S - 1` of displacements. -/
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {S : ℕ} (l : List (DeltaSwap (S * S))),
    (l.map swapPerm).prod = transposition S →
      2 * (R.readout () () S : ℕ) - 1 ≤ 3 ^ l.length ∧
        ((∀ s ∈ l, ∀ b ∈ s.mask, antidiagonal S b = antidiagonal S (b + s.shift)) →
          S ≤ 2 ^ l.length)

/-- A matrix with one cell is transposed without any swap, but a side read as `2` would
require three displacements. -/
private theorem two_rejected : ¬ arena.Law two := by
  intro h
  have h1 : 2 * 2 - 1 ≤ 3 ^ 0 := (h (S := 1) []
    (Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _)).1
  exact absurd h1 (by decide)

def boundsFamily : Registration arena (type_of% (@delta_swap_transpose_lower_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@delta_swap_transpose_lower_bounds, two, two_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ two_rejected
  dependence := depends

def boundsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@delta_swap_transpose_lower_bounds) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Permutations.DeltaSwapTranspose.delta_swap_transpose_lower_bounds.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutations.DeltaSwapTranspose.boundsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨boundsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.DeltaSwapTranspose
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Permutations.DeltaSwapTranspose
