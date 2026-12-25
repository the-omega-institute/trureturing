import D5.S3.Quantum.Algebra.AffineWalsh.AxisWalshAlgebra
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift

/-! Observe the actual constant-output row of the proposed Walsh image. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisWalshAlgebra

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
noncomputable section
universe u_1

private abbrev rowSignature : Signature where
  Params := Type u_1
  State K := Matrix (Fin 4) (Fin 4) K
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ K := (Fin 4) → K
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization rowSignature.{u_1} :=
  realize rowSignature (fun _ _ M => M 0) (fun e => nomatch e)

private def rejected : Realization rowSignature.{u_1} :=
  realize rowSignature (fun _ _ M _ => M 0 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := rowSignature.{u_1}
  Law O := ∀ (K : Type u_1) [Field K] [CharZero K] (M : Matrix (Fin 4) (Fin 4) K),
    (∃ N ∈ Algebra.adjoin K
        (Set.range fun ab : Fin 4 × Fin 4 => (Algebra.ofId ℚ K).mapMatrix (affineAxis ab.1 ab.2)),
      let W := (Algebra.ofId ℚ K).mapMatrix axisWalsh
      W * N * W = M) ↔ ∀ j ≠ 0, O.readout () K M j = 0

private def forbiddenEntry : Matrix (Fin 4) (Fin 4) (ULift.{u_1} ℚ) :=
  Matrix.single 0 1 1

private theorem rejected_law : ¬ arena.{u_1}.Law rejected := by
  intro h
  let : CharZero (ULift.{u_1} ℚ) :=
    ⟨fun _ _ hcast => Nat.cast_injective (congrArg ULift.down hcast : (_ : ℚ) = _)⟩
  have hOut := (h (ULift.{u_1} ℚ) forbiddenEntry).mpr (fun _ _ => by
    change forbiddenEntry 0 0 = 0
    simp [forbiddenEntry])
  have hForbidden := (axisForwardWalshImage_iff_lowerBlock (ULift.{u_1} ℚ) forbiddenEntry).mp hOut
  have hOne := hForbidden 1 (by decide)
  simp [forbiddenEntry] at hOne

private theorem actual_dependence : ObservationalDependence rowSignature.{u_1} actual := by
  intro _
  refine ⟨ULift.{u_1} ℚ, forbiddenEntry, 0, ?_⟩
  intro h
  have atOne := congrFun h 1
  change forbiddenEntry 0 1 = 0 at atOne
  simp [forbiddenEntry] at atOne

def family : Registration arena.{u_1} (type_of% @axisForwardWalshImage_iff_lowerBlock.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@axisForwardWalshImage_iff_lowerBlock.{u_1}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro a
      exact nomatch a
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axisForwardWalshImage_iff_lowerBlock.{u_1}) (Realization rowSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.axisForwardWalshImage_iff_lowerBlock.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisWalshAlgebra.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ _ M => M 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisWalshAlgebra
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisWalshAlgebra
