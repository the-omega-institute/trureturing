import LeanInformationAuditInterface.Contract.Registration
import D5.S3.VertexAlgebra.GenusFive.DescendantBlockFourthTrace
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift

/-! Source-bound audit of the scalar identity in the rectangular coupling. -/

namespace Reg.D5.S3.VertexAlgebra.GenusFive.DescendantBlockFourthTrace

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

universe u v w

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ (R : Type u) (Y : Type w), Σ _ : CommSemiring R, DecidableEq Y

private abbrev couplingSignature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u, w}
    (fun p => p.1) (fun p => Matrix p.2.1 p.2.1 p.1)

private def couplingReadout (p : Params.{u, w}) (z : p.1) : Matrix p.2.1 p.2.1 p.1 :=
  letI : CommSemiring p.1 := p.2.2.1
  letI : DecidableEq p.2.1 := p.2.2.2
  z • 1

private def coupling : Realization couplingSignature.{u, w} :=
  realize _ (fun _ => couplingReadout) (fun e => nomatch e)

private def constantIdentity : Realization couplingSignature.{u, w} :=
  realize _ (fun _ p _ =>
    letI : CommSemiring p.1 := p.2.2.1
    letI : DecidableEq p.2.1 := p.2.2.2
    1) (fun e => nomatch e)

private def couplingLaw (readout : Realization couplingSignature.{u, w}) : Prop :=
  ∀ {R : Type u} {X : Type v} {Y : Type w} [r : CommSemiring R]
    [Fintype X] [Fintype Y] [DecidableEq X] [eqY : DecidableEq Y]
    (A : Matrix X X R) (B : Matrix X Y R) (C : Matrix Y X R) (a d z : R)
    (_hAB : A * B = a • B) (_hCA : C * A = a • C)
    (_hCB : C * B = readout.readout () ⟨R, Y, r, eqY⟩ z),
    trace (fromBlocks A B C (d • (1 : Matrix Y Y R)) ^ 4) =
      trace (A ^ 4) + (Fintype.card Y : R) *
        (d ^ 4 + 4 * z * (a ^ 2 + a * d + d ^ 2) + 2 * z ^ 2)

private abbrev couplingArena : Arena := ⟨couplingSignature.{u, w}, couplingLaw.{u, v, w}⟩

private theorem couplingRejected : ¬ couplingArena.{u, v, w}.Law constantIdentity := by
  let B : Matrix PUnit.{v+1} PUnit.{w+1} (ULift.{u} ℕ) := fun _ _ => 1
  let C : Matrix PUnit.{w+1} PUnit.{v+1} (ULift.{u} ℕ) := fun _ _ => 1
  have hBC : B * C = 1 := by
    apply Matrix.ext
    intro i j
    cases i
    cases j
    rw [Matrix.mul_apply]
    simp [B, C]
  have hCB : C * B = 1 := by
    apply Matrix.ext
    intro i j
    cases i
    cases j
    rw [Matrix.mul_apply]
    simp [B, C]
  intro h
  have bad := h (R := ULift.{u} ℕ) 0 B C 0 0 0
    (by simp) (by simp) hCB
  have square :
      fromBlocks 0 B C (0 : Matrix PUnit.{w+1} PUnit.{w+1} (ULift.{u} ℕ)) ^ 2 =
        fromBlocks 1 0 0 1 := by
    simp [pow_two, Matrix.fromBlocks_multiply, hBC, hCB]
  rw [zero_smul, show (4 : ℕ) = 2 + 2 from rfl, pow_add, square] at bad
  simp [trace, diag_apply] at bad
  exact (by decide : (2 : ℕ) ≠ 0) (congrArg ULift.down bad)

private theorem couplingDependence : ObservationalDependence _ coupling.{u, w} := by
  intro role
  refine ⟨⟨ULift.{u} ℕ, PUnit.{w+1}, inferInstance, inferInstance⟩, 0, 1, ?_⟩
  intro h
  have hentry := congrArg (fun m => (m PUnit.unit PUnit.unit).down) h
  exact (by decide : (0 : ℕ) ≠ 1) (by simpa [coupling, realize, couplingReadout] using hentry)

private abbrev couplingStatement : Prop := type_of% @trace_fromBlocks_pow_four.{u, v, w}

private def couplingFamily : Registration couplingArena.{u, v, w} couplingStatement.{u, v, w} where
  actual := coupling
  bridge := Iff.rfl
  variation := ⟨@trace_fromBlocks_pow_four, constantIdentity, couplingRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ couplingRejected
  dependence := couplingDependence

def couplingAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@trace_fromBlocks_pow_four.{u, v, w}) (Realization couplingSignature.{u, w}) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.GenusFive.DescendantBlockFourthTrace.couplingUnit
  realizationName := ``couplingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨couplingArena⟩
  objectArena := .source ⟨couplingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source couplingArena ⟨couplingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ => couplingReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.GenusFive.DescendantBlockFourthTrace
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.VertexAlgebra.GenusFive.DescendantBlockFourthTrace
