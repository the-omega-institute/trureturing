import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumBounds.CHSHTraceMoments
import Reg.Support.UniverseSingleReadout

/-! # CHSH trace moment registrations -/

set_option autoImplicit false
set_option linter.checkUnivs false

namespace Reg.D5.S3.QuantumBounds.CHSHTraceMoments

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuantumBounds.CHSHSectorMultiplicity
open _root_.D5.S3.QuantumBounds.CHSHTraceMoments
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Matrix

noncomputable section
universe u v

abbrev TraceIndices :=
  Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Σ _ : Fintype n, Σ _ : DecidableEq m, DecidableEq n

abbrev JointMatrix (p : TraceIndices) := Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℂ

abbrev traceSignature := signature TraceIndices.{u, v} JointMatrix (fun _ => ℂ)

private def observeTrace (_ : Unit) (p : TraceIndices.{u, v}) (M : JointMatrix p) : ℂ :=
  haveI : Fintype p.1 := p.2.2.1
  haveI : Fintype p.2.1 := p.2.2.2.1
  M.trace

def actual : Realization traceSignature.{u, v} :=
  realize traceSignature observeTrace (fun e => nomatch e)

def rejected : Realization traceSignature.{u, v} :=
  realize traceSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev singletonIndices : TraceIndices.{u, v} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance, inferInstance, inferInstance, inferInstance⟩

private abbrev singletonIdentity.{w} : Matrix PUnit.{w+1} PUnit.{w+1} ℂ := 1

private theorem identityInvolution {i : Type u} [Fintype i] [DecidableEq i] :
    (1 : Matrix i i ℂ).IsHermitian ∧ (1 : Matrix i i ℂ) ^ 2 = 1 :=
  ⟨Matrix.isHermitian_one, one_pow _⟩

private theorem traceDependence :
    ObservationalDependence traceSignature.{u, v} actual.{u, v} := by
  intro role
  refine ⟨singletonIndices, 0, 1, ?_⟩
  change (0 : Matrix (PUnit.{u+1} × PUnit.{v+1}) (PUnit.{u+1} × PUnit.{v+1}) ℂ).trace ≠
    (1 : Matrix (PUnit.{u+1} × PUnit.{v+1}) (PUnit.{u+1} × PUnit.{v+1}) ℂ).trace
  simp [Matrix.trace_one]

local notation "Involution(" A ")" => (Matrix.IsHermitian A ∧ A ^ 2 = 1)

namespace Mixed

abbrev arena : Arena where
  signature := traceSignature.{u, v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Involution(A₀) → Involution(A₁) → ∀ (r k : ℕ),
      R.readout () ⟨m, n, fm, fn, dm, dn⟩
        (chsh A₀ A₁ B₀ B₁ ^ (2 * r + 1) * area A₀ A₁ B₀ B₁ ^ (k + 1)) = 0

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro law
  have h := law singletonIdentity.{u} singletonIdentity.{u}
    singletonIdentity.{v} singletonIdentity.{v} identityInvolution identityInvolution 0 0
  exact one_ne_zero h

def evidence : Registration arena.{u, v} (type_of% @trace_odd_pow_mul_area_pow.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_odd_pow_mul_area_pow.{u, v}, rejected, rejectedLaw⟩
  sensitivity := sensitivity _ actual rejected rejectedLaw
  dependence := traceDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@trace_odd_pow_mul_area_pow.{u, v}) (Realization traceSignature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHTraceMoments.Mixed.unit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHTraceMoments.Mixed.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature.{u, v} observeTrace (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHTraceMoments
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Mixed

namespace Odd

abbrev arena : Arena where
  signature := traceSignature.{u, v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Involution(A₀) → Involution(A₁) → Involution(B₀) → Involution(B₁) → ∀ (r : ℕ),
      R.readout () ⟨m, n, fm, fn, dm, dn⟩ (chsh A₀ A₁ B₀ B₁ ^ (2 * r + 1)) =
        (4 : ℂ) ^ r * (chsh A₀ A₁ B₀ B₁).trace

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro law
  let A := singletonIdentity.{u}
  let B := singletonIdentity.{v}
  have h := law A A B B identityInvolution identityInvolution
    identityInvolution identityInvolution 0
  change (1 : ℂ) = (4 : ℂ) ^ (0 : ℕ) * (chsh A A B B).trace at h
  simp only [A, B, chsh, pow_zero, one_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_kronecker, Matrix.trace_one] at h
  norm_num at h

def evidence : Registration arena.{u, v} (type_of% @trace_odd_pow.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_odd_pow.{u, v}, rejected, rejectedLaw⟩
  sensitivity := sensitivity _ actual rejected rejectedLaw
  dependence := traceDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@trace_odd_pow.{u, v}) (Realization traceSignature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHTraceMoments.Odd.unit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHTraceMoments.Odd.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature.{u, v} observeTrace (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHTraceMoments
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Odd
end
end Reg.D5.S3.QuantumBounds.CHSHTraceMoments
