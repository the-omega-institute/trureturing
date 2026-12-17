import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumBounds.LandauIdentity.Involutions
import D5.S3.QuantumBounds.CHSHSectorMultiplicity
import Reg.Support.UniverseSingleReadout

/-! # Landau identity registration for square-one local settings -/

set_option autoImplicit false
set_option linter.checkUnivs false

namespace Reg.D5.S3.QuantumBounds.LandauIdentity.Involutions

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuantumBounds.CHSHSectorMultiplicity (chsh area)
open _root_.D5.S3.QuantumBounds.LandauIdentity (landau_identity_of_sq_eq_one)
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section
universe u v

-- Keep the captured dictionaries in the order of the source binders.
abbrev SquareIndices :=
  Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Σ _ : DecidableEq m, Σ _ : Fintype n, DecidableEq n

abbrev JointMatrix (p : SquareIndices) := Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℂ

abbrev squareSignature := signature SquareIndices.{u, v} JointMatrix JointMatrix

private def observeSquare (_ : Unit) (p : SquareIndices.{u, v}) (M : JointMatrix p) :
    JointMatrix p :=
  haveI : Fintype p.1 := p.2.2.1
  haveI : DecidableEq p.1 := p.2.2.2.1
  haveI : Fintype p.2.1 := p.2.2.2.2.1
  haveI : DecidableEq p.2.1 := p.2.2.2.2.2
  M ^ 2

def actual : Realization squareSignature.{u, v} :=
  realize squareSignature observeSquare (fun e => nomatch e)

def rejected : Realization squareSignature.{u, v} :=
  realize squareSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := squareSignature.{u, v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [dm : DecidableEq m] [fn : Fintype n] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    A₀ ^ 2 = 1 → A₁ ^ 2 = 1 → B₀ ^ 2 = 1 → B₁ ^ 2 = 1 →
    let S := chsh A₀ A₁ B₀ B₁
    let C := area A₀ A₁ B₀ B₁
    R.readout () ⟨m, n, fm, dm, fn, dn⟩ S = 4 • (1 : Matrix (m × n) (m × n) ℂ) + C

private abbrev singletonIndices : SquareIndices.{u, v} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro law
  let A : Matrix PUnit.{u+1} PUnit.{u+1} ℂ := 1
  let B : Matrix PUnit.{v+1} PUnit.{v+1} ℂ := 1
  have h := law A A B B (one_pow 2) (one_pow 2) (one_pow 2) (one_pow 2)
  change (0 : JointMatrix singletonIndices.{u, v}) = 4 • 1 + area A A B B at h
  simp only [A, B, area, _root_.D5.S3.QuantumBounds.CHSHSectorMultiplicity.commutator,
    sub_self, Matrix.zero_kronecker, neg_zero, add_zero] at h
  let i : PUnit.{u+1} × PUnit.{v+1} := (PUnit.unit, PUnit.unit)
  have hEntry := congrArg (fun M : JointMatrix singletonIndices.{u, v} => M i i) h
  norm_num [Matrix.smul_apply, Matrix.one_apply, nsmul_eq_mul] at hEntry

private theorem squareDependence :
    ObservationalDependence squareSignature.{u, v} actual.{u, v} := by
  intro role
  refine ⟨singletonIndices, 0, 1, ?_⟩
  change (0 : JointMatrix singletonIndices.{u, v}) ^ (2 : ℕ) ≠
    (1 : JointMatrix singletonIndices.{u, v}) ^ (2 : ℕ)
  simp

def evidence : Registration arena.{u, v} (type_of% @landau_identity_of_sq_eq_one.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@landau_identity_of_sq_eq_one.{u, v}, rejected, rejectedLaw⟩
  sensitivity := sensitivity _ actual rejected rejectedLaw
  dependence := squareDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@landau_identity_of_sq_eq_one.{u, v}) (Realization squareSignature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.LandauIdentity.Involutions.unit
  realizationName := `Reg.D5.S3.QuantumBounds.LandauIdentity.Involutions.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature.{u, v} observeSquare (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.LandauIdentity.Involutions
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The left-hand square follows the fourteen binders and the lets for S and C.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace EvenMoment

open _root_.D5.S3.QuantumBounds.LandauIdentity (trace_even_pow_of_sq_eq_one)
open scoped Kronecker

abbrev traceSignature := signature SquareIndices.{u, v} JointMatrix (fun _ => ℂ)

private def observeTrace (_ : Unit) (p : SquareIndices.{u, v}) (M : JointMatrix p) : ℂ :=
  haveI : Fintype p.1 := p.2.2.1
  haveI : Fintype p.2.1 := p.2.2.2.2.1
  M.trace

def actual : Realization traceSignature.{u, v} :=
  realize traceSignature observeTrace (fun e => nomatch e)

def rejected : Realization traceSignature.{u, v} :=
  realize traceSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := traceSignature.{u, v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [dm : DecidableEq m] [fn : Fintype n] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (_hA₀ : A₀ ^ 2 = 1) (_hA₁ : A₁ ^ 2 = 1)
    (_hB₀ : B₀ ^ 2 = 1) (_hB₁ : B₁ ^ 2 = 1) (r : ℕ),
    let S := A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁
    let K := A₀ * A₁ - A₁ * A₀
    let L := B₀ * B₁ - B₁ * B₀
    R.readout () ⟨m, n, fm, dm, fn, dn⟩ (S ^ (2 * r)) =
      ∑ j ∈ (Finset.range (r + 1)).filter Even,
        (r.choose j : ℂ) * (4 : ℂ) ^ (r - j) * (K ^ j).trace * (L ^ j).trace

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro law
  let A : Matrix PUnit.{u+1} PUnit.{u+1} ℂ := 1
  let B : Matrix PUnit.{v+1} PUnit.{v+1} ℂ := 1
  have h := law A A B B (one_pow 2) (one_pow 2) (one_pow 2) (one_pow 2) 0
  change (0 : ℂ) = _ at h
  simp [Finset.range_one, Finset.filter_singleton, Matrix.trace_one] at h

private theorem traceDependence :
    ObservationalDependence traceSignature.{u, v} actual.{u, v} := by
  intro role
  refine ⟨singletonIndices, 0, 1, ?_⟩
  change (0 : JointMatrix singletonIndices.{u, v}).trace ≠
    (1 : JointMatrix singletonIndices.{u, v}).trace
  simp [Matrix.trace_one]

def evidence : Registration arena.{u, v} (type_of% @trace_even_pow_of_sq_eq_one.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_even_pow_of_sq_eq_one.{u, v}, rejected, rejectedLaw⟩
  sensitivity := sensitivity _ actual rejected rejectedLaw
  dependence := traceDependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@trace_even_pow_of_sq_eq_one.{u, v}) (Realization traceSignature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.LandauIdentity.Involutions.EvenMoment.unit
  realizationName := `Reg.D5.S3.QuantumBounds.LandauIdentity.Involutions.EvenMoment.evidence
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
    owner := `D5.S3.QuantumBounds.LandauIdentity.Involutions
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The left-hand trace follows the fifteen binders and the lets for S, K and L.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenMoment

end
end Reg.D5.S3.QuantumBounds.LandauIdentity.Involutions
