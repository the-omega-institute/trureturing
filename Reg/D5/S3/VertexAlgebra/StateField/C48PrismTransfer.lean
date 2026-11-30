import LeanInformationAuditInterface.Contract.Registration
import D5.S3.VertexAlgebra.StateField.C48PrismTransfer
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.Tactic.NormNum

/-! The signed coordinate law detects removal of the cubic's skew readout. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48PrismTransfer

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.StateField.C48PrismTransfer
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped Kronecker

set_option autoImplicit false

noncomputable section

universe r n q

private abbrev scalarSignature := signature (Type r) id (fun R => R → Prop)

private def equality : Realization scalarSignature.{r} :=
  realize _ (fun _ _ x y => x = y) (fun e => nomatch e)

private def withoutEquality : Realization scalarSignature.{r} :=
  realize _ (fun _ _ _ _ => True) (fun e => nomatch e)

private theorem scalarDependence : ObservationalDependence _ equality.{r} := by
  intro role
  refine ⟨ULift.{r} ℤ, (0 : ULift.{r} ℤ), (1 : ULift.{r} ℤ), ?_⟩
  intro h
  exact one_ne_zero (Eq.mp (congrFun h 0) rfl : (1 : ULift.{r} ℤ) = 0)

private def prismLaw (readout : Realization scalarSignature.{r}) : Prop :=
  ∀ {R : Type r} {n : Type n} {q : Type q} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype q] (Ω : n → n → n → R) (S : q → Matrix n n R)
    (_hCyclic : ∀ a b c, Ω a b c = Ω b c a)
    (_hSkew : ∀ a b c, readout.readout () R (Ω a b c) (-Ω a c b))
    (_hS : ∀ u, (S u)ᵀ = S u),
    let A : n → Matrix n n R := fun i => of fun a b => Ω i b a
    let K := ∑ x, A x ⊗ₖ A x
    let Q := ∑ u, vecMulVec (vec (S u)) (vec (S u))
    let Qreshuffled : Matrix (n × n) (n × n) R :=
      of fun p r => Q (r.2, p.2) (r.1, p.1)
    let squares := ∑ u, ∑ i, ∑ j, trace (S u * A i * A j) ^ 2
    (∀ u i j, (K *ᵥ vec (S u)) (j, i) = -trace (S u * A i * A j)) ∧
      trace (K ^ 2 * Q) = squares ∧ trace (K ^ 2 * Qreshuffled) = squares

private abbrev prismArena : Arena where
  signature := scalarSignature.{r}
  Law := prismLaw.{r,n,q}

private theorem prismRejected : ¬ prismArena.{r,n,q}.Law withoutEquality.{r} := by
  intro law
  let Ω : ULift.{n} Unit → ULift.{n} Unit → ULift.{n} Unit → ULift.{r} ℤ := fun _ _ _ => 1
  let S : ULift.{q} Unit → Matrix (ULift.{n} Unit) (ULift.{n} Unit) (ULift.{r} ℤ) :=
    fun _ => of fun _ _ => 1
  have bad := (law Ω S (fun _ _ _ => rfl) (fun _ _ _ => trivial) (fun _ => rfl)).1
    (ULift.up ()) (ULift.up ()) (ULift.up ())
  have signed : (1 : ULift.{r} ℤ) = -1 := by
    simpa [Ω, S, Matrix.mulVec, dotProduct, Fintype.sum_unique, kronecker_apply,
      vec, trace, diag, mul_apply] using bad
  have impossible : (1 : ℤ) = -1 := congrArg ULift.down signed
  norm_num at impossible

private abbrev prismStatement := type_of% @symmetric_prism_transfer.{r,n,q}

private def prismFamily : Registration prismArena.{r,n,q} prismStatement.{r,n,q} where
  actual := equality
  bridge := Iff.rfl
  variation := ⟨@symmetric_prism_transfer, withoutEquality, prismRejected⟩
  sensitivity := sensitivity _ _ _ prismRejected
  dependence := scalarDependence

def prismRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@symmetric_prism_transfer.{r,n,q}) (Realization scalarSignature.{r}) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.StateField.C48PrismTransfer.symmetric_prism_transfer.__information_unit
  realizationName := ``prismFamily
  realizationSource := none
  arena := .source ⟨prismArena⟩
  objectArena := .source ⟨prismArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  generated := false
  realization := .source prismArena ⟨prismFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48PrismTransfer
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48PrismTransfer
