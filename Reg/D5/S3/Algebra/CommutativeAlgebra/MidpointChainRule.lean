import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule
import Reg.Support.UniverseSingleReadout

/-! Observations of the two finite differences. The rejected families have the value zero and are
refuted by the step from zero to two with midpoint one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule
open Omega (CommRingOps intRing intRingLaws)
open Omega.Calculus (CoordinatePolynomial)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev two : Omega.Int := .ofNat Omega.Nat.zero.succ.succ

private abbrev constantZero : Unit → Omega.Int := fun _ => Omega.Int.zero

namespace ChainRule

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ I : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation,
      Σ _ : I → A, I → A)
    (fun p => CoordinatePolynomial p.1 p.2.1) (fun p => p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => p.2.2.2.1.sub (x.value p.2.2.2.1 p.2.2.2.2.2)
      (x.value p.2.2.2.1 p.2.2.2.2.1))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.2.1.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A I : Type} {relation : A → A → Prop} {r : CommRingOps A relation}
    (_ : r.Laws) {m x₀ x : I → A} (F : CoordinatePolynomial A I)
    (_ : Omega.Nat.le F.degree Omega.Nat.zero.succ.succ)
    (_ : CoordinatePolynomial.IsMidpoint r m x₀ x),
    r.eqv (R.readout () ⟨A, I, relation, r, x₀, x⟩ F)
      (F.derivative r m (fun i => r.sub (x i) (x₀ i)))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (h intRingLaws (m := fun _ => Omega.Int.one) (x₀ := constantZero) (x := fun _ => two)
      (.coordinate ()) (Omega.Nat.le_succ _) (fun _ => Omega.rfl)))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Unit, Omega.Eq, intRing, constantZero, fun _ => two⟩, .coordinate (),
    .const Omega.Int.zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZero h)

def family : Registration arena (type_of% @midpoint_chain_rule) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@midpoint_chain_rule, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@midpoint_chain_rule) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule.ChainRule.midpoint_chain_rule
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule.ChainRule.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.2.2.2.1.sub (x.value p.2.2.2.1 p.2.2.2.2.2)
      (x.value p.2.2.2.1 p.2.2.2.2.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule
    definition := none
    coordinates := #[0, 1, 2, 3, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChainRule

namespace CubeDefect

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ I : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation,
      Σ _ : I → A, Σ _ : I → A, I → A)
    (fun p => p.2.1) (fun p => p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => p.2.2.2.1.sub
      (p.2.2.2.1.sub
        ((CoordinatePolynomial.cube x).value p.2.2.2.1 p.2.2.2.2.2.2)
        ((CoordinatePolynomial.cube x).value p.2.2.2.1 p.2.2.2.2.2.1))
      ((CoordinatePolynomial.cube x).derivative p.2.2.2.1 p.2.2.2.2.1
        (fun j => p.2.2.2.1.sub (p.2.2.2.2.2.2 j) (p.2.2.2.2.2.1 j))))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.2.1.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A I : Type} {relation : A → A → Prop} {r : CommRingOps A relation}
    (_ : r.Laws) {m x₀ x : I → A} (i : I) (_ : CoordinatePolynomial.IsMidpoint r m x₀ x),
    r.eqv (r.mul (r.mul r.two r.two) (R.readout () ⟨A, I, relation, r, m, x₀, x⟩ i))
      (r.mul (r.mul (r.sub (x i) (x₀ i)) (r.sub (x i) (x₀ i))) (r.sub (x i) (x₀ i)))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (h intRingLaws (m := fun _ => Omega.Int.one) (x₀ := constantZero) (x := fun _ => two)
      () (fun _ => Omega.rfl)))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  let step : Bool → Omega.Int := Bool.rec Omega.Int.zero two
  let middle : Bool → Omega.Int := Bool.rec Omega.Int.zero Omega.Int.one
  refine ⟨⟨Omega.Int, Bool, Omega.Eq, intRing, middle, fun _ => Omega.Int.zero, step⟩,
    true, false, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZero h)

def family : Registration arena (type_of% @midpoint_cube_defect) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@midpoint_cube_defect, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@midpoint_cube_defect) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule.CubeDefect.midpoint_cube_defect
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule.CubeDefect.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.2.2.2.1.sub
      (p.2.2.2.1.sub
        ((CoordinatePolynomial.cube x).value p.2.2.2.1 p.2.2.2.2.2.2)
        ((CoordinatePolynomial.cube x).value p.2.2.2.1 p.2.2.2.2.2.1))
      ((CoordinatePolynomial.cube x).derivative p.2.2.2.1 p.2.2.2.2.1
        (fun j => p.2.2.2.1.sub (p.2.2.2.2.2.2 j) (p.2.2.2.2.2.1 j))))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CubeDefect

end Reg.D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule
