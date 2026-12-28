import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep
import Reg.Support.UniverseSingleReadout

/-! Observations of the squared norm of the start and of the second-order arc. The rejected families
have the value zero and are refuted over the rational numbers at the start one and the direction
zero. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep
open Omega (CommRingOps FiniteRatio RingJet2 RingQuaternion rationalRing rationalRingLaws)
open Omega.Calculus.ArcMicrostep

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev half : FiniteRatio := ⟨Omega.Int.one, Omega.Nat.zero.succ⟩

private abbrev start : RingQuaternion FiniteRatio := RingQuaternion.one rationalRing

private abbrev origin : RingQuaternion FiniteRatio :=
  ⟨FiniteRatio.zero, FiniteRatio.zero, FiniteRatio.zero, FiniteRatio.zero⟩

/-- The direction `i`. -/
private abbrev axis : RingQuaternion FiniteRatio :=
  ⟨FiniteRatio.zero, FiniteRatio.one, FiniteRatio.zero, FiniteRatio.zero⟩

private theorem arc_reflexive :
    Equivalent rationalRing (arc rationalRing half origin) (arc rationalRing half origin) :=
  let laws := RingJet2.ringLaws rationalRingLaws
  ⟨laws.refl _, laws.refl _, laws.refl _, laws.refl _⟩

namespace NormOne

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, CommRingOps A relation)
    (fun p => RingQuaternion p.1) (fun p => p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => RingQuaternion.normSq p.2.2 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    {half : A} (_ : r.eqv (r.add half half) r.one)
    (x₀ : RingQuaternion A) {v : RingQuaternion A} (_ : RingQuaternion.Pure r v),
    Omega.Iff
      (Equivalent r
        (mul r (mul r (lift r x₀) (arc r half v))
          (RingQuaternion.conj (RingJet2.ring r) (mul r (lift r x₀) (arc r half v))))
        (one r))
      (r.eqv (R.readout () ⟨A, relation, r⟩ x₀) r.one)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    ((h rationalRingLaws (half := half) Omega.rfl start (v := origin) Omega.rfl).mp
      ((arc_step_norm_one_iff rationalRingLaws (half := half) Omega.rfl start (v := origin)
        Omega.rfl).mpr Omega.rfl)))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨FiniteRatio, FiniteRatio.Equivalent, rationalRing⟩, start, origin, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : FiniteRatio => isZero q.num) h)

def family : Registration arena (type_of% @arc_step_norm_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@arc_step_norm_one_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@arc_step_norm_one_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep.NormOne.arc_step_norm_one_iff
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep.NormOne.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingQuaternion.normSq p.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormOne

namespace Cayley

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, A)
    (fun p => RingQuaternion p.1) (fun p => JetQuaternion p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => arc p.2.2.1 p.2.2.2 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ =>
      lift p.2.2.1 ⟨p.2.2.1.zero, p.2.2.1.zero, p.2.2.1.zero, p.2.2.1.zero⟩) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    {half : A} (_ : r.eqv (r.add half half) r.one)
    {v : RingQuaternion A} (_ : RingQuaternion.Pure r v),
    Omega.And
      (∀ q : JetQuaternion A,
        Omega.Iff (Equivalent r (mul r q (line r (r.neg half) v)) (line r half v))
          (Equivalent r q (R.readout () ⟨A, relation, r, half⟩ v)))
      (Omega.And
        (Equivalent r (mul r (line r (r.neg half) v) (arc r half v)) (line r half v))
        (Omega.Exists (fun s : JetQuaternion A =>
          Omega.And (Equivalent r (mul r (line r (r.neg half) v) s) (one r))
            (Equivalent r (mul r s (line r (r.neg half) v)) (one r)))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (((h rationalRingLaws (half := half) Omega.rfl (v := origin) Omega.rfl).left _).mp
      (((arc_step_cayley_iff rationalRingLaws (half := half) Omega.rfl (v := origin)
        Omega.rfl).left _).mpr arc_reflexive)).left.left))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨FiniteRatio, FiniteRatio.Equivalent, rationalRing, half⟩, axis, origin, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : JetQuaternion FiniteRatio => isZero q.x.j1.num) h)

def family : Registration arena (type_of% @arc_step_cayley_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@arc_step_cayley_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@arc_step_cayley_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep.Cayley.arc_step_cayley_iff
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep.Cayley.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => arc p.2.2.1 p.2.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cayley

end Reg.D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep
