import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Algebra.Comparison.RingRayKernel
import Reg.Support.UniverseSingleReadout

/-! Observations of a Hopf coordinate, of the kernel and of the trace of a projection. The rejected
families are refuted by the quaternion one over the integers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.Algebra.Comparison.RingRayKernel
open Omega (CommRingOps RingQuaternion intRing intRingLaws)
open Omega.RingQuaternion (Complex ComplexMatrix)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

/-- The quaternions one and zero with integer coordinates. -/
private abbrev one : RingQuaternion Omega.Int := RingQuaternion.one intRing
private abbrev zero : RingQuaternion Omega.Int :=
  ⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩

namespace HopfNorm

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, CommRingOps A relation)
    (fun p => RingQuaternion p.1) (fun p => p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => RingQuaternion.normSq p.2.2
      (RingQuaternion.hopf p.2.2 x))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    (x y : RingQuaternion A),
    Omega.And (r.eqv (RingQuaternion.hopf r x).w r.zero)
      (Omega.And
        (r.eqv (R.readout () ⟨A, relation, r⟩ x)
          (r.square (RingQuaternion.normSq r x)))
        (r.eqv (r.mul r.two (RingQuaternion.rayKernel r x y))
          (r.add (r.mul (RingQuaternion.normSq r x) (RingQuaternion.normSq r y))
            (RingQuaternion.dot r (RingQuaternion.hopf r x) (RingQuaternion.hopf r y)))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true
    (congrArg isZero (nativeEq (h intRingLaws one one).right.left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Omega.Eq, intRing⟩, one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZero h)

def family : Registration arena (type_of% @two_ray_kernel_eq_hopf) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_ray_kernel_eq_hopf, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_ray_kernel_eq_hopf) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel.HopfNorm.two_ray_kernel_eq_hopf
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel.HopfNorm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingQuaternion.normSq p.2.2
      (RingQuaternion.hopf p.2.2 x))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.RingRayKernel
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HopfNorm

namespace Pairing

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, RingQuaternion A)
    (fun p => RingQuaternion p.1) (fun p => p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => RingQuaternion.rayKernel p.2.2.1 p.2.2.2 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.1.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    (x y : RingQuaternion A),
    Omega.And
      (r.eqv
        (Complex.normSq r
          (RingQuaternion.pairing r (RingQuaternion.spinor r x) (RingQuaternion.spinor r y)))
        (R.readout () ⟨A, relation, r, x⟩ y))
      (Complex.Equiv r
        (ComplexMatrix.trace r
          (ComplexMatrix.mul r (RingQuaternion.projection r (RingQuaternion.spinor r x))
            (RingQuaternion.projection r (RingQuaternion.spinor r y))))
        ⟨RingQuaternion.rayKernel r x y, r.zero⟩)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq (h intRingLaws one one).left))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Omega.Eq, intRing, one⟩, one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZero h)

def family : Registration arena (type_of% @ray_kernel_eq_spinor_pairing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ray_kernel_eq_spinor_pairing, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ray_kernel_eq_spinor_pairing) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel.Pairing.ray_kernel_eq_spinor_pairing
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel.Pairing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingQuaternion.rayKernel p.2.2.1 p.2.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.RingRayKernel
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pairing

namespace Projection

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, CommRingOps A relation)
    (fun p => RingQuaternion p.1) (fun p => Complex p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => ComplexMatrix.trace p.2.2
      (RingQuaternion.projection p.2.2 (RingQuaternion.spinor p.2.2 x)))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => ⟨p.2.2.zero, p.2.2.zero⟩) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    (x : RingQuaternion A),
    Omega.And
      (Omega.And
        (Complex.Equiv r
          (RingQuaternion.spinor r (RingQuaternion.mul r x (RingQuaternion.unitI r))).up
          (Complex.mul r ⟨r.zero, r.one⟩ (RingQuaternion.spinor r x).up))
        (Complex.Equiv r
          (RingQuaternion.spinor r (RingQuaternion.mul r x (RingQuaternion.unitI r))).down
          (Complex.mul r ⟨r.zero, r.one⟩ (RingQuaternion.spinor r x).down)))
      (Omega.And
        (ComplexMatrix.Equiv r
          (ComplexMatrix.adjoint r (RingQuaternion.projection r (RingQuaternion.spinor r x)))
          (RingQuaternion.projection r (RingQuaternion.spinor r x)))
        (Omega.And
          (Complex.Equiv r (R.readout () ⟨A, relation, r⟩ x)
            ⟨RingQuaternion.normSq r x, r.zero⟩)
          (ComplexMatrix.Equiv r
            (ComplexMatrix.mul r (RingQuaternion.projection r (RingQuaternion.spinor r x))
              (RingQuaternion.projection r (RingQuaternion.spinor r x)))
            (ComplexMatrix.scale r (RingQuaternion.normSq r x)
              (RingQuaternion.projection r (RingQuaternion.spinor r x))))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true
    (congrArg isZero (nativeEq (h intRingLaws one).right.right.left.left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Omega.Eq, intRing⟩, one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : Complex Omega.Int => isZero c.re) h)

def family : Registration arena (type_of% @spinor_projection_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spinor_projection_laws, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spinor_projection_laws) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel.Projection.spinor_projection_laws
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel.Projection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => ComplexMatrix.trace p.2.2
      (RingQuaternion.projection p.2.2 (RingQuaternion.spinor p.2.2 x)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.RingRayKernel
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Projection

end Reg.D5.S3.Quantum.Algebra.Comparison.RingRayKernel
