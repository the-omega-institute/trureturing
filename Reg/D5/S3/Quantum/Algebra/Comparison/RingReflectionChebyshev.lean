import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev
import Reg.Support.UniverseSingleReadout

/-! The observation is the squared norm of a term of the sequence. The rejected family is refuted by
the constant sequence one over the integers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev
open Omega (CommRingOps RingQuaternion intRing intRingLaws)
open Omega.Chebyshev (T U V)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev one : RingQuaternion Omega.Int := RingQuaternion.one intRing

private abbrev zero : RingQuaternion Omega.Int :=
  ⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩

/-- The sequence with first term one and all other terms zero. -/
private abbrev spike (n : Omega.Nat) : RingQuaternion Omega.Int :=
  Omega.Nat.rec one (fun _ _ => zero) n

namespace Reflection

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation,
      Omega.Nat → RingQuaternion A)
    (fun _ => Omega.Nat) (fun p => p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => RingQuaternion.normSq p.2.2.1 (p.2.2.2 x))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.1.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    (x : Omega.Nat → RingQuaternion A),
    let c := RingQuaternion.dot r (x Omega.Nat.zero) (x Omega.Nat.zero.succ)
    Omega.Iff
      (Omega.And (r.eqv (RingQuaternion.normSq r (x Omega.Nat.zero)) r.one)
        (Omega.And (r.eqv (RingQuaternion.normSq r (x Omega.Nat.zero.succ)) r.one)
          (∀ n : Omega.Nat,
            RingQuaternion.Equiv r (x n.succ.succ)
              (RingQuaternion.mul r
                (RingQuaternion.mul r (x n.succ) (RingQuaternion.conj r (x n))) (x n.succ)))))
      (∀ n : Omega.Nat,
        Omega.And (r.eqv (R.readout () ⟨A, relation, r, x⟩ n) r.one)
          (Omega.And
            (RingQuaternion.Equiv r (x n.succ)
              (RingQuaternion.combine r (U r c n) (x Omega.Nat.zero.succ) (V r c n)
                (x Omega.Nat.zero)))
            (r.eqv (RingQuaternion.dot r (x Omega.Nat.zero) (x n)) (T r c n))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    ((h intRingLaws (fun _ => one)).mp
      ⟨Omega.rfl, Omega.rfl, fun _ => ⟨Omega.rfl, Omega.rfl, Omega.rfl, Omega.rfl⟩⟩
      Omega.Nat.zero).left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Omega.Eq, intRing, spike⟩, Omega.Nat.zero, Omega.Nat.zero.succ, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZero h)

def family : Registration arena (type_of% @reflection_iff_chebyshev) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflection_iff_chebyshev, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflection_iff_chebyshev) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev.Reflection.reflection_iff_chebyshev
  realizationName := `Reg.D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev.Reflection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingQuaternion.normSq p.2.2.1 (p.2.2.2 x))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reflection

end Reg.D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev
