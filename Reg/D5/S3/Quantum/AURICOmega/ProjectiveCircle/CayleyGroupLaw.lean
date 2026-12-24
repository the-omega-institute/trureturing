import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
import Reg.Support.SingleDependentReadout

/-! Each publication reference observes one product or Cayley coordinate of its statement. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Omega.Projective.Circle
  (Coordinates Nonzero ProjectivelyEquivalent projectiveMul cayleyX cayleyY)
open Omega (IntRatio)

private abbrev zero : Omega.Int := Omega.Int.zero
private abbrev one : Omega.Int := Omega.Int.one
private abbrev identity : Coordinates := ⟨zero, one⟩
private abbrev pole : Coordinates := ⟨one, zero⟩

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private theorem identity_nonzero : Nonzero zero one :=
  Omega.Or.inr fun h => Omega.Nat.succ_ne_zero _ (Omega.Int.ofNat_inj.mp h)

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private def isNegative (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun _ => false) (fun _ => true) n

private def isUndefined (r : IntRatio) : Bool :=
  IntRatio.rec true (fun _ _ => false) r

private theorem pole_ne_identity : pole ≠ identity := fun h =>
  Bool.false_ne_true (congrArg (fun c : Coordinates => isZero c.p) h)

namespace Nonvanishing

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Omega.Int, Σ _ : Omega.Int, Omega.Int) (fun _ => Omega.Int) (fun _ => Coordinates)

def actual : Realization signature :=
  realize signature (fun _ p x => projectiveMul p.1 p.2.1 p.2.2 x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⟨zero, zero⟩) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p₁ q₁ p₂ q₂ : Omega.Int) (_ : Nonzero p₁ q₁) (_ : Nonzero p₂ q₂),
    Nonzero (R.readout () ⟨p₁, q₁, p₂⟩ q₂ : Coordinates).p
      (R.readout () ⟨p₁, q₁, p₂⟩ q₂ : Coordinates).q

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact ((h zero one zero one identity_nonzero identity_nonzero).elim
    (fun k => k Omega.rfl) fun k => k Omega.rfl).elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨zero, one, one⟩, zero, one, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : Coordinates => isZero c.q) h).symm

def family : Registration arena (type_of% @_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_nonzero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_nonzero, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_nonzero) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Nonvanishing.projective_mul_nonzero
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Nonvanishing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => projectiveMul p.1 p.2.1 p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nonvanishing

namespace Commutativity

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Coordinates) (fun _ => Coordinates) (fun _ => Coordinates)

def actual : Realization signature :=
  realize signature (fun _ p x => p.mul x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => pole) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b : Coordinates, Omega.Eq (R.readout () a b) (b.mul a)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact pole_ne_identity (nativeEq (h identity identity))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨identity, pole, identity, ?_⟩
  intro h
  exact pole_ne_identity h

def family : Registration arena (type_of% @_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_comm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_comm, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_comm) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Commutativity.projective_mul_comm
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Commutativity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.mul x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Commutativity

namespace Associativity

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Coordinates, Coordinates) (fun _ => Coordinates) (fun _ => Coordinates)

def actual : Realization signature :=
  realize signature (fun _ p x => (p.1.mul p.2).mul x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => pole) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b c : Coordinates, Omega.Eq (R.readout () ⟨a, b⟩ c) (a.mul (b.mul c))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact pole_ne_identity (nativeEq (h identity identity identity))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨identity, identity⟩, pole, identity, ?_⟩
  intro h
  exact pole_ne_identity h

def family : Registration arena (type_of% @_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_assoc) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_assoc, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_assoc) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Associativity.projective_mul_assoc
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Associativity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (p.1.mul p.2).mul x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Associativity

namespace Squaring

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Coordinates) (fun _ => Coordinates) (fun _ => Coordinates)

def actual : Realization signature :=
  realize signature (fun _ p x => (p.mul x).mul (p.mul x)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => pole) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b : Coordinates, Omega.Eq (R.readout () a b) ((a.mul a).mul (b.mul b))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact pole_ne_identity (nativeEq (h identity identity))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨identity, pole, identity, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : Coordinates => isNegative c.q) h).symm

def family : Registration arena (type_of% @_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_square) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_square, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.projective_mul_square) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Squaring.projective_mul_square
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Squaring.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (p.mul x).mul (p.mul x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Squaring

namespace Composition

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Omega.Int, Σ _ : Omega.Int, Omega.Int) (fun _ => Omega.Int) (fun _ => Coordinates)

def actual : Realization signature :=
  realize signature (fun _ p x => projectiveMul p.1 p.2.1 p.2.2 x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⟨zero, zero⟩) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p₁ q₁ p₂ q₂ : Omega.Int,
    let a : Coordinates := R.readout () ⟨p₁, q₁, p₂⟩ q₂
    let X₁ := cayleyX p₁ q₁
    let Y₁ := cayleyY p₁ q₁
    let X₂ := cayleyX p₂ q₂
    let Y₂ := cayleyY p₂ q₂
    Omega.And (IntRatio.Equivalent (cayleyX a.p a.q) ((X₁.mul X₂).sub (Y₁.mul Y₂)))
      (IntRatio.Equivalent (cayleyY a.p a.q) ((Y₁.mul X₂).add (X₁.mul Y₂)))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h zero one zero one).left.elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨zero, one, one⟩, zero, one, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : Coordinates => isZero c.q) h).symm

def family : Registration arena (type_of% @_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_compose) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_compose, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_compose) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Composition.cayley_compose
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Composition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => projectiveMul p.1 p.2.1 p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Composition

namespace Fibers

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Omega.Int) (fun _ => Omega.Int) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => cayleyX p x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => .undefined) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p q r s : Omega.Int) (_ : Nonzero p q) (_ : Nonzero r s),
    Omega.Iff (Omega.And (IntRatio.Equivalent (R.readout () p q) (cayleyX r s))
      (IntRatio.Equivalent (cayleyY p q) (cayleyY r s))) (ProjectivelyEquivalent p q r s)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact ((h zero one zero one identity_nonzero identity_nonzero).mpr
    ⟨identity_nonzero, identity_nonzero, Omega.rfl⟩).left.elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨zero, zero, one, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isUndefined h).symm

def family : Registration arena (type_of% @_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_equivalent_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_equivalent_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_equivalent_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Fibers.cayley_equivalent_iff
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Fibers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => cayleyX p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fibers

namespace Range

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Omega.Int) (fun _ => Omega.Int) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => cayleyX p x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => .undefined) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x y : IntRatio)
    (_ : IntRatio.Equivalent ((x.mul x).add (y.mul y)) (IntRatio.ofInt Omega.Int.one)),
    Omega.Exists fun (p : Omega.Int) => Omega.Exists fun (q : Omega.Int) =>
      Omega.And (Nonzero p q) (Omega.And (IntRatio.Equivalent (R.readout () p q) x)
        (IntRatio.Equivalent (cayleyY p q) y))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, h, _⟩ := h (IntRatio.ofInt one) (IntRatio.ofInt zero) Omega.rfl
  exact h.elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨zero, zero, one, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isUndefined h).symm

def family : Registration arena (type_of% @_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_surjective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_surjective, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.cayley_surjective) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Range.cayley_surjective
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw.Range.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => cayleyX p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Range

end Reg.D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
