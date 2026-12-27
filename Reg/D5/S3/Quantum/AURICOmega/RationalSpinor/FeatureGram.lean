import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
import Reg.Support.SingleDependentReadout

/-! The observations are the Gram energy in its two forms, the six-coordinate dot product and an
acted six-vector. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
open Omega (PythSpinor FiniteRatio IntRatio sumRange)
open Omega.LagrangeSchur.RationalSpinorGram (kernel squareCertificate)
open Omega.LagrangeSchur.RationalSpinorFeatureSix (Feature6 feature6 dot6 act6)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private def vanishes (r : IntRatio) : Bool :=
  IntRatio.rec false (fun n _ => isZero n) r

private abbrev origin : Feature6 :=
  ⟨.of .zero .zero, .of .zero .zero, .of .zero .zero⟩

namespace FiveSquares

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : Omega.Nat → PythSpinor, Omega.Nat → FiniteRatio) (fun _ => Omega.Nat)
    (fun _ => FiniteRatio)

def actual : Realization signature :=
  realize signature
    (fun _ p x => Omega.LagrangeSchur.RationalFiniteGramEnergy.energy p.2
      (fun i j => kernel (p.1 i) (p.1 j)) x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => .zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Omega.And
    (∀ p q : PythSpinor,
      IntRatio.Equivalent (kernel p q).toRatio (PythSpinor.kappa_spin p q))
    (∀ (p : Omega.Nat → PythSpinor) (c : Omega.Nat → FiniteRatio) (n : Omega.Nat),
      (R.readout () ⟨p, c⟩ n : FiniteRatio).Equivalent (squareCertificate p c n))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero
    (nativeEq (h.right (fun _ => PythSpinor.one) (fun _ => FiniteRatio.one)
      Omega.Nat.zero.succ))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨fun _ => PythSpinor.one, fun _ => FiniteRatio.one⟩, Omega.Nat.zero,
    Omega.Nat.zero.succ, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun r : FiniteRatio => isZero r.num) h).symm

def family : Registration arena (type_of% @kappa_spin_five_squares) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kappa_spin_five_squares, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kappa_spin_five_squares) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.FiveSquares.kappa_spin_five_squares
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.FiveSquares.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => Omega.LagrangeSchur.RationalFiniteGramEnergy.energy p.2
      (fun i j => kernel (p.1 i) (p.1 j)) x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiveSquares

namespace Gram

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : Omega.Nat → PythSpinor, Omega.Nat → FiniteRatio) (fun _ => Omega.Nat) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature
    (fun _ p x => sumRange (IntRatio.ofInt Omega.Int.zero) IntRatio.add (fun i =>
    sumRange (IntRatio.ofInt Omega.Int.zero) IntRatio.add (fun j =>
      ((p.2 i).toRatio.mul (p.2 j).toRatio).mul
        (PythSpinor.kappa_spin (p.1 i) (p.1 j))) x) x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => .undefined) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : Omega.Nat → PythSpinor) (w : Omega.Nat → FiniteRatio) (n : Omega.Nat),
    IntRatio.Le (IntRatio.ofInt Omega.Int.zero) (R.readout () ⟨p, w⟩ n)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h (fun _ => PythSpinor.one) (fun _ => FiniteRatio.one) Omega.Nat.zero).elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨fun _ => PythSpinor.one, fun _ => FiniteRatio.one⟩, Omega.Nat.zero,
    Omega.Nat.zero.succ, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg vanishes h).symm

def family : Registration arena (type_of% @kappa_spin_gram_nonnegative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kappa_spin_gram_nonnegative, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kappa_spin_gram_nonnegative) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.Gram.kappa_spin_gram_nonnegative
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.Gram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => sumRange (IntRatio.ofInt Omega.Int.zero) IntRatio.add (fun i =>
    sumRange (IntRatio.ofInt Omega.Int.zero) IntRatio.add (fun j =>
      ((p.2 i).toRatio.mul (p.2 j).toRatio).mul
        (PythSpinor.kappa_spin (p.1 i) (p.1 j))) x) x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Gram

namespace FeatureDot

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (PythSpinor) (fun _ => PythSpinor) (fun _ => FiniteRatio)

def actual : Realization signature :=
  realize signature
    (fun _ p x => dot6 (feature6 p) (feature6 x))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => .zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p q : PythSpinor,
    IntRatio.Equivalent (R.readout () p q : FiniteRatio).toRatio (PythSpinor.kappa_spin p q)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero
    (nativeEq (h PythSpinor.one PythSpinor.one))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨PythSpinor.one, PythSpinor.one, PythSpinor.antipode, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun r : FiniteRatio => isZero r.num) h)

def family : Registration arena (type_of% @feature_dot_eq_kappa_spin) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feature_dot_eq_kappa_spin, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@feature_dot_eq_kappa_spin) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.FeatureDot.feature_dot_eq_kappa_spin
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.FeatureDot.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => dot6 (feature6 p) (feature6 x))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FeatureDot

namespace BilateralAction

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : PythSpinor, PythSpinor) (fun _ => Feature6) (fun _ => Feature6)

def actual : Realization signature :=
  realize signature
    (fun _ p x => act6 p.1 p.2 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => origin) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b : PythSpinor,
    Omega.And
      (∀ p : PythSpinor,
        (act6 a b (feature6 p)).Equivalent (feature6 ((a.mul p).mul b.conj)))
      (∀ u v : Feature6,
        (dot6 (R.readout () ⟨a, b⟩ u) (act6 a b v)).Equivalent (dot6 u v))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero
    (nativeEq ((h PythSpinor.one PythSpinor.one).right
      (feature6 PythSpinor.one) (feature6 PythSpinor.one)))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨PythSpinor.one, PythSpinor.one⟩, origin, feature6 PythSpinor.one, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun u : Feature6 => isZero u.pair01.u.num) h).symm

def family : Registration arena (type_of% @bilateral_action_preserves_dot) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bilateral_action_preserves_dot, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bilateral_action_preserves_dot) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.BilateralAction.bilateral_action_preserves_dot
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram.BilateralAction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => act6 p.1 p.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BilateralAction

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.FeatureGram
