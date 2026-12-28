import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
import Reg.Support.UniverseSingleReadout

/-! Observations of products, quotients and constants of second-order jets over a commutative ring.
The rejected families are refuted by constant jets over the integers and over the rational
numbers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
open Omega (CommRingOps FiniteRatio RingJet2 intRing intRingLaws rationalRing)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

/-- The parameters of a ring with integer coefficients. -/
private abbrev integers : Σ A : Type, Σ relation : A → A → Prop, CommRingOps A relation :=
  ⟨Omega.Int, Omega.Eq, intRing⟩

/-- The constant jets one and zero with integer coefficients. -/
private abbrev one : RingJet2 Omega.Int := RingJet2.const intRing Omega.Int.one
private abbrev zero : RingJet2 Omega.Int := RingJet2.const intRing Omega.Int.zero

private theorem one_ne_zero {a b : Omega.Int} (h : Omega.Eq a b)
    (ha : isZero a = false) (hb : isZero b = true) : False :=
  Bool.false_ne_true (ha.symm.trans ((congrArg isZero (nativeEq h)).trans hb))

namespace RingLaws

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, CommRingOps A relation)
    (fun p => RingJet2 p.1) (fun p => RingJet2 p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => RingJet2.add p.2.2
      (RingJet2.add p.2.2 (RingJet2.const p.2.2 x.j0)
        (RingJet2.mul p.2.2 (RingJet2.const p.2.2 x.j1) (RingJet2.eta p.2.2)))
      (RingJet2.mul p.2.2 (RingJet2.const p.2.2 x.j2)
        (RingJet2.mul p.2.2 (RingJet2.eta p.2.2) (RingJet2.eta p.2.2))))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => RingJet2.const p.2.2 p.2.2.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws),
    Omega.And (RingJet2.ring r).Laws
      (Omega.And
        (RingJet2.Equivalent r
          (RingJet2.mul r (RingJet2.mul r (RingJet2.eta r) (RingJet2.eta r)) (RingJet2.eta r))
          (RingJet2.const r r.zero))
        (Omega.And
          (∀ a : RingJet2 A, RingJet2.Equivalent r a (R.readout () ⟨A, relation, r⟩ a))
          (∀ c d : A,
            Omega.Iff (RingJet2.Equivalent r (RingJet2.const r c) (RingJet2.const r d))
              (r.eqv c d))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact one_ne_zero ((h intRingLaws).right.right.left one).left rfl rfl

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨integers, one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : RingJet2 Omega.Int => isZero c.j0) h)

def family : Registration arena (type_of% @jet_ring_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jet_ring_laws, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jet_ring_laws) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.RingLaws.jet_ring_laws
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.RingLaws.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingJet2.add p.2.2
      (RingJet2.add p.2.2 (RingJet2.const p.2.2 x.j0)
        (RingJet2.mul p.2.2 (RingJet2.const p.2.2 x.j1) (RingJet2.eta p.2.2)))
      (RingJet2.mul p.2.2 (RingJet2.const p.2.2 x.j2)
        (RingJet2.mul p.2.2 (RingJet2.eta p.2.2) (RingJet2.eta p.2.2))))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RingLaws

namespace InverseCriterion

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, RingJet2 A)
    (fun p => p.1) (fun p => p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => p.2.2.1.mul p.2.2.2.j0 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.1.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    (b : RingJet2 A),
    Omega.And
      (Omega.Iff
        (Omega.Exists (fun c : RingJet2 A =>
          RingJet2.Equivalent r (RingJet2.mul r b c) (RingJet2.const r r.one)))
        (Omega.Exists (fun u : A => r.eqv (R.readout () ⟨A, relation, r, b⟩ u) r.one)))
      (Omega.And
        (∀ c : RingJet2 A,
          Omega.Iff (RingJet2.Equivalent r (RingJet2.mul r b c) (RingJet2.const r r.one))
            (Omega.And (r.eqv (r.mul b.j0 c.j0) r.one)
              (RingJet2.Equivalent r c (RingJet2.inv r c.j0 b))))
        (∀ c d : RingJet2 A,
          RingJet2.Equivalent r (RingJet2.mul r b c) (RingJet2.const r r.one) →
            RingJet2.Equivalent r (RingJet2.mul r b d) (RingJet2.const r r.one) →
              RingJet2.Equivalent r c d))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Omega.Exists.elim
    ((h intRingLaws one).left.mp
      ((jet_inverse_criterion intRingLaws one).left.mpr ⟨Omega.Int.one, Omega.rfl⟩))
    (fun _ e => one_ne_zero e.symm rfl rfl)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Omega.Eq, intRing, one⟩, Omega.Int.one, Omega.Int.zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZero h)

def family : Registration arena (type_of% @jet_inverse_criterion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jet_inverse_criterion, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jet_inverse_criterion) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.InverseCriterion.jet_inverse_criterion
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.InverseCriterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.2.2.1.mul p.2.2.2.j0 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseCriterion

namespace Quotient

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Σ _ : RingJet2 A, A)
    (fun p => RingJet2 p.1) (fun p => RingJet2 p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => RingJet2.quotient p.2.2.1 p.2.2.2.2 x p.2.2.2.1)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => RingJet2.const p.2.2.1 p.2.2.1.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    {b : RingJet2 A} {u : A}
    (_ : r.eqv (r.mul b.j0 u) r.one) (a f : RingJet2 A),
    Omega.Iff (RingJet2.Equivalent r (RingJet2.mul r b f) a)
      (RingJet2.Equivalent r f (R.readout () ⟨A, relation, r, b, u⟩ a))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact one_ne_zero
    ((h intRingLaws (b := one) (u := Omega.Int.one) Omega.rfl one one).mp
      ((RingJet2.ringLaws intRingLaws).refl one)).left rfl rfl

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Omega.Eq, intRing, one, Omega.Int.one⟩, one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : RingJet2 Omega.Int => isZero c.j0) h)

def family : Registration arena (type_of% @jet_quotient_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jet_quotient_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jet_quotient_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.Quotient.jet_quotient_iff
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.Quotient.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingJet2.quotient p.2.2.1 p.2.2.2.2 x p.2.2.2.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
    definition := none
    coordinates := #[0, 1, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Quotient

namespace QuotientEquality

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Σ _ : RingJet2 A, A)
    (fun p => RingJet2 p.1) (fun p => RingJet2 p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => RingJet2.quotient p.2.2.1 p.2.2.2.2 x p.2.2.2.1)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ p _ => RingJet2.const p.2.2.1 p.2.2.1.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
    {b d : RingJet2 A} {u v : A}
    (_ : r.eqv (r.mul b.j0 u) r.one) (_ : r.eqv (r.mul d.j0 v) r.one) (a c : RingJet2 A),
    Omega.Iff
      (RingJet2.Equivalent r (RingJet2.quotient r u a b)
        (R.readout () ⟨A, relation, r, d, v⟩ c))
      (RingJet2.Equivalent r (RingJet2.mul r a d) (RingJet2.mul r c b))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact one_ne_zero
    ((h intRingLaws (b := one) (d := one) (u := Omega.Int.one) (v := Omega.Int.one)
      Omega.rfl Omega.rfl one one).mpr ((RingJet2.ringLaws intRingLaws).refl one)).left rfl rfl

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Omega.Int, Omega.Eq, intRing, one, Omega.Int.one⟩, one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : RingJet2 Omega.Int => isZero c.j0) h)

def family : Registration arena (type_of% @jet_quotient_eq_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jet_quotient_eq_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jet_quotient_eq_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.QuotientEquality.jet_quotient_eq_iff
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.QuotientEquality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingJet2.quotient p.2.2.1 p.2.2.2.2 x p.2.2.2.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
    definition := none
    coordinates := #[0, 1, 2, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuotientEquality

namespace IntegerInverse

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (RingJet2 Omega.Int)
    (fun _ => RingJet2 Omega.Int) (fun _ => RingJet2 Omega.Int)

def actual : Realization signature :=
  realize signature (fun _ p x => RingJet2.mul intRing p x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ b : RingJet2 Omega.Int,
    Omega.Iff
      (Omega.Exists (fun c : RingJet2 Omega.Int =>
        RingJet2.Equivalent intRing (R.readout () b c) (RingJet2.const intRing intRing.one)))
      (Omega.Or (Omega.Eq b.j0 intRing.one) (Omega.Eq b.j0 (intRing.neg intRing.one)))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Omega.Exists.elim ((h one).mpr (Omega.Or.inl Omega.rfl))
    (fun _ e => one_ne_zero e.left.symm rfl rfl)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨one, one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : RingJet2 Omega.Int => isZero c.j0) h)

def family : Registration arena (type_of% @integer_jet_inverse_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integer_jet_inverse_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integer_jet_inverse_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.IntegerInverse.integer_jet_inverse_iff
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.IntegerInverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingJet2.mul intRing p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegerInverse

namespace RationalInverse

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (RingJet2 FiniteRatio)
    (fun _ => RingJet2 FiniteRatio) (fun _ => RingJet2 FiniteRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => RingJet2.mul rationalRing p x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => RingJet2.const rationalRing FiniteRatio.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ b c : RingJet2 FiniteRatio,
    Omega.Iff
      (RingJet2.Equivalent rationalRing (R.readout () b c)
        (RingJet2.const rationalRing FiniteRatio.one))
      (Omega.And (Omega.Not (FiniteRatio.Equivalent b.j0 FiniteRatio.zero))
        (RingJet2.Equivalent rationalRing c (RingJet2.inv rationalRing b.j0.inv b)))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let unit := RingJet2.const rationalRing FiniteRatio.one
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    ((h unit unit).mpr ((rational_jet_inverse_iff unit unit).mp
      ⟨Omega.rfl, Omega.rfl, Omega.rfl⟩)).left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨RingJet2.const rationalRing FiniteRatio.one,
    RingJet2.const rationalRing FiniteRatio.one, RingJet2.const rationalRing FiniteRatio.zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : RingJet2 FiniteRatio => isZero c.j0.num) h)

def family : Registration arena (type_of% @rational_jet_inverse_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rational_jet_inverse_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_jet_inverse_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.RationalInverse.rational_jet_inverse_iff
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing.RationalInverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => RingJet2.mul rationalRing p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalInverse

end Reg.D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
