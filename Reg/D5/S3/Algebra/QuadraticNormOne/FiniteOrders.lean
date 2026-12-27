import D5.S3.Algebra.QuadraticNormOne.FiniteOrders
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the trace, of the discriminant and of the coefficient of the generator in the
statements on elements of finite order, and of the negation that gives the listed element `-i`. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.QuadraticNormOne.FiniteOrders

open _root_.D5.S3.Algebra.QuadraticNormOne.FiniteOrders
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (CommRingOps FieldOps QuadPoly FiniteRatio rationalRing rationalField rationalFieldLaws)
open Omega.QuadPoly (Equivalent ring trace norm discriminant alpha pair)

noncomputable section

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Equivalent x y) :=
  Int.decEq (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

/-- The rational numbers `x + y i` with `i² = -1`. -/
private abbrev Gaussian : Type :=
  QuadPoly FiniteRatio rationalRing.zero (rationalRing.neg rationalRing.one)

private abbrev closed : rationalRing.IntegersClosed := FiniteRatio.integersClosed

/-- Ratios with different numerators are different. -/
private theorem value_ne {x y : FiniteRatio} (h : x = y) (different : ¬ x.num = y.num) : False :=
  different (congrArg FiniteRatio.num h)

private abbrev sigTrace : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : A, Σ _ : A, CommRingOps A relation)
    (fun p => QuadPoly p.1 p.2.2.1 p.2.2.2.1) (fun p => p.1)

private def actualTrace : Realization sigTrace :=
  realize sigTrace (fun _ p z => trace p.2.2.2.2 z) (fun e => nomatch e)

/-- Every trace is replaced by zero. -/
private def rejectedTrace : Realization sigTrace :=
  realize sigTrace (fun _ p _ => p.2.2.2.2.zero) (fun e => nomatch e)

private theorem dependenceTrace : ObservationalDependence sigTrace actualTrace := by
  intro _
  exact ⟨⟨FiniteRatio, FiniteRatio.Equivalent, .zero, rationalRing.neg .one, rationalRing⟩,
    QuadPoly.zero rationalRing, QuadPoly.one rationalRing, fun h =>
    value_ne (x := trace rationalRing (QuadPoly.zero rationalRing : Gaussian))
      (y := trace rationalRing (QuadPoly.one rationalRing : Gaussian)) h (by decide)⟩

private abbrev sigDiscriminant : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : A, FieldOps A relation)
    (fun p => p.1) (fun p => p.1)

private def actualDiscriminant : Realization sigDiscriminant :=
  realize sigDiscriminant (fun _ p c => discriminant p.2.2.2.ring p.2.2.1 c) (fun e => nomatch e)

/-- Every discriminant is replaced by zero. -/
private def rejectedDiscriminant : Realization sigDiscriminant :=
  realize sigDiscriminant (fun _ p _ => p.2.2.2.ring.zero) (fun e => nomatch e)

private theorem dependenceDiscriminant : ObservationalDependence sigDiscriminant actualDiscriminant
    := by
  intro _
  exact ⟨⟨FiniteRatio, FiniteRatio.Equivalent, .zero, rationalField⟩, .zero, .one, fun h =>
    value_ne (x := discriminant rationalRing .zero .zero)
      (y := discriminant rationalRing .zero .one) h (by decide)⟩

private abbrev sigDouble : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, FieldOps A relation)
    (fun p => p.1) (fun p => p.1)

private def actualDouble : Realization sigDouble :=
  realize sigDouble (fun _ p s => p.2.2.ring.mul p.2.2.ring.two (p.2.2.inv s)) (fun e => nomatch e)

/-- The quotient of two by an element is replaced by zero. -/
private def rejectedDouble : Realization sigDouble :=
  realize sigDouble (fun _ p _ => p.2.2.ring.zero) (fun e => nomatch e)

private theorem dependenceDouble : ObservationalDependence sigDouble actualDouble := by
  intro _
  exact ⟨⟨FiniteRatio, FiniteRatio.Equivalent, rationalField⟩, .zero, .one, fun h =>
    value_ne (x := rationalRing.mul rationalRing.two (rationalField.inv .zero))
      (y := rationalRing.mul rationalRing.two (rationalField.inv .one)) h (by decide)⟩

private abbrev sigTriple : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, FieldOps A relation)
    (fun p => p.1) (fun p => p.1)

private def actualTriple : Realization sigTriple :=
  realize sigTriple (fun _ p s => p.2.2.ring.mul (p.2.2.ring.add p.2.2.ring.two p.2.2.ring.one)
      (p.2.2.inv s)) (fun e => nomatch e)

/-- The quotient of three by an element is replaced by zero. -/
private def rejectedTriple : Realization sigTriple :=
  realize sigTriple (fun _ p _ => p.2.2.ring.zero) (fun e => nomatch e)

private theorem dependenceTriple : ObservationalDependence sigTriple actualTriple := by
  intro _
  exact ⟨⟨FiniteRatio, FiniteRatio.Equivalent, rationalField⟩, .zero, .one, fun h =>
    value_ne (x := rationalRing.mul (rationalRing.add rationalRing.two rationalRing.one)
        (rationalField.inv .zero))
      (y := rationalRing.mul (rationalRing.add rationalRing.two rationalRing.one)
        (rationalField.inv .one)) h (by decide)⟩

private abbrev sigNegation : Signature :=
  signature (Unit)
    (fun _ => QuadPoly FiniteRatio rationalRing.zero (rationalRing.neg rationalRing.one)) (fun _ =>
        QuadPoly FiniteRatio rationalRing.zero (rationalRing.neg rationalRing.one))

private def actualNegation : Realization sigNegation :=
  realize sigNegation (fun _ _ z => QuadPoly.neg rationalRing z) (fun e => nomatch e)

/-- Every element is its own negative. -/
private def rejectedNegation : Realization sigNegation :=
  realize sigNegation (fun _ _ z => z) (fun e => nomatch e)

private theorem dependenceNegation : ObservationalDependence sigNegation actualNegation := by
  intro _
  exact ⟨(), QuadPoly.zero rationalRing, QuadPoly.alpha rationalRing, fun h =>
    value_ne (congrArg QuadPoly.linear h : (QuadPoly.neg rationalRing (QuadPoly.zero rationalRing)
        : Gaussian).linear =
      (QuadPoly.neg rationalRing (QuadPoly.alpha rationalRing) : Gaussian).linear) (by decide)⟩

namespace OrderClassification

private abbrev arena : Arena where
  signature := sigTrace
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {r : CommRingOps A relation}
      (_ : r.Laws) (_ : r.IntegersClosed) (_ : r.TorsionFree) (z : QuadPoly A b c),
      Omega.And
        (Omega.Iff ((ring r).HasOrder z 2)
          (Omega.Or (Equivalent r z (QuadPoly.neg r (QuadPoly.one r)))
            (Omega.And (r.eqv (norm r z) (r.neg r.one)) (r.eqv (trace r z) r.zero))))
        (Omega.And
          (Omega.Iff ((ring r).HasOrder z 3)
            (Omega.And (r.eqv (norm r z) r.one) (r.eqv (trace r z) (r.neg r.one))))
          (Omega.And
            (Omega.Iff ((ring r).HasOrder z 4)
              (Omega.And (r.eqv (norm r z) r.one) (r.eqv (observed.readout () ⟨A, relation, b, c,
                  r⟩ z) r.zero)))
            (Omega.And
              (Omega.Iff ((ring r).HasOrder z 6)
                (Omega.And (r.eqv (norm r z) r.one) (r.eqv (trace r z) r.one)))
              ((ring r).IsOfFinOrder z →
                Omega.Or ((ring r).HasOrder z 1) (Omega.Or ((ring r).HasOrder z 2)
                  (Omega.Or ((ring r).HasOrder z 3)
                    (Omega.Or ((ring r).HasOrder z 4) ((ring r).HasOrder z 6))))))))

private theorem rejected_law : ¬ arena.Law rejectedTrace := fun h =>
  absurd (show 4 ≤ 1 from ((h Omega.rationalRingLaws closed (rationalFieldLaws.torsionFree closed)
    (QuadPoly.one rationalRing : Gaussian)).2.2.1.mpr
      ⟨show FiniteRatio.Equivalent _ _ by decide, show FiniteRatio.Equivalent _ _ by decide⟩).2.2 1
      (Nat.lt_succ_self 0) ⟨show FiniteRatio.Equivalent _ _ by decide,
        show FiniteRatio.Equivalent _ _ by decide⟩) (by decide)

def source : Registration arena (type_of% @order_classification) where
  actual := actualTrace
  bridge := Iff.rfl
  variation := ⟨@order_classification, rejectedTrace, rejected_law⟩
  sensitivity := sensitivity arena.Law actualTrace rejectedTrace rejected_law
  dependence := dependenceTrace

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order_classification) (Realization sigTrace) Unit Unit where
  unitName := .str ``order_classification "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigTrace (fun _ p z => trace p.2.2.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.FiniteOrders
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderClassification

namespace OrderExistsIff

private abbrev arena : Arena where
  signature := sigDiscriminant
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (_ : f.ring.IntegersClosed),
      Omega.And
        (Omega.Iff (Omega.Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 4)
          (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
            (f.ring.eqv (f.ring.square s) (f.ring.neg (observed.readout () ⟨A, relation, b, f⟩
                c)))))
        (Omega.And
          (Omega.Iff (Omega.Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 3)
            (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
              (f.ring.eqv (f.ring.square s) (f.ring.neg
                (f.ring.mul (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))))
          (Omega.And
            (Omega.Iff (Omega.Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 6)
              (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
                (f.ring.eqv (f.ring.square s) (f.ring.neg
                  (f.ring.mul (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))))
            (Omega.Iff
              (Omega.Exists fun z : QuadPoly A b c => Omega.And ((ring f.ring).HasOrder z 2)
                (Omega.Not (Equivalent f.ring z (QuadPoly.neg f.ring (QuadPoly.one f.ring)))))
              (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
                (f.ring.eqv (f.ring.square s) (discriminant f.ring b c))))))

private theorem rejected_law : ¬ arena.Law rejectedDiscriminant := fun h => by
  have genuine := (order_exists_iff (b := rationalRing.zero) (c := rationalRing.neg
      rationalRing.one)
    rationalFieldLaws closed).1.mpr ⟨rationalRing.two, show ¬ FiniteRatio.Equivalent _ _ by decide,
      show FiniteRatio.Equivalent _ _ by decide⟩
  obtain ⟨s, nonzero, square⟩ := (h rationalFieldLaws closed).1.mp genuine
  exact nonzero (rationalFieldLaws.eq_zero_of_square Omega.rationalRing_decidableZero
    (Omega.rationalRingLaws.trans square (show FiniteRatio.Equivalent _ _ by decide)))

def source : Registration arena (type_of% @order_exists_iff) where
  actual := actualDiscriminant
  bridge := Iff.rfl
  variation := ⟨@order_exists_iff, rejectedDiscriminant, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDiscriminant rejectedDiscriminant rejected_law
  dependence := dependenceDiscriminant

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order_exists_iff) (Realization sigDiscriminant) Unit Unit where
  unitName := .str ``order_exists_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigDiscriminant (fun _ p c => discriminant p.2.2.2.ring p.2.2.1 c) (fun
      e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.FiniteOrders
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderExistsIff

namespace SquareNegDiscriminant

private abbrev arena : Arena where
  signature := sigDouble
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (_ : f.ring.IntegersClosed) {s : A} (_ : Omega.Not (f.ring.eqv s f.ring.zero))
      (_ : f.ring.eqv (f.ring.square s) (f.ring.neg (discriminant f.ring b c)))
      (z : QuadPoly A b c),
      Omega.Iff ((ring f.ring).IsOfFinOrder z)
        (Omega.Or (Equivalent f.ring z (QuadPoly.one f.ring))
          (Omega.Or (Equivalent f.ring z (QuadPoly.neg f.ring (QuadPoly.one f.ring)))
            (Omega.Or
              (Equivalent f.ring z (pair (f.ring.mul (f.ring.neg b) (f.inv s))
                (observed.readout () ⟨A, relation, f⟩ s)))
              (Equivalent f.ring z (QuadPoly.neg f.ring
                (pair (f.ring.mul (f.ring.neg b) (f.inv s))
                  (f.ring.mul f.ring.two (f.inv s))))))))

private theorem rejected_law : ¬ arena.Law rejectedDouble := fun h => by
  have finite := (finite_order_iff_square_neg_discriminant (b := rationalRing.zero)
    (c := rationalRing.neg rationalRing.one) rationalFieldLaws closed (s := rationalRing.two)
    (show ¬ FiniteRatio.Equivalent _ _ by decide) (show FiniteRatio.Equivalent _ _ by decide)
    (alpha rationalRing)).mpr (.inr (.inr (.inl ⟨show FiniteRatio.Equivalent _ _ by decide,
      show FiniteRatio.Equivalent _ _ by decide⟩)))
  rcases (h rationalFieldLaws closed (s := rationalRing.two)
    (show ¬ FiniteRatio.Equivalent _ _ by decide) (show FiniteRatio.Equivalent _ _ by decide)
    (alpha rationalRing)).mp finite with one | minus | value | negative
  · exact absurd one.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd minus.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd value.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd negative.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)

def source : Registration arena (type_of% @finite_order_iff_square_neg_discriminant) where
  actual := actualDouble
  bridge := Iff.rfl
  variation := ⟨@finite_order_iff_square_neg_discriminant, rejectedDouble, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDouble rejectedDouble rejected_law
  dependence := dependenceDouble

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_order_iff_square_neg_discriminant) (Realization sigDouble) Unit Unit where
  unitName := .str ``finite_order_iff_square_neg_discriminant "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigDouble (fun _ p s => p.2.2.ring.mul p.2.2.ring.two (p.2.2.inv s))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.FiniteOrders
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareNegDiscriminant

namespace SquareNegThreeDiscriminant

private abbrev arena : Arena where
  signature := sigTriple
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (_ : f.ring.IntegersClosed) {s : A} (_ : Omega.Not (f.ring.eqv s f.ring.zero))
      (_ : f.ring.eqv (f.ring.square s) (f.ring.neg
      (f.ring.mul (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))
      (z : QuadPoly A b c),
      Omega.Iff ((ring f.ring).IsOfFinOrder z)
        (Omega.Or (Equivalent f.ring z (QuadPoly.one f.ring))
          (Omega.Or (Equivalent f.ring z (QuadPoly.neg f.ring (QuadPoly.one f.ring)))
            (Omega.And
              (Omega.Or (f.ring.eqv (trace f.ring z) f.ring.one)
                (f.ring.eqv (trace f.ring z) (f.ring.neg f.ring.one)))
              (Omega.Or
                (f.ring.eqv z.linear
                  (observed.readout () ⟨A, relation, f⟩ s))
                (f.ring.eqv z.linear (f.ring.neg
                  (f.ring.mul (f.ring.add f.ring.two f.ring.one) (f.inv s))))))))

private theorem rejected_law : ¬ arena.Law rejectedTriple := fun h => by
  have finite := (finite_order_iff_square_neg_three_discriminant (b := rationalRing.one)
    (c := rationalRing.neg rationalRing.one) rationalFieldLaws closed (s := FiniteRatio.ofInt 3)
    (show ¬ FiniteRatio.Equivalent _ _ by decide) (show FiniteRatio.Equivalent _ _ by decide)
    (alpha rationalRing)).mpr (.inr (.inr ⟨.inl (show FiniteRatio.Equivalent _ _ by decide),
      .inl (show FiniteRatio.Equivalent _ _ by decide)⟩))
  rcases (h rationalFieldLaws closed (s := FiniteRatio.ofInt 3)
    (show ¬ FiniteRatio.Equivalent _ _ by decide) (show FiniteRatio.Equivalent _ _ by decide)
    (alpha rationalRing)).mp finite with one | minus | ⟨_, value | negative⟩
  · exact absurd one.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd minus.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd value (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd negative (show ¬ FiniteRatio.Equivalent _ _ by decide)

def source : Registration arena (type_of% @finite_order_iff_square_neg_three_discriminant) where
  actual := actualTriple
  bridge := Iff.rfl
  variation := ⟨@finite_order_iff_square_neg_three_discriminant, rejectedTriple, rejected_law⟩
  sensitivity := sensitivity arena.Law actualTriple rejectedTriple rejected_law
  dependence := dependenceTriple

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_order_iff_square_neg_three_discriminant) (Realization sigTriple) Unit Unit where
  unitName := .str ``finite_order_iff_square_neg_three_discriminant "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigTriple (fun _ p s => p.2.2.ring.mul (p.2.2.ring.add p.2.2.ring.two
      p.2.2.ring.one) (p.2.2.inv s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.FiniteOrders
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareNegThreeDiscriminant

namespace RationalFiniteOrderLists

private abbrev arena : Arena where
  signature := sigNegation
  Law observed :=
      Omega.And rationalRing.IntegersClosed
        (Omega.And
          (∀ z : QuadPoly FiniteRatio rationalRing.zero (rationalRing.neg rationalRing.one),
            Omega.Iff ((ring rationalRing).IsOfFinOrder z)
              (Omega.Or (Equivalent rationalRing z (QuadPoly.one rationalRing))
                (Omega.Or
                  (Equivalent rationalRing z (QuadPoly.neg rationalRing (QuadPoly.one
                      rationalRing)))
                  (Omega.Or (Equivalent rationalRing z (alpha rationalRing))
                    (Equivalent rationalRing z
                      (observed.readout () () (alpha rationalRing)))))))
          (∀ z : QuadPoly FiniteRatio rationalRing.one (rationalRing.neg rationalRing.one),
            Omega.Iff ((ring rationalRing).IsOfFinOrder z)
              (Omega.Or (Equivalent rationalRing z (QuadPoly.one rationalRing))
                (Omega.Or
                  (Equivalent rationalRing z (QuadPoly.neg rationalRing (QuadPoly.one
                      rationalRing)))
                  (Omega.Or (Equivalent rationalRing z (alpha rationalRing))
                    (Omega.Or
                      (Equivalent rationalRing z (QuadPoly.neg rationalRing (alpha rationalRing)))
                      (Omega.Or
                        (Equivalent rationalRing z (QuadPoly.sub rationalRing (alpha rationalRing)
                          (QuadPoly.one rationalRing)))
                        (Equivalent rationalRing z (QuadPoly.sub rationalRing
                          (QuadPoly.one rationalRing) (alpha rationalRing))))))))))

private theorem rejected_law : ¬ arena.Law rejectedNegation := fun h => by
  have finite : (ring rationalRing).IsOfFinOrder
      (QuadPoly.neg rationalRing (alpha rationalRing) : Gaussian) :=
    (rational_finite_order_lists.2.1 _).mpr (.inr (.inr (.inr
      ⟨show FiniteRatio.Equivalent _ _ by decide, show FiniteRatio.Equivalent _ _ by decide⟩)))
  rcases (h.2.1 _).mp finite with one | minus | unit | negative
  · exact absurd one.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd minus.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd unit.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)
  · exact absurd negative.2 (show ¬ FiniteRatio.Equivalent _ _ by decide)

def source : Registration arena (type_of% @rational_finite_order_lists) where
  actual := actualNegation
  bridge := Iff.rfl
  variation := ⟨@rational_finite_order_lists, rejectedNegation, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNegation rejectedNegation rejected_law
  dependence := dependenceNegation

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_finite_order_lists) (Realization sigNegation) Unit Unit where
  unitName := .str ``rational_finite_order_lists "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigNegation (fun _ _ z => QuadPoly.neg rationalRing z) (fun e => nomatch
      e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.FiniteOrders
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalFiniteOrderLists

end

end Reg.D5.S3.Algebra.QuadraticNormOne.FiniteOrders
