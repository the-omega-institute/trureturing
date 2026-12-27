import D5.S3.Algebra.RootDifferenceProducts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the product of the differences of two lists and of the polynomial with a split
double root. The two statements on the lists with the roots `1-h`, `3` and `1+h`, `5` are not
registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.RootDifferenceProducts

open _root_.D5.S3.Algebra.RootDifferenceProducts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega

noncomputable section

private abbrev sigCross : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, List A)
    (fun p => List p.1) (fun p => p.1)

private def actualCross : Realization sigCross :=
  realize sigCross (fun _ q m => RootLists.crossProduct q.2.2.1 q.2.2.2 m) (fun e => nomatch e)

/-- Every product of differences is replaced by 1. -/
private def rejectedCross : Realization sigCross :=
  realize sigCross (fun _ q _ => q.2.2.1.one) (fun e => nomatch e)

private theorem dependenceCross : ObservationalDependence sigCross actualCross := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, [(0 : Int)]⟩, [(0 : Int)], [], fun h =>
    absurd (show (0 : Int) = 1 from h) (by decide)⟩

private abbrev sigSplit : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, A)
    (fun p => p.1) (fun p => p.1)

private def actualSplit : Realization sigSplit :=
  realize sigSplit (fun _ q z => DoubleRootBudget.split q.2.2.1 q.2.2.2 z) (fun e => nomatch e)

/-- Every value of the split polynomial is replaced by zero. -/
private def rejectedSplit : Realization sigSplit :=
  realize sigSplit (fun _ q _ => q.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceSplit : ObservationalDependence sigSplit actualSplit := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, (0 : Int)⟩, (0 : Int), (1 : Int), fun h =>
    absurd (show (0 : Int) = 1 from h) (by decide)⟩

namespace DiscriminantOfTwoLists

private abbrev arena : Arena where
  signature := sigCross
  Law observed := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (l m : Omega.List A),
      Omega.And
        (r.eqv (RootLists.discriminant r (l.append m))
          (r.mul (r.mul (RootLists.discriminant r l) (RootLists.discriminant r m))
            (r.square (observed.readout () ⟨A, relation, r, l⟩ m))))
        (∀ x : A, r.eqv (RootLists.crossProduct r (.cons x .nil) (l.append m))
          (r.mul (RootLists.crossProduct r (.cons x .nil) l)
            (RootLists.crossProduct r (.cons x .nil) m)))

private theorem rejected_law : ¬ arena.Law rejectedCross := fun h =>
  absurd (show (4 : Int) = 1 from (h intRing intRingLaws [(0 : Int)] [(2 : Int)]).1) (by decide)

def source : Registration arena (type_of% @discriminant_of_two_lists) where
  actual := actualCross
  bridge := Iff.rfl
  variation := ⟨@discriminant_of_two_lists, rejectedCross, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCross rejectedCross rejected_law
  dependence := dependenceCross

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@discriminant_of_two_lists) (Realization sigCross) Unit Unit where
  unitName := .str ``discriminant_of_two_lists "audit"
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
  readout := some (realize sigCross (fun _ q m => RootLists.crossProduct q.2.2.1 q.2.2.2 m) (fun e
    => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.RootDifferenceProducts
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DiscriminantOfTwoLists

namespace DoubleRootWithinEveryBudget

private abbrev arena : Arena where
  signature := sigSplit
  Law observed :=
      Omega.And
        (∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation), r.Laws →
          ∀ e z t : A,
            Omega.And
              (r.eqv (r.sub (r.square z) (observed.readout () ⟨A, relation, r, e⟩ z)) (r.square e))
              (Omega.And
                (r.eqv (r.sub (DoubleRootBudget.split r e (r.add z t))
                    (DoubleRootBudget.split r e z))
                  (r.sub (r.square (r.add z t)) (r.square z)))
                (r.eqv (DoubleRootBudget.split r e z) (r.mul (r.sub z e) (r.add z e)))))
        (∀ b : FiniteRatio, FiniteRatio.Lt .zero b →
          Omega.Exists (fun e : FiniteRatio =>
            Omega.And (FiniteRatio.Lt .zero e) (Omega.And (FiniteRatio.Le (e.mul e) b)
              (Omega.Not (FiniteRatio.Equivalent e e.neg)))))

private theorem rejected_law : ¬ arena.Law rejectedSplit := fun h =>
  absurd (show (1 : Int) = 0 from (h.1 intRing intRingLaws (0 : Int) (1 : Int) (0 : Int)).1)
    (by decide)

def source : Registration arena (type_of% @double_root_within_every_budget) where
  actual := actualSplit
  bridge := Iff.rfl
  variation := ⟨@double_root_within_every_budget, rejectedSplit, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSplit rejectedSplit rejected_law
  dependence := dependenceSplit

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@double_root_within_every_budget) (Realization sigSplit) Unit Unit where
  unitName := .str ``double_root_within_every_budget "audit"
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
  readout := some (realize sigSplit (fun _ q z => DoubleRootBudget.split q.2.2.1 q.2.2.2 z) (fun e
    => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.RootDifferenceProducts
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DoubleRootWithinEveryBudget

end

end Reg.D5.S3.Algebra.RootDifferenceProducts
