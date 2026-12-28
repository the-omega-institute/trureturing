import D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ordered ring in which the form or the bound is computed, and of the
rational five-point form as a function of its entry `t`. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast

open _root_.D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio CommRingOps OrderedRingOps intOrdered intOrderedLaws rationalRing)
open Omega (ratioOrdered)
open Omega.OrderedRingOps (threePointForm transportedForm PositiveInverses TransportedReadings
  TransportedCap)
open Omega.FiniteRatio (Le Equivalent zero one oneHalf fiveQuarters)

noncomputable section

private theorem int_le {a b : Int} (h : intOrdered.le a b) : a ≤ b := h

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Equivalent x y) :=
  Int.decEq (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private abbrev sig : Signature :=
  signature (Σ A : Type, A → A → Prop)
    (fun p => OrderedRingOps p.1 p.2) (fun p => OrderedRingOps p.1 p.2)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig
    (fun _ _ o => ⟨⟨o.ring.constant, o.ring.add, fun _ _ => o.ring.zero, o.ring.neg⟩, o.le,
        o.leTest⟩)
    (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨Int, @Omega.Eq Int⟩, intOrdered, ⟨⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩,
    intOrdered.le, intOrdered.leTest⟩, fun h => absurd (show (1 : Int) = 0 from
    congrArg (fun o : OrderedRingOps Int (@Omega.Eq Int) => o.ring.constant true) h) (by decide)⟩

private abbrev sigForm : Signature :=
  signature (Unit)
    (fun _ => FiniteRatio) (fun _ => FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio →
        FiniteRatio →
      FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio)

private def actualForm : Realization sigForm :=
  realize sigForm (fun _ _ t => transportedForm rationalRing t) (fun e => nomatch e)

/-- The form is computed with the entry zero in place of `t`. -/
private def rejectedForm : Realization sigForm :=
  realize sigForm (fun _ _ _ => transportedForm rationalRing zero) (fun e => nomatch e)

private theorem dependenceForm : ObservationalDependence sigForm actualForm := by
  intro _
  exact ⟨(), zero, one, fun h =>
    absurd (congrArg (fun form : FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio →
        FiniteRatio →
      FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio → FiniteRatio =>
        (form zero zero zero zero zero one one zero zero zero).num) h)
      (show ¬ (transportedForm rationalRing zero zero zero zero zero zero one one zero zero
          zero).num =
        (transportedForm rationalRing one zero zero zero zero zero one one zero zero zero).num by
        decide)⟩

namespace ThreePointContrastIff

private abbrev arena : Arena where
  signature := sig
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}
      (_ : o.Laws) (r d : A),
      Omega.Iff
        (Omega.Exists fun a : A => Omega.Exists fun b : A =>
          Omega.And (o.le o.ring.zero a) (Omega.And (o.le o.ring.zero b)
            (Omega.And (o.ring.eqv (o.ring.sub a b) d)
              (∀ x y z : A, o.le o.ring.zero (threePointForm (observed.readout () ⟨A, relation⟩
                  o).ring r a b x y z)))))
        (o.le (o.ring.add (o.ring.square r) (o.ring.square d)) o.ring.one)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (int_le ((h intOrderedLaws (1 : Int) 1).mp ⟨(1 : Int), (0 : Int),
    show (0 : Int) ≤ 1 by decide, show (0 : Int) ≤ 0 by decide, rfl,
    fun _ _ _ => show (0 : Int) ≤ 0 from Int.le_refl 0⟩)) (by decide)

def source : Registration arena (type_of% @three_point_contrast_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_point_contrast_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_point_contrast_iff) (Realization sig) Unit Unit where
  unitName := .str ``three_point_contrast_iff "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "body", "arg", "arg", "arg", "body", "body", "body", "arg", "fn", "fn", "fn",
        "fn", "fn", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreePointContrastIff

namespace FivePointContrastIffOfInverses

private abbrev arena : Arena where
  signature := sig
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}
      (_ : o.Laws) (_ : PositiveInverses o) (t d : A) (_ : o.le o.ring.zero t),
      Omega.Iff (TransportedReadings o t d) (TransportedCap (observed.readout () ⟨A, relation⟩ o) t
          (o.ring.square d))

private theorem rejected_law : ¬ arena.Law rejected := fun h => by
  have readings : TransportedReadings ratioOrdered zero one :=
    (five_point_contrast_iff_of_inverses Omega.ratioOrderedLaws Omega.FiniteRatio.positiveInverses
      zero one (show Le zero zero by decide)).mpr
      ⟨fun _ => show Le _ _ by decide, fun no => absurd (show Le _ _ by decide) no,
        fun no => absurd (show Le _ _ by decide) no⟩
  exact absurd (((h Omega.ratioOrderedLaws Omega.FiniteRatio.positiveInverses zero one
    (show Le zero zero by decide)).mp readings).1 (show Le zero one by decide))
    (show ¬ Le one zero by decide)

def source : Registration arena (type_of% @five_point_contrast_iff_of_inverses) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@five_point_contrast_iff_of_inverses, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_point_contrast_iff_of_inverses) (Realization sig) Unit Unit where
  unitName := .str ``five_point_contrast_iff_of_inverses "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn",
        "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FivePointContrastIffOfInverses

namespace FivePointContrastIff

private abbrev arena : Arena where
  signature := sigForm
  Law observed := ∀ (t d : FiniteRatio) (_ : Le zero t),
      Omega.Iff
        (Omega.Exists fun a : FiniteRatio => Omega.Exists fun b : FiniteRatio =>
          Omega.Exists fun c : FiniteRatio => Omega.Exists fun e : FiniteRatio =>
            Omega.Exists fun s : FiniteRatio =>
              Omega.And
                (Omega.And (Omega.And (Le zero a) (Le zero b))
                  (Omega.And (Le zero c) (Omega.And (Le zero e) (Le zero s))))
                (Omega.And (Equivalent (a.sub b) d)
                  (∀ x y z w v : FiniteRatio,
                    Le zero (observed.readout () () t a b c e s x y z w v))))
        (Omega.And (Le t oneHalf → Le d.square (one.sub t.square).square)
          (Omega.And
            (Omega.Not (Le t oneHalf) → Le (t.sub oneHalf).square (one.sub t.square) →
              Le d.square (fiveQuarters.sub t).square)
            (Omega.Not (Le t oneHalf) →
              Omega.Not (Le (t.sub oneHalf).square (one.sub t.square)) →
                Le d.square (((t.add t).sub one).square.mul (one.sub t.square)))))

private theorem rejected_law : ¬ arena.Law rejectedForm := fun h => by
  obtain ⟨a, b, c, e, s, nonneg, gap, form⟩ := (five_point_contrast_iff zero one
    (show Le _ _ by decide)).mpr ⟨fun _ => by decide, fun no => absurd (by decide) no,
      fun no => absurd (by decide) no⟩
  exact absurd (((h one one (by decide)).mp ⟨a, b, c, e, s, nonneg, gap, form⟩).2.2
    (by decide) (by decide)) (by decide)

def source : Registration arena (type_of% @five_point_contrast_iff) where
  actual := actualForm
  bridge := Iff.rfl
  variation := ⟨@five_point_contrast_iff, rejectedForm, rejected_law⟩
  sensitivity := sensitivity arena.Law actualForm rejectedForm rejected_law
  dependence := dependenceForm

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_point_contrast_iff) (Realization sigForm) Unit Unit where
  unitName := .str ``five_point_contrast_iff "audit"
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
  readout := some (realize sigForm (fun _ _ t => transportedForm rationalRing t) (fun e => nomatch
      e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "body", "body", "body", "body", "body",
        "arg", "fn", "fn", "fn", "fn", "fn", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FivePointContrastIff

end

end Reg.D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast
