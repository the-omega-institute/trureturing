import D5.S3.Algebra.QuadraticFieldCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ring and of the coefficient `b` in the field criterion. Each rejected
realization replaces one occurrence and breaks the law. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.QuadraticFieldCriterion

open _root_.D5.S3.Algebra.QuadraticFieldCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio CommRingOps QuadPoly rationalRing intRing
  intRingLaws)
open Omega.QuadPoly (discriminant norm trace)

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The coefficient `b` in the discriminant is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => FiniteRatio.ofInt Omega.Int.zero) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .zero, .one, fun h =>
    absurd (show (0 : Int) = 1 from congrArg FiniteRatio.num h) (by decide)⟩

private def two : FiniteRatio := FiniteRatio.ofInt Omega.Int.two

/-- The discriminant of `t² = t + 2` is nine, the square of three. -/
private theorem nine_square :
    ¬ ∀ s : FiniteRatio, Omega.Not (s.square.Equivalent (discriminant rationalRing .one two)) :=
  fun h => h (FiniteRatio.ofInt 3) (show (9 : Int) = 9 from rfl)

/-- The discriminant of `t² = 2` is eight, which lies between the squares of two and three. -/
private theorem eight_nonsquare (s : FiniteRatio) : Omega.Not
    (s.square.Equivalent (discriminant rationalRing (FiniteRatio.ofInt Omega.Int.zero) two)) :=
  between_squares_not_rational_square (n := 8) (k := 2) (show 2 * 2 < 8 by decide)
    (show 8 < 3 * 3 by decide) s

namespace FourMulNorm

private abbrev Params := Σ A : Type, A → A → Prop

private abbrev ringSig : Signature :=
  signature Params (fun p => CommRingOps p.1 p.2) (fun p => CommRingOps p.1 p.2)

private def ringActual : Realization ringSig :=
  realize ringSig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by zero. -/
private def ringRejected : Realization ringSig :=
  realize ringSig (fun _ _ r => ⟨r.constant, r.add, fun _ _ => r.zero, r.neg⟩)
    (fun e => nomatch e)

private theorem ring_dependence : ObservationalDependence ringSig ringActual := by
  intro _
  exact ⟨⟨Int, @Omega.Eq Int⟩, intRing, ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩,
    fun h => absurd (show (1 : Int) = 0 from congrArg (fun r => r.constant true) h) (by decide)⟩

private abbrev arena : Arena where
  signature := ringSig
  Law R := ∀ {A : Type} {relation : A → A → Prop} {b c : A} (r : CommRingOps A relation)
      (_ : r.Laws) (z : QuadPoly A b c),
      r.eqv (r.mul (r.square r.two) (norm (R.readout () ⟨A, relation⟩ r) z))
        (r.sub (r.square (trace r z)) (r.mul (discriminant r b c) (r.square z.linear)))

private theorem rejected_law : ¬ arena.Law ringRejected := fun h =>
  absurd (show (0 : Int) = 4 from
    h (b := (0 : Int)) (c := (0 : Int)) intRing intRingLaws (QuadPoly.one intRing)) (by decide)

def source : Registration arena (type_of% @four_mul_norm) where
  actual := ringActual
  bridge := Iff.rfl
  variation := ⟨@four_mul_norm, ringRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ringActual ringRejected rejected_law
  dependence := ring_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_mul_norm) (Realization ringSig) Unit Unit where
  unitName := .str ``four_mul_norm "audit"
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
  readout := some (realize ringSig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticFieldCriterion
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FourMulNorm

namespace NormNonzeroIffNonsquare

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ b c : FiniteRatio,
      Omega.Iff
        (∀ z : QuadPoly FiniteRatio b c,
          Omega.Not (QuadPoly.Equivalent rationalRing z (QuadPoly.zero rationalRing)) →
          Omega.Not ((norm rationalRing z).Equivalent FiniteRatio.zero))
        (∀ s : FiniteRatio,
          Omega.Not (s.square.Equivalent (discriminant rationalRing (R.readout () () b) c)))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nine_square ((norm_nonzero_iff_nonsquare .one two).1
    ((h .one two).2 eight_nonsquare))

def source : Registration arena (type_of% @norm_nonzero_iff_nonsquare) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_nonzero_iff_nonsquare, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_nonzero_iff_nonsquare) (Realization sig) Unit Unit where
  unitName := .str ``norm_nonzero_iff_nonsquare "audit"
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
    owner := `D5.S3.Algebra.QuadraticFieldCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormNonzeroIffNonsquare

namespace InversesIffNonsquare

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ b c : FiniteRatio,
      Omega.Iff
        (∀ z : QuadPoly FiniteRatio b c,
          Omega.Not (QuadPoly.Equivalent rationalRing z (QuadPoly.zero rationalRing)) →
          Omega.Exists fun w : QuadPoly FiniteRatio b c =>
            QuadPoly.Equivalent rationalRing (QuadPoly.mul rationalRing z w)
              (QuadPoly.one rationalRing))
        (∀ s : FiniteRatio,
          Omega.Not (s.square.Equivalent (discriminant rationalRing (R.readout () () b) c)))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nine_square ((inverses_iff_nonsquare .one two).1
    ((h .one two).2 eight_nonsquare))

def source : Registration arena (type_of% @inverses_iff_nonsquare) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverses_iff_nonsquare, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverses_iff_nonsquare) (Realization sig) Unit Unit where
  unitName := .str ``inverses_iff_nonsquare "audit"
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
    owner := `D5.S3.Algebra.QuadraticFieldCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InversesIffNonsquare

end

end Reg.D5.S3.Algebra.QuadraticFieldCriterion
