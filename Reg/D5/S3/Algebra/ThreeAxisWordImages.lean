import D5.S3.Algebra.ThreeAxisWordImages
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the action and of the product of words. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.ThreeAxisWordImages

open _root_.D5.S3.Algebra.ThreeAxisWordImages
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.ClosedWord

noncomputable section

/-- The word that sends every vector to zero. -/
private abbrev zeroWord : Word := ⟨.zero, .zero⟩

/-- Only the zero vector is a value of the zero word. -/
private theorem zero_value {x : Point} (h : Omega.Exists fun y => Omega.Eq (zeroWord.act y) x) :
    x = Point.zero := h.elim fun _ value => value.symm

private theorem one_ne : ¬ Point.one = Point.zero := fun h => nomatch congrArg Point.first h

private abbrev sigAction : Signature :=
  signature (Word) (fun _ => Point) (fun _ => Point)

private def actualAction : Realization sigAction :=
  realize sigAction (fun _ P x => P.act x) (fun e => nomatch e)

/-- Every word acts as the identity. -/
private def rejectedAction : Realization sigAction :=
  realize sigAction (fun _ _ x => x) (fun e => nomatch e)

private theorem dependenceAction : ObservationalDependence sigAction actualAction := by
  intro _
  exact ⟨Word.unit, .zero, .one, fun h => nomatch congrArg Point.first h⟩

private abbrev sigProduct : Signature :=
  signature (Word) (fun _ => Word) (fun _ => Word)

private def actualProduct : Realization sigProduct :=
  realize sigProduct (fun _ P Q => P.comp Q) (fun e => nomatch e)

/-- Every product is replaced by its left factor. -/
private def rejectedProduct : Realization sigProduct :=
  realize sigProduct (fun _ P _ => P) (fun e => nomatch e)

private theorem dependenceProduct : ObservationalDependence sigProduct actualProduct := by
  intro _
  exact ⟨Word.unit, .unit, zeroWord, fun h => nomatch congrArg (fun P => P.mult.first) h⟩

namespace IdempotentImagesAreFlats

private abbrev arena : Arena where
  signature := sigAction
  Law observed :=
      Omega.And
        (∀ P : Word, P.Idempotent →
          Omega.Exists fun J : Axis → Omega.Bool => Omega.Exists fun c : Point =>
            ∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (P.act y) x)
              (∀ i, Omega.Eq (J i) Omega.Bool.true → Omega.Eq (x.get i) (c.get i)))
        (Omega.And
          (∀ P Q : Word, P.Idempotent → Q.Idempotent →
            (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (observed.readout () P y) x)
              (Omega.Exists fun y => Omega.Eq (Q.act y) x)) → Omega.Eq P Q)
          (∀ (J : Axis → Omega.Bool) (c : Point),
            Omega.Exists fun P : Word => Omega.And P.Idempotent
              (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (P.act y) x)
                (∀ i, Omega.Eq (J i) Omega.Bool.true → Omega.Eq (x.get i) (c.get i)))))

private theorem rejected_law : ¬ arena.Law rejectedAction := fun h =>
  nomatch congrArg (fun P => P.mult.first) (h.2.1 zeroWord Word.unit rfl rfl fun x =>
    ⟨fun _ => ⟨x, Word.act_unit x⟩, fun _ => ⟨x, rfl⟩⟩)

def source : Registration arena (type_of% @idempotent_images_are_flats) where
  actual := actualAction
  bridge := Iff.rfl
  variation := ⟨@idempotent_images_are_flats, rejectedAction, rejected_law⟩
  sensitivity := sensitivity arena.Law actualAction rejectedAction rejected_law
  dependence := dependenceAction

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_images_are_flats) (Realization sigAction) Unit Unit where
  unitName := .str ``idempotent_images_are_flats "audit"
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
  readout := some (realize sigAction (fun _ P x => P.act x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ThreeAxisWordImages
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "body", "body", "domain", "body", "fn",
        "arg", "arg", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IdempotentImagesAreFlats

namespace EveryImageIsIdempotentImage

private abbrev arena : Arena where
  signature := sigAction
  Law observed := ∀ (P : Word),
      Omega.Exists fun E : Word => Omega.And E.Idempotent
        (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq (observed.readout () E y) x)
          (Omega.Exists fun y => Omega.Eq (P.act y) x))

private theorem rejected_law : ¬ arena.Law rejectedAction := fun h => by
  obtain ⟨_, _, same⟩ := h zeroWord
  exact one_ne (zero_value ((same Point.one).mp ⟨Point.one, rfl⟩))

def source : Registration arena (type_of% @every_image_is_idempotent_image) where
  actual := actualAction
  bridge := Iff.rfl
  variation := ⟨@every_image_is_idempotent_image, rejectedAction, rejected_law⟩
  sensitivity := sensitivity arena.Law actualAction rejectedAction rejected_law
  dependence := dependenceAction

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@every_image_is_idempotent_image) (Realization sigAction) Unit Unit where
  unitName := .str ``every_image_is_idempotent_image "audit"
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
  readout := some (realize sigAction (fun _ P x => P.act x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ThreeAxisWordImages
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EveryImageIsIdempotentImage

namespace IdempotentWordsCommuteIff

private abbrev arena : Arena where
  signature := sigProduct
  Law observed := ∀ {P Q : Word} (_ : P.Idempotent) (_ : Q.Idempotent),
      Omega.And
        (Omega.Iff (Omega.Eq (observed.readout () P Q) (Q.comp P))
          (Omega.Exists fun x => Omega.And (Omega.Eq (P.act x) x) (Omega.Eq (Q.act x) x)))
        (Omega.Iff (Omega.Eq (P.comp Q) (Q.comp P))
          (∀ x, Omega.Iff (Omega.Exists fun y => Omega.Eq ((P.comp Q).act y) x)
            (Omega.And (Omega.Exists fun y => Omega.Eq (P.act y) x)
              (Omega.Exists fun y => Omega.Eq (Q.act y) x))))

private theorem rejected_law : ¬ arena.Law rejectedProduct := fun h =>
  nomatch congrArg (fun P => P.mult.first) ((h (P := Word.unit) (Q := zeroWord) rfl rfl).1.mpr
    ⟨Point.zero, rfl, rfl⟩)

def source : Registration arena (type_of% @idempotent_words_commute_iff) where
  actual := actualProduct
  bridge := Iff.rfl
  variation := ⟨@idempotent_words_commute_iff, rejectedProduct, rejected_law⟩
  sensitivity := sensitivity arena.Law actualProduct rejectedProduct rejected_law
  dependence := dependenceProduct

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_words_commute_iff) (Realization sigProduct) Unit Unit where
  unitName := .str ``idempotent_words_commute_iff "audit"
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
  readout := some (realize sigProduct (fun _ P Q => P.comp Q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ThreeAxisWordImages
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IdempotentWordsCommuteIff

end

end Reg.D5.S3.Algebra.ThreeAxisWordImages
