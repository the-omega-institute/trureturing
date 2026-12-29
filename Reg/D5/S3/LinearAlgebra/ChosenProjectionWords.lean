import D5.S3.LinearAlgebra.ChosenProjectionWords
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the negation, of the chosen projection of a subspace, of the word for
intersections, of the nested word and of the value of an expression at two chosen projections. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.ChosenProjectionWords

open _root_.D5.S3.LinearAlgebra.ChosenProjectionWords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.F4Subspace
open Omega.F4Subspace.M3 (InImage)

noncomputable section

/-- A matrix that is not zero and has square zero. -/
private abbrev step : M3 := ⟨⟨.zero, .one, .zero⟩, .zero, .zero⟩

private theorem step_square : ¬ Omega.Eq (step.mul step) step := fun h =>
  nomatch congrArg (fun X : M3 => X.row₁.y) h

private theorem whole_good : GoodMeet M3.one M3.one :=
  (words_valid_iff_trace_condition M3.one M3.one rfl rfl).1.mp
    (words_give_intersection_and_sum .whole .whole).1

private theorem sum_projection (A B : M3) : ∃ J, ProjectsOntoSum A B J := by
  obtain ⟨J, square, image⟩ := exists_projection_of_linear (S := fun v => ∃ x y, InImage A x ∧
    InImage B y ∧ v = x.add y)
    ⟨⟨.zero, .zero, (isLinear_image A).1, (isLinear_image B).1, rfl⟩, by
      rintro _ _ ⟨x, y, hx, hy, rfl⟩ ⟨x', y', hx', hy', rfl⟩
      exact ⟨x.add x', y.add y', (isLinear_image A).2.1 _ _ hx hx',
        (isLinear_image B).2.1 _ _ hy hy', V3.add_add_add_comm x y x' y'⟩, by
      rintro c _ ⟨x, y, hx, hy, rfl⟩
      exact ⟨V3.smul c x, V3.smul c y, (isLinear_image A).2.2 c _ hx,
        (isLinear_image B).2.2 c _ hy, V3.smul_add c x y⟩⟩ fun _ => Classical.em _
  exact ⟨J, square, fun v => (image v).symm⟩

/-- Some projection onto the sum of the images of two matrices. -/
private def sumProjection (A B : M3) : M3 := (sum_projection A B).choose

/-- The word for the sum as an expression. -/
private abbrev sumWord : Formula :=
  .neg (.mul (.mul (.mul (.neg (.mul (.mul (.mul (.neg .left) .right) .left) .right)) (.neg .left))
    (.neg .right)) (.neg .left))

private abbrev sigNegation : Signature :=
  signature (Unit) (fun _ => M3) (fun _ => M3)

private def actualNegation : Realization sigNegation :=
  realize sigNegation (fun _ _ X => X.neg) (fun e => nomatch e)

/-- Every negation is replaced by the matrix itself. -/
private def rejectedNegation : Realization sigNegation :=
  realize sigNegation (fun _ _ X => X) (fun e => nomatch e)

private theorem dependenceNegation : ObservationalDependence sigNegation actualNegation := by
  intro ⟨⟩
  exact ⟨(), .zero, .one, fun h =>
    nomatch congrArg (fun X : M3 => X.row₁.x) h⟩

private abbrev sigProjection : Signature :=
  signature (Unit) (fun _ => Subspace) (fun _ => M3)

private def actualProjection : Realization sigProjection :=
  realize sigProjection (fun _ _ U => U.projection) (fun e => nomatch e)

/-- Every chosen projection is replaced by a matrix with square zero. -/
private def rejectedProjection : Realization sigProjection :=
  realize sigProjection (fun _ _ _ => step) (fun e => nomatch e)

private theorem dependenceProjection : ObservationalDependence sigProjection actualProjection := by
  intro ⟨⟩
  exact ⟨(), .zero, .whole, fun h =>
    nomatch congrArg (fun X : M3 => X.row₁.x) h⟩

private abbrev sigChosen : Signature :=
  signature (Subspace) (fun _ => Subspace) (fun _ => M3)

private def actualChosen : Realization sigChosen :=
  realize sigChosen (fun _ U V => M3.meet U.projection V.projection) (fun e => nomatch e)

/-- Every value of the word is replaced by a matrix with square zero. -/
private def rejectedChosen : Realization sigChosen :=
  realize sigChosen (fun _ _ _ => step) (fun e => nomatch e)

private theorem dependenceChosen : ObservationalDependence sigChosen actualChosen := by
  intro ⟨⟩
  exact ⟨.whole, .zero, .whole, fun h =>
    nomatch congrArg (fun X : M3 => X.row₁.x) h⟩

private abbrev sigMeet : Signature :=
  signature (M3) (fun _ => M3) (fun _ => M3)

private def actualMeet : Realization sigMeet :=
  realize sigMeet (fun _ P Q => M3.meet P Q) (fun e => nomatch e)

/-- Every value of the word is replaced by a matrix with square zero. -/
private def rejectedMeet : Realization sigMeet :=
  realize sigMeet (fun _ _ _ => step) (fun e => nomatch e)

private theorem dependenceMeet : ObservationalDependence sigMeet actualMeet := by
  intro ⟨⟩
  exact ⟨.one, .zero, .one, fun h =>
    nomatch congrArg (fun X : M3 => X.row₁.x) h⟩

private abbrev sigNested : Signature :=
  signature (Σ _ : Subspace, Subspace) (fun _ => Subspace) (fun _ => M3)

private def actualNested : Realization sigNested :=
  realize sigNested (fun _ q W =>
    M3.join (M3.meet q.1.projection q.2.projection) W.projection) (fun e => nomatch e)

/-- Every value of the nested word is replaced by some projection onto the sum. -/
private def rejectedNested : Realization sigNested :=
  realize sigNested (fun _ q W =>
    sumProjection (M3.meet q.1.projection q.2.projection) W.projection) (fun e => nomatch e)

private theorem dependenceNested : ObservationalDependence sigNested actualNested := by
  intro ⟨⟩
  exact ⟨⟨.zero, .zero⟩, .zero, .whole, fun h =>
    nomatch congrArg (fun X : M3 => X.row₁.x) h⟩

private abbrev sigExpression : Signature :=
  signature (Σ _ : Subspace → M3, Σ _ : M3 → M3, Σ _ : Formula, Subspace)
    (fun _ => Subspace) (fun _ => M3)

private def actualExpression : Realization sigExpression :=
  realize sigExpression (fun _ q V =>
    q.2.2.1.eval q.2.1 (q.1 q.2.2.2) (q.1 V)) (fun e => nomatch e)

/-- Every value of an expression is replaced by the projection chosen for the zero subspace. -/
private def rejectedExpression : Realization sigExpression :=
  realize sigExpression (fun _ q _ => q.1 .zero) (fun e => nomatch e)

private theorem dependenceExpression : ObservationalDependence sigExpression actualExpression := by
  intro ⟨⟩
  exact ⟨⟨Subspace.projection, M3.neg, .right, .zero⟩, .zero, .whole, fun h =>
    nomatch congrArg (fun X : M3 => X.row₁.x) h⟩

namespace NegationLaws

private abbrev arena : Arena where
  signature := sigNegation
  Law observed :=
      Omega.And (∀ X : M3, Omega.Eq (X.mul X) X → Omega.And (Omega.Eq (observed.readout () () X)
        (M3.one.add X))
          (Omega.Eq (X.neg.mul X.neg) X.neg))
        (Omega.And (∀ X : M3, Omega.Not (Omega.Eq (X.mul X) X) → Omega.Eq X.neg X)
          (Omega.And (∀ X : M3, Omega.Eq X.neg.neg X)
            (Omega.And
              (∀ g h X : M3, Omega.Eq (g.mul h) M3.one → Omega.Eq (h.mul g) M3.one →
                Omega.Eq ((g.mul X).mul h).neg ((g.mul X.neg).mul h))
              (∀ X : M3, Omega.Eq X.transpose.neg X.neg.transpose))))

private theorem rejected_law : ¬ arena.Law rejectedNegation := fun h =>
  nomatch congrArg (fun X : M3 => X.row₁.x) (h.1 .zero rfl).1

def source : Registration arena (type_of% @negation_laws) where
  actual := actualNegation
  bridge := Iff.rfl
  variation := ⟨@negation_laws, rejectedNegation, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNegation rejectedNegation rejected_law
  dependence := dependenceNegation

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@negation_laws) (Realization sigNegation) Unit Unit where
  unitName := .str ``negation_laws "audit"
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
  readout := some (realize sigNegation (fun _ _ X => X.neg) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.ChosenProjectionWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NegationLaws

namespace LinearSubspaceHasOneChosenProjection

private abbrev arena : Arena where
  signature := sigProjection
  Law observed :=
      Omega.And
        (∀ S : V3 → Prop, IsLinear S → (∀ v, Omega.Or (S v) (Omega.Not (S v))) →
          Omega.Exists (fun U : Subspace =>
            Omega.And (∀ v, Omega.Iff (S v) (InImage U.projection v))
              (∀ V : Subspace, (∀ v, Omega.Iff (S v) (InImage V.projection v)) → Omega.Eq V U)))
        (Omega.And (∀ U : Subspace, Omega.And (Omega.Eq (U.projection.mul U.projection)
          U.projection)
            (Omega.And (IsLinear (InImage U.projection))
              (Omega.Eq (observed.readout () () U).neg U.complement.projection)))
          (Omega.And (∀ U V : Subspace, Omega.Iff (Omega.Eq U.code V.code) (Omega.Eq U V))
            (∀ n : Omega.Nat, Omega.Iff (Omega.Exists (fun U : Subspace => Omega.Eq U.code n))
              (Omega.Nat.lt n 44))))

private theorem rejected_law : ¬ arena.Law rejectedProjection := fun h =>
  nomatch congrArg (fun X : M3 => X.row₁.y) (h.2.1 .whole).2.2

def source : Registration arena (type_of% @linear_subspace_has_one_chosen_projection) where
  actual := actualProjection
  bridge := Iff.rfl
  variation := ⟨@linear_subspace_has_one_chosen_projection, rejectedProjection, rejected_law⟩
  sensitivity := sensitivity arena.Law actualProjection rejectedProjection rejected_law
  dependence := dependenceProjection

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linear_subspace_has_one_chosen_projection) (Realization sigProjection) Unit Unit where
  unitName := .str ``linear_subspace_has_one_chosen_projection "audit"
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
  readout := some (realize sigProjection (fun _ _ U => U.projection) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.ChosenProjectionWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LinearSubspaceHasOneChosenProjection

namespace WordsGiveIntersectionAndSum

private abbrev arena : Arena where
  signature := sigChosen
  Law observed := ∀ (U V : Subspace),
      Omega.And
        (ProjectsOntoMeet U.projection V.projection (observed.readout () U V))
        (ProjectsOntoSum U.projection V.projection (M3.join U.projection V.projection))

private theorem rejected_law : ¬ arena.Law rejectedChosen := fun h =>
  step_square (h .whole .whole).1.1

def source : Registration arena (type_of% @words_give_intersection_and_sum) where
  actual := actualChosen
  bridge := Iff.rfl
  variation := ⟨@words_give_intersection_and_sum, rejectedChosen, rejected_law⟩
  sensitivity := sensitivity arena.Law actualChosen rejectedChosen rejected_law
  dependence := dependenceChosen

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@words_give_intersection_and_sum) (Realization sigChosen) Unit Unit where
  unitName := .str ``words_give_intersection_and_sum "audit"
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
  readout := some (realize sigChosen (fun _ U V => M3.meet U.projection V.projection) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.ChosenProjectionWords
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

end WordsGiveIntersectionAndSum

namespace WordsOfCommutingProjections

private abbrev arena : Arena where
  signature := sigMeet
  Law observed :=
      Omega.And
        (∀ P Q : M3, Omega.Eq (P.mul P) P → Omega.Eq (Q.mul Q) Q →
          Omega.Eq (P.mul Q) (Q.mul P) →
            Omega.And (Omega.Eq (observed.readout () P Q) (P.mul Q))
              (Omega.Eq (M3.join P Q)
                (M3.one.add ((M3.one.add P).mul (M3.one.add Q)))))
        (∀ a b c : Omega.Bool, Omega.Exists (fun U : Subspace => Omega.Eq U.projection
          (M3.diagonal (Subspace.bit a) (Subspace.bit b) (Subspace.bit c))))

private theorem rejected_law : ¬ arena.Law rejectedMeet := fun h =>
  nomatch congrArg (fun X : M3 => X.row₁.y) (h.1 .one .one rfl rfl rfl).1

def source : Registration arena (type_of% @words_of_commuting_projections) where
  actual := actualMeet
  bridge := Iff.rfl
  variation := ⟨@words_of_commuting_projections, rejectedMeet, rejected_law⟩
  sensitivity := sensitivity arena.Law actualMeet rejectedMeet rejected_law
  dependence := dependenceMeet

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@words_of_commuting_projections) (Realization sigMeet) Unit Unit where
  unitName := .str ``words_of_commuting_projections "audit"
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
  readout := some (realize sigMeet (fun _ P Q => M3.meet P Q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.ChosenProjectionWords
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordsOfCommutingProjections

namespace WordsValidIffTraceCondition

private abbrev arena : Arena where
  signature := sigMeet
  Law observed := ∀ (P Q : M3) (_ : Omega.Eq (P.mul P) P) (_ : Omega.Eq (Q.mul Q) Q),
      Omega.And (Omega.Iff (ProjectsOntoMeet P Q (observed.readout () P Q)) (GoodMeet P Q))
        (Omega.Iff (ProjectsOntoSum P Q (M3.join P Q)) (GoodJoin P Q))

private theorem rejected_law : ¬ arena.Law rejectedMeet := fun h =>
  step_square ((h .one .one rfl rfl).1.mpr whole_good).1

def source : Registration arena (type_of% @words_valid_iff_trace_condition) where
  actual := actualMeet
  bridge := Iff.rfl
  variation := ⟨@words_valid_iff_trace_condition, rejectedMeet, rejected_law⟩
  sensitivity := sensitivity arena.Law actualMeet rejectedMeet rejected_law
  dependence := dependenceMeet

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@words_valid_iff_trace_condition) (Realization sigMeet) Unit Unit where
  unitName := .str ``words_valid_iff_trace_condition "audit"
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
  readout := some (realize sigMeet (fun _ P Q => M3.meet P Q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.ChosenProjectionWords
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordsValidIffTraceCondition

namespace WordsCannotBeNested

private abbrev arena : Arena where
  signature := sigNested
  Law observed :=
      Omega.Not (∀ U V W : Subspace,
        ProjectsOntoSum (M3.meet U.projection V.projection) W.projection
          (observed.readout () ⟨U, V⟩ W))

private theorem rejected_law : ¬ arena.Law rejectedNested := fun h =>
  h fun U V W => (sum_projection (M3.meet U.projection V.projection) W.projection).choose_spec

def source : Registration arena (type_of% @words_cannot_be_nested) where
  actual := actualNested
  bridge := Iff.rfl
  variation := ⟨@words_cannot_be_nested, rejectedNested, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNested rejectedNested rejected_law
  dependence := dependenceNested

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@words_cannot_be_nested) (Realization sigNested) Unit Unit where
  unitName := .str ``words_cannot_be_nested "audit"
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
  readout := some (realize sigNested (fun _ q W =>
    M3.join (M3.meet q.1.projection q.2.projection) W.projection) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.ChosenProjectionWords
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["arg", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordsCannotBeNested

namespace NoComplementedChoiceIsClosed

private abbrev arena : Arena where
  signature := sigExpression
  Law observed := ∀ (s : Subspace → M3) (_ : IsChoice s) (N : M3 → M3) (_ : Equivariant N)
      (f : Formula),
      Omega.And
        (Omega.Not (∀ U V, Omega.Exists (fun W =>
          Omega.And (Omega.Eq (observed.readout () ⟨s, N, f, U⟩ V) (s W))
            (ProjectsOntoSum (s U) (s V) (f.eval N (s U) (s V))))))
        (Omega.Not (∀ U V, Omega.Exists (fun W =>
          Omega.And (Omega.Eq (f.eval N (s U) (s V)) (s W))
            (ProjectsOntoMeet (s U) (s V) (f.eval N (s U) (s V))))))

private theorem rejected_law : ¬ arena.Law rejectedExpression := fun h =>
  (h Subspace.projection Subspace.projection_isChoice M3.neg neg_equivariant sumWord).1
    fun U V => ⟨.zero, rfl, (words_give_intersection_and_sum U V).2⟩

def source : Registration arena (type_of% @no_complemented_choice_is_closed) where
  actual := actualExpression
  bridge := Iff.rfl
  variation := ⟨@no_complemented_choice_is_closed, rejectedExpression, rejected_law⟩
  sensitivity := sensitivity arena.Law actualExpression rejectedExpression rejected_law
  dependence := dependenceExpression

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_complemented_choice_is_closed) (Realization sigExpression) Unit Unit where
  unitName := .str ``no_complemented_choice_is_closed "audit"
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
  readout := some (realize sigExpression (fun _ q V =>
    q.2.2.1.eval q.2.1 (q.1 q.2.2.2) (q.1 V)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.ChosenProjectionWords
    definition := none
    coordinates := #[0, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NoComplementedChoiceIsClosed

end

end Reg.D5.S3.LinearAlgebra.ChosenProjectionWords
