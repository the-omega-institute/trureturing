import D5.S3.Observer.Separation.TeachingSampleRounds
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration of correction by complete teaching-sample rounds. -/

namespace Reg.D5.S3.Observer.Separation.TeachingSampleRounds

open _root_.D5.S3.Observer.Separation.TeachingSampleRounds
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (Realized)
open _root_.D5.S3.Observer.Separation.FixedBlockTeaching (Teaches)
open _root_.D5.S3.Observer.Separation.BooleanBlockRowRadius (Tables rowDistance)
open _root_.D5.S3.Observer.Separation.BooleanBlockTeacher (Nearest pathCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, I → Type w

private abbrev Sample (P : Params.{u, w}) := Finset ((i : P.1) → P.2 i)

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u, w} Sample Sample

private def actual : Realization sig.{u, w} :=
  realize sig (fun _ _ S => S) (fun e => nomatch e)

private def erased : Realization sig.{u, w} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, w}
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
      [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
      (S : Finset ((i : I) → X i)) (f : Realized X (J → Bool)), S.Nonempty →
      (Teaches (fun _ => True) f S ↔
        ∀ (s t : Tables I X J), t.predict = f.val → Nearest s t →
          ∀ q b, CompleteRounds S q b →
            ∀ r : ℕ → Tables I X J, r 0 = s → LegalRun t q r →
              (r (b (rowDistance s t))).predict = f.val ∧
                pathCost r (b (rowDistance s t)) = rowDistance s t) ∧
      (Teaches (fun _ => True) f (R.readout () ⟨I, X⟩ S) ↔
        ∀ (s t : Tables I X J), t.predict = f.val → Nearest s t →
          ∀ q b, CompleteRounds S q b →
            ∀ r : ℕ → Tables I X J, r 0 = s → LegalRun t q r →
              ∃ n, (r n).predict = f.val)

private abbrev ExampleIndex := ULift.{u} Unit

private abbrev ExampleOutput := ULift.{v} Unit

set_option linter.checkUnivs false in
private abbrev ExampleBlocks : ExampleIndex.{u} → Type w := fun _ => ULift.{w} Unit

private def point : (i : ExampleIndex.{u}) → ExampleBlocks.{u, w} i := fun _ => ⟨()⟩

private def constant (b : Bool) : Realized ExampleBlocks.{u, w} (ExampleOutput.{v} → Bool) :=
  ⟨fun _ _ => b, (fun _ _ => false), (fun _ _ => b), rfl⟩

private theorem bad : ¬ arena.{u, v, w}.Law erased.{u, w} := by
  intro h
  let S : Finset ((i : ExampleIndex.{u}) → ExampleBlocks.{u, w} i) := {point}
  have hs : S.Nonempty := ⟨point, Finset.mem_singleton_self _⟩
  have teach : Teaches (fun _ => True) (constant.{u, v, w} true) S := by
    intro g _ hg
    apply Subtype.ext
    funext x
    have hx : x = point.{u, w} := Subsingleton.elim _ _
    subst x
    exact hg _ (Finset.mem_singleton_self _)
  have eventual := (teaches_iff_round_correction S (constant.{u, v, w} true) hs).2.mp teach
  have erasedTeach := (h S (constant.{u, v, w} true) hs).2.mpr eventual
  have hfalse := erasedTeach (constant.{u, v, w} false) trivial (by
    intro x hx
    change x ∈ (∅ : Finset _) at hx
    exact (Finset.notMem_empty _ hx).elim)
  exact Bool.false_ne_true
    (congrArg (fun f : Realized ExampleBlocks.{u, w} (ExampleOutput.{v} → Bool) =>
      f.val point ⟨()⟩) hfalse)

def source : Registration arena.{u, v, w} (type_of% @teaches_iff_round_correction.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@teaches_iff_round_correction.{u, v, w}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨⟨ExampleIndex.{u}, ExampleBlocks.{u, w}⟩, ∅, {point}, ?_⟩
    change (∅ : Sample (⟨ExampleIndex.{u}, ExampleBlocks.{u, w}⟩ : Params)) ≠ {point}
    intro e
    exact Finset.notMem_empty point (e.symm ▸ Finset.mem_singleton_self _)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@teaches_iff_round_correction.{u, v, w}) (Realization sig.{u, w}) Unit Unit where
  unitName := .str ``teaches_iff_round_correction "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.TeachingSampleRounds
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Observer.Separation.TeachingSampleRounds
