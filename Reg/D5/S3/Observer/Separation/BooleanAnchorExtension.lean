import D5.S3.Observer.Separation.BooleanAnchorExtension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Observer.Separation.BooleanAnchorExtension

open _root_.D5.S3.Observer.Separation.BooleanAnchorExtension
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (evaluate)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, I → Type v
private abbrev Families (P : Params.{u,v}) := (i : P.1) → Set (P.2 i → Bool)

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v} Families Families

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ _ B => B) (fun e => nomatch e)

private def erased : Realization sig.{u,v} :=
  realize sig (fun _ P _ i => (∅ : Set (P.2 i → Bool))) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R :=
    ∀ {I : Type u} {X : I → Type v} (A : Set (Point X)) (x y : Point X)
      (L : Point X → Bool) [Finite I] (B : (i : I) → Set (X i → Bool))
      (_ : ∀ i, (B i).Nonempty)
      (_ : ∀ i (a c : X i), a ≠ c → ∃ g ∈ B i, g a ≠ g c)
      (_ : Separated A B),
      ∃ b : Encoder X, ∃ H : (I → Bool) → Bool,
        (∀ p ∈ A ∪ {x,y}, evaluate b H p = L p) ∧ OneFree (R.readout () ⟨I, X⟩ B) b

private abbrev test : Params.{u,v} :=
  ⟨ULift.{u} Bool, fun _ => ULift.{v} Unit⟩

private theorem bad : ¬ arena.{u,v}.Law erased.{u,v} := by
  intro H
  let x : Point test.{u,v}.2 := fun _ => ⟨()⟩
  let B : Families test.{u,v} := fun _ => Set.univ
  have hn : ∀ i, (B i).Nonempty := fun _ => ⟨fun _ => false, trivial⟩
  have hs : ∀ i (a c : test.{u,v}.2 i), a ≠ c → ∃ g ∈ B i, g a ≠ g c :=
    fun _ a c h => (h (Subsingleton.elim a c)).elim
  have ha : Separated (∅ : Set (Point test.{u,v}.2)) B :=
    fun _ h => h.elim
  obtain ⟨b, _, _, free⟩ := H (X := test.{u,v}.2) ∅ x x (fun _ => false) B hn hs ha
  change OneFree (fun i => (∅ : Set (test.{u,v}.2 i → Bool))) b at free
  have he : (⟨false⟩ : test.{u,v}.1) = ⟨true⟩ := free (by simp) (by simp)
  cases he

private theorem depends (r : Unit) :
    ∃ (P : Params.{u,v}) (B C : Families P), actual.readout r P B ≠ actual.readout r P C := by
  refine ⟨test, fun _ => ∅, fun _ => Set.univ, ?_⟩
  intro h
  have he := congrFun h (⟨false⟩ : test.{u,v}.1)
  have hm : (fun _ : test.{u,v}.2 ⟨false⟩ => false) ∈
      (Set.univ : Set (test.{u,v}.2 ⟨false⟩ → Bool)) := trivial
  change (∅ : Set (test.{u,v}.2 ⟨false⟩ → Bool)) = Set.univ at he
  rw [← he] at hm
  exact hm

def source : Registration arena.{u,v} (type_of% @two_point_extension.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_point_extension.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_point_extension.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``two_point_extension "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanAnchorExtension
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Observer.Separation.BooleanAnchorExtension
