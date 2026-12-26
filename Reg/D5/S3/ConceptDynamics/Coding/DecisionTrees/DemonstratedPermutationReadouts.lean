import D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound registrations for the observation image and its cardinality. -/

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationOrder
open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts

universe u

noncomputable section

private abbrev Test := ULift.{u} (Fin 5)

private theorem enough : 5 ≤ Fintype.card Test.{u} := by simp [Test]

private theorem testCompatible : Compatible (⟨0⟩ : Test.{u}) ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨2⟩ := by
  unfold Compatible
  decide

private abbrev Label := Σ I : Type u, I

private abbrev labelSig := signature Label.{u} (fun p => p.1) (fun p => p.1)

private def value : Realization labelSig.{u} :=
  realize labelSig (fun _ _ x => x) (fun e => nomatch e)

private def constant : Realization labelSig.{u} :=
  realize labelSig (fun _ p _ => p.2) (fun e => nomatch e)

private theorem label_varies (_ : Unit) :
    ∃ (p : Label.{u}) (a b : p.1), value.readout () p a ≠ value.readout () p b :=
  ⟨⟨Test.{u}, ⟨0⟩⟩, ⟨0⟩, ⟨1⟩, by decide⟩


namespace PrescribedAnswer

private abbrev arena : Arena where
  signature := labelSig.{u}
  Law R := ∀ {I : Type u} [Fintype I] (_hN : 5 ≤ Fintype.card I)
    (d e x a b u v : I) (_hdx : d ≠ x),
    (∃ w : Input I, readings x w = (a, b, u, v) ∧ Admissible d e x w) ↔
      Compatible x a b u v ∧ e ≠ u ∧ e ≠ R.readout () ⟨I, e⟩ v ∧
        ¬ (e = d ∧ d = a ∧ d = b ∧ u ≠ x ∧ v ≠ x)

private theorem bad : ¬ arena.{u}.Law constant.{u} := by
  intro h
  have hd : (⟨4⟩ : Test.{u}) ≠ ⟨0⟩ := by decide
  have hr := (fixed_readings_iff enough.{u} ⟨4⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨2⟩ hd).mpr
    ⟨testCompatible.{u}, by decide, by decide, fun hb => (hd hb.1.symm).elim⟩
  exact ((h enough.{u} ⟨4⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨2⟩ hd).mp hr).2.2.1 rfl

def source : Registration arena.{u} (type_of% @fixed_readings_iff.{u}) where
  actual := value
  bridge := Iff.rfl
  variation := ⟨fixed_readings_iff, constant, bad⟩
  sensitivity := sensitivity arena.Law value constant bad
  dependence := label_varies

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fixed_readings_iff.{u}) (Realization labelSig.{u}) Unit Unit where
  unitName := .str ``fixed_readings_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelSig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrescribedAnswer

namespace VariableAnswer

private abbrev arena : Arena where
  signature := labelSig.{u}
  Law R := ∀ {I : Type u} [Fintype I] (_hN : 5 ≤ Fintype.card I)
    (d x a b u v : I) (_hdx : d ≠ x),
    (∃ e : I, ∃ w : Input I, readings x w = (a, b, u, v) ∧ Admissible d e x w) ↔
      Compatible x a b u (R.readout () ⟨I, u⟩ v)

private theorem bad : ¬ arena.{u}.Law constant.{u} := by
  intro h
  have hd : (⟨4⟩ : Test.{u}) ≠ ⟨0⟩ := by decide
  have hr := (variable_answer_readings_iff enough.{u} ⟨4⟩ ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨2⟩ hd).mpr
    testCompatible.{u}
  exact ((h enough.{u} ⟨4⟩ ⟨0⟩ ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨2⟩ hd).mp hr).1 rfl

def source : Registration arena.{u} (type_of% @variable_answer_readings_iff.{u}) where
  actual := value
  bridge := Iff.rfl
  variation := ⟨variable_answer_readings_iff, constant, bad⟩
  sensitivity := sensitivity arena.Law value constant bad
  dependence := label_varies

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@variable_answer_readings_iff.{u}) (Realization labelSig.{u}) Unit Unit where
  unitName := .str ``variable_answer_readings_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelSig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VariableAnswer

namespace ImageCard

private abbrev Inputs := Σ I : Type u, Σ _ : Fintype I, I

private abbrev cardSig := signature Inputs.{u} (fun p => p.1) (fun _ => ℕ)

private def count (p : Inputs.{u}) (x : p.1) : ℕ :=
  (@image p.1 p.2.1 p.2.2 x).card

private def actual : Realization cardSig.{u} :=
  realize cardSig (fun _ => count) (fun e => nomatch e)

private def rejected : Realization cardSig.{u} :=
  realize cardSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := cardSig.{u}
  Law R := ∀ {I : Type u} [F : Fintype I] (_hN : 5 ≤ Fintype.card I)
    (d x : I) (_hdx : d ≠ x),
    R.readout () ⟨I, F, d⟩ x = (Fintype.card I - 1) * (Fintype.card I - 2) *
      (Fintype.card I ^ 2 - 2 * Fintype.card I + 4)

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hd : (⟨4⟩ : Test.{u}) ≠ ⟨0⟩ := by decide
  have hh := h enough.{u} ⟨4⟩ ⟨0⟩ hd
  change 0 = (Fintype.card Test.{u} - 1) * (Fintype.card Test.{u} - 2) *
    (Fintype.card Test.{u} ^ 2 - 2 * Fintype.card Test.{u} + 4) at hh
  norm_num [Test] at hh

private theorem zero_image {I : Type u} [Fintype I] (d : I) :
    image d d = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  unfold image at hr
  obtain ⟨w, hw, _⟩ := Finset.mem_image.mp hr
  obtain ⟨e, he⟩ := (Finset.mem_filter.mp hw).2
  exact he.1 rfl

private theorem count_ne (p : Inputs.{u}) (x : p.1)
    (hN : 5 ≤ @Fintype.card p.1 p.2.1) (hd : p.2.2 ≠ x) :
    actual.readout () p p.2.2 ≠ actual.readout () p x := by
  obtain ⟨I, F, d⟩ := p
  let _ : Fintype I := F
  change 5 ≤ Fintype.card I at hN
  change (image d d).card ≠ (image d x).card
  rw [zero_image, Finset.card_empty, card_image hN d x hd]
  symm
  apply Nat.ne_of_gt
  have h1 : 0 < Fintype.card I - 1 := by omega
  have h2 : 0 < Fintype.card I - 2 := by omega
  exact Nat.mul_pos (Nat.mul_pos h1 h2) (by omega)

private theorem card_varies (_ : Unit) :
    ∃ (p : Inputs.{u}) (a b : p.1), actual.readout () p a ≠ actual.readout () p b := by
  let d : Test.{u} := ⟨4⟩
  let x : Test.{u} := ⟨0⟩
  let p : Inputs.{u} := ⟨Test.{u}, inferInstance, d⟩
  exact ⟨p, d, x, count_ne p x enough.{u} (by decide)⟩

def source : Registration arena.{u} (type_of% @card_image.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_image, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := card_varies

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_image.{u}) (Realization cardSig.{u}) Unit Unit where
  unitName := .str ``card_image "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSig (fun _ p x => (@image p.1 p.2.1 p.2.2 x).card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ImageCard

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts
