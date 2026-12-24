import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
import Reg.Support.DependentFamily

/-! The readout assigns to incidence and coordinate permutations their expanded graph action. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

-- The point and block carriers have independent source universes.
set_option linter.checkUnivs false in
abbrev signature : Signature where
  Params := Σ P : Type u, Σ B : Type v, Σ _ : P → B → Prop, ℕ
  State p := AutomorphismData p.2.2.1 p.2.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := graph p.2.2.1 p.2.2.2 ≃g graph p.2.2.1 p.2.2.2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ _ d => d.lift) (fun e => nomatch e)

def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => SimpleGraph.Iso.refl) (fun e => nomatch e)

private abbrev sample : signature.{u,v}.Params :=
  ⟨ULift.{u} (Fin 3), ULift.{v} Unit, fun _ _ => True, 2⟩

private theorem sample_threePoints : ThreePoints sample.{u,v}.2.2.1 := by
  intro _
  refine ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, trivial, trivial, trivial, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

private def fixed : signature.{u,v}.State sample.{u,v} :=
  AutomorphismData.ofIncidence ⟨Equiv.refl _, Equiv.refl _, fun _ _ => Iff.rfl⟩

private def moved : signature.{u,v}.State sample.{u,v} :=
  { fixed with coordinate := fun _ => Equiv.swap (0 : Fin 2) 1 }

private theorem fixed_lift :
    fixed.{u,v}.lift = (SimpleGraph.Iso.refl : signature.{u,v}.Output () sample.{u,v}) := by
  apply RelIso.ext
  rintro (⟨p, i⟩ | ⟨⟨p, b⟩, hp⟩) <;> rfl

private theorem moved_ne_refl :
    moved.{u,v}.lift ≠ (SimpleGraph.Iso.refl : signature.{u,v}.Output () sample.{u,v}) := by
  intro h
  let x : Vertex sample.{u,v}.2.2.1 2 := .inl (⟨0⟩, 0)
  have he : moved.{u,v}.lift x = x :=
    congrArg (fun a : signature.{u,v}.Output () sample.{u,v} => a x) h
  have hi : (Equiv.swap (0 : Fin 2) 1) 0 = 0 := congrArg Prod.snd (Sum.inl.inj he)
  simp at hi

private theorem actual_dependence : ObservationalDependence signature.{u,v} actual := by
  rintro ⟨⟩
  refine ⟨sample, moved, fixed, ?_⟩
  intro h
  apply moved_ne_refl
  exact h.trans fixed_lift

set_option linter.checkUnivs false in
abbrev classificationArena : Arena where
  signature := signature.{u,v}
  Law r := ∀ {P : Type u} {B : Type v} {I : P → B → Prop} {K : ℕ},
    ThreePoints I → 0 < K → ∀ a : graph I K ≃g graph I K,
      ∃! d : AutomorphismData I K, r.readout () ⟨P, B, I, K⟩ d = a

private theorem rejected_classification : ¬ classificationArena.{u,v}.Law rejected := by
  intro h
  obtain ⟨_, he, _⟩ := h sample_threePoints (by decide) moved.{u,v}.lift
  exact moved_ne_refl he.symm

def classificationEvidence :
    Registration classificationArena.{u,v} (type_of% @classification.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classification, rejected, rejected_classification⟩
  sensitivity :=
    ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
      rejected_classification⟩,
      fun e => nomatch e⟩
  dependence := actual_dependence

def classificationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@classification.{u,v}) (Realization signature.{u,v}) Unit Unit := {
  unitName :=
    `D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms.classification.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms.classificationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨classificationArena⟩
  objectArena := .source ⟨classificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classificationArena ⟨classificationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d.lift) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

set_option linter.checkUnivs false in
abbrev compositionArena : Arena where
  signature := signature.{u,v}
  Law r := ∀ {P : Type u} {B : Type v} {I : P → B → Prop} {K : ℕ}
    (first second : AutomorphismData I K),
    (first.comp second).lift = (r.readout () ⟨P, B, I, K⟩ first).comp second.lift

private theorem rejected_composition : ¬ compositionArena.{u,v}.Law rejected := by
  intro h
  apply moved_ne_refl
  have he := (AutomorphismData.lift_comp moved.{u,v} fixed.{u,v}).symm.trans (h moved fixed)
  change moved.{u,v}.lift.comp fixed.{u,v}.lift =
    SimpleGraph.Iso.refl.comp fixed.{u,v}.lift at he
  rw [fixed_lift.{u,v}, SimpleGraph.Iso.comp_refl, SimpleGraph.Iso.comp_refl] at he
  exact he

def compositionEvidence :
    Registration compositionArena.{u,v} (type_of% @AutomorphismData.lift_comp.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@AutomorphismData.lift_comp, rejected, rejected_composition⟩
  sensitivity :=
    ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
      rejected_composition⟩,
      fun e => nomatch e⟩
  dependence := actual_dependence

def compositionRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@AutomorphismData.lift_comp.{u,v}) (Realization signature.{u,v}) Unit Unit := {
  unitName :=
    `D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms.AutomorphismData.lift_comp.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms.compositionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨compositionArena⟩
  objectArena := .source ⟨compositionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compositionArena ⟨compositionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d.lift) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Geometry.FiniteGeometry.FrasserFlagAutomorphisms
