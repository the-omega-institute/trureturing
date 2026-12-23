import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector
import Mathlib.Algebra.Group.ULift

/-! Whole-family interventions for the original cancellation and detection laws. -/

set_option autoImplicit false

namespace Reg.D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector

universe u

namespace Cancellation

abbrev signature : Signature where
  Params := Σ B : Type u, B → ZMod 2
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ZMod 2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} := realize signature
  (fun _ p x => p.2 x) Empty.elim

def rejected : Realization signature.{u} := realize signature
  (fun _ _ _ => 1) Empty.elim

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {B : Type u} [Group B] (T : Subgroup (B × B × B)) (f : B → ZMod 2)
    (_ : Function.Surjective (fun t : T => (t.val.1, t.val.2.2)))
    (_ : Function.Surjective (fun t : T => (t.val.2.1, t.val.2.2)))
    (_ : ∀ t ∈ T, f t.1 + f t.2.1 + f t.2.2 = 0),
    ∀ u v, R.readout () ⟨B, f⟩ (u * v) = f u + f v

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have bad := h (B := ULift.{u} (Multiplicative (ZMod 2))) ⊤ (fun _ => 0)
    (fun p => ⟨⟨(p.1, 1, p.2), Subgroup.mem_top _⟩, rfl⟩)
    (fun p => ⟨⟨(1, p.1, p.2), Subgroup.mem_top _⟩, rfl⟩)
    (by intros; simp) 1 1
  exact one_ne_zero (show (1 : ZMod 2) = 0 from bad)

def evidence : Registration arena.{u} (type_of% (@cancellation_to_additive.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cancellation_to_additive, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e; exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} (ZMod 2), fun x => x.down⟩, ULift.up 0, ULift.up 1, ?_⟩
    exact zero_ne_one

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cancellation_to_additive.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector.cancellation_to_additive.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector.Cancellation.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.2 x) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cancellation

namespace Detector

abbrev signature : Signature where
  Params := Σ B : Type u, B → ZMod 2
  State p := p.1 × p.1 × p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ZMod 2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} := realize signature
  (fun _ p t => p.2 t.1 + p.2 t.2.1 + p.2 t.2.2) Empty.elim

def rejected : Realization signature.{u} := realize signature (fun _ _ _ => 0) Empty.elim

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {B : Type u} [Group B] [Finite B] (T : Subgroup (B × B × B))
    (f : B → ZMod 2)
    (_ : Function.Surjective (fun t : T => (t.val.1, t.val.2.2)))
    (_ : Function.Surjective (fun t : T => (t.val.2.1, t.val.2.2)))
    (_ : f ≠ 0)
    (_ : 2 * Nat.card {x // f x = 1} ≠ Nat.card B),
    ∃ t ∈ T, R.readout () ⟨B, f⟩ t ≠ 0

private abbrev Sample := ULift.{u} (Multiplicative (ZMod 3))

private def sampleF (x : Sample.{u}) : ZMod 2 :=
  if x.down = Multiplicative.ofAdd 1 then 1 else 0

private theorem sample_nonzero : sampleF.{u} ≠ 0 := by
  intro he
  have bad := congrFun he (ULift.up (Multiplicative.ofAdd 1))
  exact one_ne_zero (show (1 : ZMod 2) = 0 from by simpa [sampleF] using bad)

private theorem sample_card : Nat.card {x : Sample.{u} // sampleF x = 1} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨ULift.up (Multiplicative.ofAdd 1), by simp [sampleF]⟩, ?_⟩
  intro x
  apply Subtype.ext
  apply ULift.ext
  simpa [sampleF] using x.property

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hc : 2 * Nat.card {x : Sample.{u} // sampleF x = 1} ≠ Nat.card Sample.{u} := by
    rw [sample_card]
    simp [Sample, Nat.card_eq_fintype_card]
  obtain ⟨t, _, ht⟩ := h (B := Sample.{u}) ⊤ sampleF
    (fun p => ⟨⟨(p.1, 1, p.2), Subgroup.mem_top _⟩, rfl⟩)
    (fun p => ⟨⟨(1, p.1, p.2), Subgroup.mem_top _⟩, rfl⟩)
    sample_nonzero hc
  exact ht rfl

def evidence : Registration arena.{u} (type_of% (@exists_detected_tuple.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_detected_tuple, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e; exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} (ZMod 2), fun x => x.down⟩,
      (ULift.up 0, ULift.up 0, ULift.up 0),
      (ULift.up 1, ULift.up 0, ULift.up 0), ?_⟩
    exact zero_ne_one

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_detected_tuple.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector.exists_detected_tuple.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector.Detector.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p t => p.2 t.1 + p.2 t.2.1 + p.2 t.2.2) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Detector

end Reg.D5.S3.FiniteGroups.SubdirectProducts.BinaryCubeDetector
