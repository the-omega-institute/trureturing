import D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the marked word and the horizontal and frame counts. -/
namespace Reg.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts

open _root_.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open scoped Quaternion

set_option autoImplicit false

noncomputable section

private theorem one_ne_neg_one : (1 : U) ≠ -1 := by
  intro h
  have e := congrArg (fun q : U => (q : ℍ[ℝ]).re) h
  change (1 : ℝ) = -1 at e
  norm_num at e

private theorem identity_word (q : U) : loopWord 1 1 1 1 q = q :=
  (loop_iff false 1 1 1 1).mpr (by simp [liftSign]) q

private abbrev WordParams := Σ _ : U, Σ _ : U, Σ _ : U, U

private abbrev wordSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature WordParams (fun _ => U) (fun _ => U)

private def wordActual : Realization wordSignature :=
  realize wordSignature (fun _ p q => loopWord p.1 p.2.1 p.2.2.1 p.2.2.2 q)
    (fun e => nomatch e)

private def wordErased : Realization wordSignature :=
  realize wordSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem word_dependence : ObservationalDependence wordSignature wordActual := by
  intro role
  refine ⟨⟨1, 1, 1, 1⟩, 1, -1, ?_⟩
  dsimp only [wordActual, realize]
  rw [identity_word, identity_word]
  exact one_ne_neg_one

namespace Criterion

private abbrev arena : Arena where
  signature := wordSignature
  Law R := ∀ (negative : Bool) (x y u v : U),
    (∀ q : U, R.readout () ⟨x, y, u, v⟩ q = liftSign negative q) ↔
      (x * v * x⁻¹ = u⁻¹ ∨ x * v * x⁻¹ = -u⁻¹) ∧
        (x * y) * u * (x * y)⁻¹ * u⁻¹ = liftSign negative 1

private theorem erased_fails : ¬ arena.Law wordErased := by
  intro h
  have eq := (h false 1 1 1 1).mpr (by simp [liftSign]) (-1)
  exact one_ne_neg_one eq

def source : Registration arena (type_of% @loop_iff) where
  actual := wordActual
  bridge := by
    dsimp only [arena, wordActual, realize]
    exact Iff.rfl
  variation := by
    refine ⟨?_, wordErased, erased_fails⟩
    dsimp only [arena, wordActual, realize]
    intro negative x y u v
    exact loop_iff negative x y u v
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law wordActual wordErased erased_fails
  dependence := word_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@loop_iff) (Realization wordSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.loop_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.Criterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature
    (fun _ p q => loopWord p.1 p.2.1 p.2.2.1 p.2.2.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
    definition := none
    coordinates := #[1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace Sign

private abbrev arena : Arena where
  signature := wordSignature
  Law R := ∀ (e f : Bool) (x y u v q : U),
    loopWord (liftSign e x) y (liftSign f u) v q = R.readout () ⟨x, y, u, v⟩ q

private theorem erased_fails : ¬ arena.Law wordErased := by
  intro h
  have eq := h false false 1 1 1 1 (-1)
  change loopWord 1 1 1 1 (-1) = 1 at eq
  exact one_ne_neg_one ((identity_word (-1)).symm.trans eq).symm

def source : Registration arena (type_of% @loop_sign_invariant) where
  actual := wordActual
  bridge := by
    dsimp only [arena, wordActual, realize]
    exact Iff.rfl
  variation := by
    refine ⟨?_, wordErased, erased_fails⟩
    dsimp only [arena, wordActual, realize]
    intro e f x y u v q
    exact loop_sign_invariant e f x y u v q
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law wordActual wordErased erased_fails
  dependence := word_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@loop_sign_invariant) (Realization wordSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.loop_sign_invariant.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.Sign.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature
    (fun _ p q => loopWord p.1 p.2.1 p.2.2.1 p.2.2.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
    definition := none
    coordinates := #[2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sign

namespace Throat

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Label (fun _ => Label) (fun _ => ℕ × ℕ × ℕ)

private def actual : Realization signature :=
  realize signature (fun _ x y => horizontalChoices x y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private theorem at_unit_throat (h : Label) : SameClass (unit 0 * unit h) (unit h) := by
  have one : unit 0 = 1 := by
    apply Subtype.ext
    exact Quaternion.ext _ _ (by norm_num [unit, realify, native])
      (by norm_num [unit, realify, native]) (by norm_num [unit, realify, native])
      (by norm_num [unit, realify, native])
  exact Or.inl (by rw [one, one_mul])

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 0, 1, ?_⟩
  change horizontalChoices 0 0 ≠ horizontalChoices 0 1
  rw [(fixed_throat_counts 0 0 0 (at_unit_throat 0)).1,
    (fixed_throat_counts 0 1 1 (at_unit_throat 1)).1]
  decide

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x y h : Label), SameClass (unit x * unit y) (unit h) →
    R.readout () x y = classCounts h ∧ signedChoices x y = 2 * (classCounts h).2.1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have eq := (h 0 0 0 (at_unit_throat 0)).1
  change (0, 0, 0) = classCounts 0 at eq
  exact (by decide : (0, 0, 0) ≠ classCounts (0 : Label)) eq

def source : Registration arena (type_of% @fixed_throat_counts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_throat_counts, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_throat_counts) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.fixed_throat_counts.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.Throat.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x y => horizontalChoices x y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Throat

namespace Frame

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset Label)
    (fun _ => ℕ × ℕ × ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ classes => frameChoices classes) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (576, 504, 72)) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), ∅, Finset.univ, ?_⟩
  change frameChoices ∅ ≠ frameChoices Finset.univ
  rw [(fixed_frame_counts ∅).2.2, frameChoices]
  simp

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ classes : Finset Label,
    (∀ h : Label, (throatFibre h).card = 12) ∧
    R.readout () () classes =
      (∑ h ∈ classes, 12 * (classCounts h).1,
       ∑ h ∈ classes, 12 * (classCounts h).2.1,
       ∑ h ∈ classes, 12 * (classCounts h).2.2) ∧
    frameChoices Finset.univ = (576, 504, 72)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have eq := (h ∅).2.1
  change (576, 504, 72) =
    (∑ h ∈ (∅ : Finset Label), 12 * (classCounts h).1,
     ∑ h ∈ (∅ : Finset Label), 12 * (classCounts h).2.1,
     ∑ h ∈ (∅ : Finset Label), 12 * (classCounts h).2.2) at eq
  simp at eq

def source : Registration arena (type_of% @fixed_frame_counts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_frame_counts, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_frame_counts) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.fixed_frame_counts.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts.Frame.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ classes => frameChoices classes) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Frame

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
