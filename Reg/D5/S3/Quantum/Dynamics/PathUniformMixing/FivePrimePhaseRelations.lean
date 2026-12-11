import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! Source-bound observations of the finite phase construction. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw (average)
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators ComplexConjugate

noncomputable section

private abbrev filledSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun b => Cell b → ZMod 11)
    (fun b => Slot b → ZMod 11)

private abbrev filledReadout : ∀ (_ : Unit) (b : ℕ), (Cell b → ZMod 11) → (Slot b → ZMod 11) :=
  fun _ _ => fill

private def filledActual : Realization filledSignature :=
  realize filledSignature filledReadout (fun a => nomatch a)

private def filledBad : Realization filledSignature :=
  realize filledSignature (fun _ _ _ => 0) (fun a => nomatch a)

open Classical in
private abbrev filledArena : Arena where
  signature := filledSignature
  Law R := ∀ {b : ℕ} (v : Slot b → ℤ) (_ : weight v ≤ 10),
    average (fun x => character v (R.readout () b x)) =
      if (∃ r c, v = relation r c) then 1 else 0

private theorem filledBad_fails : ¬ filledArena.Law filledBad := by
  intro h
  let v : Slot 1 → ℤ := fun i => if i = cell 0 0 0 then 1 else 0
  have hw : weight v ≤ 10 := by
    norm_num [weight, v, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
  have hn : ¬ ∃ r c, v = relation r c := by
    rintro ⟨r, c, hr⟩
    have h₁ := congrFun hr (rowPivot 0)
    have h₂ := congrFun hr (colPivot 0)
    have h₃ := congrFun hr (cell 0 0 0)
    simp [v, relation] at h₁ h₂ h₃
    omega
  have h₀ := h v hw
  rw [ite_eq_right hn] at h₀
  change average (fun _ : Cell 1 → ZMod 11 => character v 0) = 0 at h₀
  simp [average, character, ZMod.card, Fintype.card_prod, div_self] at h₀

def filledFamily : Registration filledArena (type_of% @average_filled_character) where
  actual := filledActual
  bridge := Iff.rfl
  variation := ⟨@average_filled_character, filledBad, filledBad_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ filledActual filledBad filledBad_fails
  dependence := by
    intro _
    let x : Cell 1 → ZMod 11 := 0
    let y : Cell 1 → ZMod 11 := fun _ => 1
    refine ⟨1, x, y, fun he => ?_⟩
    have := congrFun he (cell 0 0 0)
    change (0 : ZMod 11) = 1 at this
    exact (by decide : (0 : ZMod 11) ≠ 1) this

def filledAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@average_filled_character) (Realization filledSignature) Unit Unit where
  unitName := Lean.Name.str ``average_filled_character "__information_unit"
  realizationName := ``filledFamily
  realizationSource := none
  generated := false
  arena := .source ⟨filledArena⟩
  objectArena := .source ⟨filledArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source filledArena ⟨filledFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize filledSignature filledReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev augmentationSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun b => Slot b → ℤ) (fun _ => ℤ)

private abbrev augmentationReadout : ∀ (_ : Unit) (b : ℕ), (Slot b → ℤ) → (ℤ) :=
  fun _ _ => augmentation

private def augmentationActual : Realization augmentationSignature :=
  realize augmentationSignature augmentationReadout (fun a => nomatch a)

private def augmentationBad : Realization augmentationSignature :=
  realize augmentationSignature (fun _ _ _ => 2) (fun a => nomatch a)

open Classical in
private abbrev augmentationArena : Arena where
  signature := augmentationSignature
  Law R := ∀ {b : ℕ} (_ : 6 ≤ b) (r : Fin b → ℤ) (c : Fin 2 → ℤ)
    (_ : weight (relation r c) ≤ 10),
    (augmentation (relation r c) = 0 →
      relation r c = 0 ∨ ∃ a s, a ≠ s ∧ relation r c = row a - row s) ∧
    R.readout () b (relation r c) ≠ 2 ∧
    (weight (relation r c) ≤ 4 → relation r c = 0)

private theorem augmentationBad_fails : ¬ augmentationArena.Law augmentationBad := by
  intro h
  have hv : relation (0 : Fin 6 → ℤ) 0 = 0 := by
    funext i
    rcases i with a | j | ⟨a, j, k⟩ <;> simp [relation]
  have hw : weight (relation (0 : Fin 6 → ℤ) 0) ≤ 10 := by simp [hv, weight]
  exact (h (by decide) _ _ hw).2.1 rfl

def augmentationFamily : Registration augmentationArena (type_of% @short_relations) where
  actual := augmentationActual
  bridge := Iff.rfl
  variation := ⟨@short_relations, augmentationBad, augmentationBad_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _
      augmentationActual augmentationBad augmentationBad_fails
  dependence := by
    intro _
    refine ⟨6, 0, fun _ => 1, ?_⟩
    change augmentation (0 : Slot 6 → ℤ) ≠
      augmentation (fun _ : Slot 6 => 1)
    norm_num [augmentation, Fintype.card_sum, Fintype.card_prod]

def augmentationAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@short_relations) (Realization augmentationSignature) Unit Unit where
  unitName := Lean.Name.str ``short_relations "__information_unit"
  realizationName := ``augmentationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨augmentationArena⟩
  objectArena := .source ⟨augmentationArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source augmentationArena ⟨augmentationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize augmentationSignature augmentationReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev independentSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun b => Slot b → ℤ)
    (fun b => (Slot b → ZMod 11) → ℂ)

private abbrev independentReadout : ∀ (_ : Unit) (b : ℕ),
    (Slot b → ℤ) → (Slot b → ZMod 11) → ℂ := fun _ _ => character

private def independentActual : Realization independentSignature :=
  realize independentSignature independentReadout (fun a => nomatch a)

private def independentBad : Realization independentSignature :=
  realize independentSignature (fun _ _ _ => 0) (fun a => nomatch a)

open Classical in
private abbrev independentArena : Arena where
  signature := independentSignature
  Law R := ∀ {b : ℕ} (v : Slot b → ℤ) (_ : weight v ≤ 10),
    average (R.readout () b v) = if v = 0 then 1 else 0

private theorem independentBad_fails : ¬ independentArena.Law independentBad := by
  intro h
  have hw : weight (0 : Slot 0 → ℤ) ≤ 10 := by simp [weight]
  have hz := h 0 hw
  change average (0 : (Slot 0 → ZMod 11) → ℂ) = _ at hz
  simp [average] at hz

def independentFamily :
    Registration independentArena (type_of% @average_independent_character) where
  actual := independentActual
  bridge := Iff.rfl
  variation := ⟨@average_independent_character, independentBad, independentBad_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _
    independentActual independentBad independentBad_fails
  dependence := by
    intro _
    let v : Slot 0 → ℤ := fun i => if i = colPivot 0 then 1 else 0
    let x : Slot 0 → ZMod 11 := fun i => if i = colPivot 0 then 1 else 0
    refine ⟨0, 0, v, fun he => ?_⟩
    have hz := congrFun he x
    change character 0 x = character v x at hz
    have hl : character 0 x = 1 := by simp [character]
    have hr : character v x = ZMod.stdAddChar (1 : ZMod 11) := by
      simp [character, v, x]
    rw [hl, hr, ← (ZMod.stdAddChar (N := 11)).map_zero_eq_one] at hz
    exact (by decide : (0 : ZMod 11) ≠ 1) (ZMod.injective_stdAddChar hz)

def independentAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@average_independent_character) (Realization independentSignature) Unit Unit where
  unitName := Lean.Name.str ``average_independent_character "__information_unit"
  realizationName := ``independentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨independentArena⟩
  objectArena := .source ⟨independentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source independentArena ⟨independentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize independentSignature independentReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
