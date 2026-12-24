import D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for the embedding criterion and the six-leaf coloring. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

attribute [local irreducible] allPairsTwoSteps hasSpanningCopyCheck

private def mono : Coloring 6 := fun _ => 0

private theorem mono_missing : mono.labelGraph 1 = ⊥ := by
  ext x y
  simp [TopEdgeLabeling.labelGraph_adj, EdgeLabeling.get, mono]

private theorem mono_has_copy : HasSpanningCopy mono := by
  apply (hasSpanningCopy_iff_criterion mono).mpr
  unfold hasSpanningCopyCheck
  apply decide_eq_true
  refine ⟨1, 0, 1, by decide, ?_⟩
  simp [mono_missing, neighbors]

private theorem mono_fails_check : allPairsTwoSteps mono ≠ true := by
  intro h
  unfold allPairsTwoSteps at h
  simpa [mono_missing] using (of_decide_eq_true h) 1 0 1

private abbrev witnessSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Coloring 6) (fun _ => Bool)

private def witnessActual : Realization witnessSignature :=
  realize witnessSignature (fun _ _ χ => allPairsTwoSteps χ) (fun e => nomatch e)

private def witnessRejected : Realization witnessSignature :=
  realize witnessSignature (fun _ _ _ => false) (fun e => nomatch e)

private def witnessArena : Arena where
  signature := witnessSignature
  Law R := ∃ χ, R.readout () () χ = true ∧ SixWitness χ

private theorem witnessRejected_fails : ¬ witnessArena.Law witnessRejected := by
  rintro ⟨_, h, _⟩
  exact Bool.false_ne_true h

def witnessFamily : Registration witnessArena (type_of% exists_six_witness) where
  actual := witnessActual
  bridge := by
    change (∃ χ, allPairsTwoSteps χ = true ∧ SixWitness χ) ↔
      (∃ χ, allPairsTwoSteps χ = true ∧ SixWitness χ)
    exact Iff.rfl
  variation := by
    refine ⟨?_, witnessRejected, witnessRejected_fails⟩
    change ∃ χ, allPairsTwoSteps χ = true ∧ SixWitness χ
    exact exists_six_witness
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ witnessRejected_fails
  dependence := by
    intro i
    obtain ⟨χ, hχ⟩ := exists_six_witness
    refine ⟨(), χ, mono, ?_⟩
    change allPairsTwoSteps χ ≠ allPairsTwoSteps mono
    exact fun h => mono_fails_check (h ▸ hχ.1)

def witnessAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exists_six_witness (Realization witnessSignature) Unit Unit where
  unitName := Lean.Name.str ``exists_six_witness "__information_unit"
  realizationName := ``witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature (fun _ _ χ => allPairsTwoSteps χ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev criterionSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ Coloring (fun _ => Bool)

private def criterionActual : Realization criterionSignature :=
  realize criterionSignature (fun _ _ χ => hasSpanningCopyCheck χ) (fun e => nomatch e)

private def criterionRejected : Realization criterionSignature :=
  realize criterionSignature (fun _ _ _ => false) (fun e => nomatch e)

private def criterionArena : Arena where
  signature := criterionSignature
  Law R := ∀ {a : ℕ} (χ : Coloring a), HasSpanningCopy χ ↔ R.readout () a χ = true

private theorem criterionRejected_fails : ¬ criterionArena.Law criterionRejected := by
  intro h
  exact Bool.false_ne_true ((h mono).mp mono_has_copy)

def criterionFamily : Registration criterionArena (type_of% @hasSpanningCopy_iff_criterion) where
  actual := criterionActual
  bridge := Iff.rfl
  variation := ⟨@hasSpanningCopy_iff_criterion, criterionRejected, criterionRejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ criterionRejected_fails
  dependence := by
    intro i
    obtain ⟨χ, hχ⟩ := exists_six_witness
    refine ⟨(6 : ℕ), mono, χ, ?_⟩
    change hasSpanningCopyCheck mono ≠ hasSpanningCopyCheck χ
    intro h
    have hmono := (hasSpanningCopy_iff_criterion mono).mp mono_has_copy
    exact hχ.2.2 ((hasSpanningCopy_iff_criterion χ).mpr (h ▸ hmono))

def criterionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasSpanningCopy_iff_criterion) (Realization criterionSignature) Unit Unit where
  unitName := Lean.Name.str ``hasSpanningCopy_iff_criterion "__information_unit"
  realizationName := ``criterionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨criterionArena⟩
  objectArena := .source ⟨criterionArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source criterionArena ⟨criterionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize criterionSignature (fun _ _ χ => hasSpanningCopyCheck χ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness
