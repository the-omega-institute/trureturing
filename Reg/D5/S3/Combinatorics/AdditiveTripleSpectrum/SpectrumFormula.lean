import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.AdditiveTripleSpectrum.SpectrumFormula
import Reg.Support.SingleDependentReadout

/-! Observe the selected shift set's cardinality in the partition criterion. -/

namespace Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.SpectrumFormula

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.AdditiveTripleSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

private abbrev countSignature :=
  signature ℕ (fun n => Finset (Fin n → ZMod 3)) (fun _ => ℕ)

private def actual : Realization countSignature :=
  realize countSignature (fun _ _ A => A.card) (fun e => nomatch e)

private def rejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := countSignature
  Law R := ∀ (n s t k z : ℕ), 0 < t →
    ((∃ A B : Finset (Fin n → ZMod 3), R.readout () n A = s ∧ B.card = t ∧
      (∃ (ℓ : ℕ) (_ : ℓ ≤ k) (d : Fin ℓ → ℕ), HasFlatDecomposition (n := n) d ↑B) ∧
      tripleCount A B = z) ↔
    ∃ (ℓ : ℕ) (_ : 0 < ℓ) (_ : ℓ ≤ k) (d : Fin ℓ → ℕ),
      (∀ i, d i ≤ n) ∧ (∑ i, 3 ^ d i) = t ∧
      ∃ π : Setoid (TemplateDifference d), PartitionRealizes n s z π)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  let B : Finset (Fin 0 → ZMod 3) := {0}
  have hflat : HasFlatDecomposition (n := 0) (fun _ : Fin 1 => 0) ↑B := by
    refine ⟨fun _ => 0, fun _ => ⊥, ?_, ?_, ?_⟩
    · simp
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    · ext x
      simp [B, translatedSubmodule]
  have hright := (exists_tripleCount_iff_partitionRealizes 0 0 1 1 0 (by decide)).mp
    ⟨∅, B, Finset.card_empty, Finset.card_singleton _, ⟨1, le_rfl, _, hflat⟩,
      by simp [tripleCount]⟩
  obtain ⟨A, _, hA, _⟩ := (h 0 0 1 1 0 (by decide)).mpr hright
  exact Nat.one_ne_zero hA

private theorem dependence : ObservationalDependence countSignature actual := by
  intro role
  refine ⟨0, ∅, {0}, ?_⟩
  simp [actual, realize]

def family : Registration arena (type_of% @exists_tripleCount_iff_partitionRealizes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_tripleCount_iff_partitionRealizes, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_tripleCount_iff_partitionRealizes) (Realization countSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.exists_tripleCount_iff_partitionRealizes.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.SpectrumFormula
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.SpectrumFormula
