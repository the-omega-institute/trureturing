import D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the ordered two-position searches. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound (PassiveProtocol)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section


namespace Fixed

private abbrev sig := signature Unit (fun _ => Finset ℕ) (fun _ => Finset ℕ)

private def actual : Realization sig := realize sig (fun _ _ S => S) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : ℕ) (S : Finset ℕ),
    (∀ p q : Pair n, (∀ c ∈ S, answer c p = answer c q) → p = q) ↔
      ∀ c, 0 < c → c < n → c ∈ R.readout () () S

private theorem bad : ¬ arena.Law erased := by
  intro h
  have hs := (fixed_iff 2 {1}).mpr (by intro c hc hcn; simp; omega)
  have he := (h 2 {1}).mp hs 1 (by decide) (by decide)
  exact Finset.notMem_empty _ he

def source : Registration arena (type_of% @fixed_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_iff, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨(), ∅, {1}, ?_⟩
    change (∅ : Finset ℕ) ≠ {1}
    intro he
    exact Finset.notMem_empty 1 (he.symm ▸ Finset.mem_singleton_self 1)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_iff) (Realization sig) Unit Unit where
  unitName := .str ``fixed_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fixed

namespace Adaptive

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig := realize sig (fun _ _ d => d) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ n d : ℕ, 0 < n →
    ((∃ P : PassiveProtocol ℕ (fun _ => ℕ), Solves P d (fun _ : Pair n => True)) ↔
      n ≤ capacity (R.readout () () d))

private theorem bad : ¬ arena.Law erased := by
  intro h
  have hs := (adaptive_iff 2 1 (by decide)).mpr (by decide)
  exact (by decide : ¬ 2 ≤ capacity 0) ((h 2 1 (by decide)).mp hs)

def source : Registration arena (type_of% @adaptive_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adaptive_iff, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adaptive_iff) (Realization sig) Unit Unit where
  unitName := .str ``adaptive_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Adaptive

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.OrderedPairCuts
