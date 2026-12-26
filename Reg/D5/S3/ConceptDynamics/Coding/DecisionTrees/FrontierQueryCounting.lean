import D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
open _root_.D5.S1.Words.FoveatedFrontier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting

noncomputable section

namespace Recurrence

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q n b : ℕ),
    capacity q n 0 = 1 ∧ capacity q 0 b = 1 ∧
      capacity q (n+1) (b+1) = capacity q n (b+1) + R.readout () () q * capacity q n b

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have h := (H 1 0 0).2.2
  change capacity 1 1 1 = capacity 1 0 1 + 0 * capacity 1 0 0 at h
  norm_num [capacity, Finset.sum_range_succ] at h

def source : Registration arena (type_of% @capacity_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capacity_recurrence, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@capacity_recurrence) (Realization sig) Unit Unit where
  unitName := .str ``capacity_recurrence "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recurrence

namespace AdaptiveCount

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q n b : ℕ),
    (∀ P : FullProtocol q n, (∀ x, (fullRun P x).length ≤ b) →
      fullCount P Finset.univ ≤ capacity q n (R.readout () () b)) ∧
    (∃ P : FullProtocol q n, (∀ x, (fullRun P x).length ≤ b) ∧
      fullCount P Finset.univ = capacity q n b)

private theorem bad : ¬ arena.Law rejected := by
  intro H
  obtain ⟨P,hb,hc⟩ := (full_adaptive_optimum 1 1 1).2
  have h := (H 1 1 1).1 P hb
  change fullCount P Finset.univ ≤ capacity 1 1 0 at h
  rw [hc] at h
  norm_num [capacity, Finset.sum_range_succ] at h

def source : Registration arena (type_of% @full_adaptive_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@full_adaptive_optimum, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_adaptive_optimum) (Realization sig) Unit Unit where
  unitName := .str ``full_adaptive_optimum "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdaptiveCount

namespace AdaptiveFullBudget

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q n b : ℕ),
    (∃ P : FullProtocol q n, (∀ x, (fullRun P x).length ≤ b) ∧
      Function.Injective (fullRun P)) ↔ q = 0 ∨ n ≤ R.readout () () b

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hf := (full_adaptive_recovery 1 1 1).mpr (.inr (by decide))
  have h := (H 1 1 1).mp hf
  exact (by decide : ¬ (1 = 0 ∨ 1 ≤ 0)) h

def source : Registration arena (type_of% @full_adaptive_recovery) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@full_adaptive_recovery, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_adaptive_recovery) (Realization sig) Unit Unit where
  unitName := .str ``full_adaptive_recovery "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdaptiveFullBudget

namespace FixedCount

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {q n : ℕ} (S : Finset (Word q n)),
    jointCount S = 1 + R.readout () () q * ∑ d : Fin n, (covered S d).card

private theorem bad : ¬ arena.Law rejected := by
  intro H
  let S : Finset (Word 1 1) := {fun _ => 0}
  have hc (d : Fin 1) : (covered S d).card = 1 := by
    unfold covered
    simp [S]
  have h := H S
  change jointCount S = 1 + 0 * ∑ d : Fin 1, (covered S d).card at h
  rw [joint_count S] at h
  simp [hc] at h

def source : Registration arena (type_of% @joint_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@joint_count, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@joint_count) (Realization sig) Unit Unit where
  unitName := .str ``joint_count "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedCount

namespace FixedOptimum

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q n b : ℕ),
    (∀ S : Finset (Word q n), S.card ≤ b → jointCount S ≤
      1 + R.readout () () q * ∑ d : Fin n, min b ((q+1)^d.val)) ∧
    (∃ S : Finset (Word q n), S.card ≤ b ∧ jointCount S =
      1 + q * ∑ d : Fin n, min b ((q+1)^d.val))

private theorem bad : ¬ arena.Law rejected := by
  intro H
  obtain ⟨S,hs,hc⟩ := (full_fixed_optimum 1 1 1).2
  have h := (H 1 1 1).1 S hs
  change jointCount S ≤ 1 + 0 * ∑ d : Fin 1, min 1 ((1+1)^d.val) at h
  rw [hc] at h
  simp at h

def source : Registration arena (type_of% @full_fixed_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@full_fixed_optimum, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_fixed_optimum) (Realization sig) Unit Unit where
  unitName := .str ``full_fixed_optimum "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedOptimum

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryCounting
