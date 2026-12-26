import D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
open _root_.D5.S1.Words.FoveatedFrontier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification

noncomputable section

private def zeroWord : Word 1 1 := fun _ => 0
private def oneWord : Word 1 1 := fun _ => 1

private theorem word_ne : zeroWord ≠ oneWord := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrFun h 0)

namespace Prefix

private abbrev sig := signature (Σ _ : ℕ, ℕ) (fun p => Word p.1 p.2) (fun p => Word p.1 p.2)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {q n : ℕ} {f x y : Word q n} {d : Fin n} {c : Fin (q+1)} (hc : c ≠ f d)
    (_h : frontierProjection f x = .inl ⟨d,c,hc⟩),

    (frontierProjection f (R.readout () ⟨q,n⟩ y) = .inl ⟨d,c,hc⟩) ↔
      ∀ i ≤ d, y i = x i

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hr : frontierProjection zeroWord oneWord = .inl ⟨0,1,hne⟩ :=
    (projection_peripheral_iff zeroWord oneWord 0 1 hne).mpr
      ⟨rfl, fun _ hi => (Fin.not_lt_zero _ hi).elim⟩
  have h := H (f := zeroWord) (x := oneWord) (y := oneWord) hne hr |>.mpr (fun _ _ => rfl)
  change frontierProjection zeroWord zeroWord = .inl ⟨0,1,hne⟩ at h
  rw [(projection_focus_iff zeroWord zeroWord).mpr rfl] at h
  cases h

def source : Registration arena (type_of% @projection_peripheral_agreement_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_peripheral_agreement_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨⟨1,1⟩, zeroWord, oneWord, word_ne⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projection_peripheral_agreement_iff) (Realization sig) Unit Unit where
  unitName := .str ``projection_peripheral_agreement_iff "audit"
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
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prefix

namespace FullSample

private abbrev sig := signature (Σ _ : ℕ, ℕ) (fun p => Finset (Word p.1 (p.2+1))) (fun p => Finset (Word p.1 (p.2+1)))

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {q n : ℕ} (_hq : 0 < q) (S : Finset (Word q (n+1))),
    Function.Injective (fullTable S) ↔ Covers (R.readout () ⟨q,n⟩ S)

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hc : Covers (Finset.univ : Finset (Word 1 1)) := by
    intro p
    exact ⟨Fin.snoc p 0, Finset.mem_univ _, Fin.init_snoc _ _⟩
  have hi := (full_fixed_iff (q := 1) (n := 0) (by decide) Finset.univ).mpr hc
  have h := (H (q := 1) (n := 0) (by decide) Finset.univ).mp hi
  obtain ⟨w,hw,_⟩ := h (fun i => Fin.elim0 i)
  exact Finset.notMem_empty w hw

def source : Registration arena (type_of% @full_fixed_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@full_fixed_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨⟨1,0⟩, ∅, {zeroWord}, Finset.empty_ne_singleton zeroWord⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_fixed_iff) (Realization sig) Unit Unit where
  unitName := .str ``full_fixed_iff "audit"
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
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullSample

namespace FullFixedBudget

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q n m : ℕ),
    (∃ S : Finset (Word q n), S.card ≤ m ∧ Function.Injective (fullTable S)) ↔
      (if q = 0 ∨ n = 0 then 0 else (q+1)^(n-1)) ≤ R.readout () () m

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hf := (fixed_full_budget 1 1 1).mpr (by decide)
  have h := (H 1 1 1).mp hf
  exact (by decide : ¬ 1 ≤ 0) h

def source : Registration arena (type_of% @fixed_full_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_full_budget, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_full_budget) (Realization sig) Unit Unit where
  unitName := .str ``fixed_full_budget "audit"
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
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullFixedBudget

namespace DepthSample

private abbrev sig := signature (Σ _ : ℕ, ℕ) (fun p => Finset (Word p.1 (p.2+1))) (fun p => Finset (Word p.1 (p.2+1)))

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {q n : ℕ} (S : Finset (Word q (n+1))),
    Function.Injective (depthTable S) ↔ AtMostOneMissing (R.readout () ⟨q,n⟩ S)

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hc : AtMostOneMissing (Finset.univ : Finset (Word 1 1)) :=
    fun x _ _ hx _ => (hx (Finset.mem_univ x)).elim
  have hi := (depth_fixed_iff (q := 1) (n := 0) Finset.univ).mpr hc
  have h := (H (q := 1) (n := 0) Finset.univ).mp hi
  exact word_ne (h zeroWord oneWord (funext fun i => Fin.elim0 i)
    (Finset.notMem_empty _) (Finset.notMem_empty _))

def source : Registration arena (type_of% @depth_fixed_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@depth_fixed_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨⟨1,0⟩, ∅, {zeroWord}, Finset.empty_ne_singleton zeroWord⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depth_fixed_iff) (Realization sig) Unit Unit where
  unitName := .str ``depth_fixed_iff "audit"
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
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DepthSample

namespace DepthFixedBudget

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q n m : ℕ),
    (∃ S : Finset (Word q n), S.card ≤ m ∧ Function.Injective (depthTable S)) ↔
      (if n = 0 then 0 else q * (q+1)^(n-1)) ≤ R.readout () () m

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hf := (fixed_depth_budget 1 1 1).mpr (by decide)
  have h := (H 1 1 1).mp hf
  exact (by decide : ¬ 1 ≤ 0) h

def source : Registration arena (type_of% @fixed_depth_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_depth_budget, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_depth_budget) (Realization sig) Unit Unit where
  unitName := .str ``fixed_depth_budget "audit"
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
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DepthFixedBudget

namespace AdaptiveDepthBudget

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (q n b : ℕ),
    (∃ P : DepthProtocol q n, (∀ x, (depthRun P x).length ≤ b) ∧
      Function.Injective (depthRun P)) ↔ q*n ≤ R.readout () () b

private theorem bad : ¬ arena.Law rejected := by
  intro H
  have hf := (depth_adaptive_budget 1 1 1).mpr (by decide)
  have h := (H 1 1 1).mp hf
  exact (by decide : ¬ 1 ≤ 0) h

def source : Registration arena (type_of% @depth_adaptive_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@depth_adaptive_budget, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depth_adaptive_budget) (Realization sig) Unit Unit where
  unitName := .str ``depth_adaptive_budget "audit"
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
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdaptiveDepthBudget

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
