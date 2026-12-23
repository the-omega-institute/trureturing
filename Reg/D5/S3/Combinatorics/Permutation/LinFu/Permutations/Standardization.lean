import Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance
import Mathlib.Util.TermReduce
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu

noncomputable section


open _root_.Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Avoidance (avoidanceDecision)

-- Elaborate the existing subtype value projection to its kernel projection.
private def wordValues {s : Finset Nat} (w : OnLabels s) : List Nat :=
  delta% w.val

private def labels : Finset Nat := {2, 4}

private theorem twoMem : 2 ∈ labels := by simp [labels]
private theorem fourMem : 4 ∈ labels := by simp [labels]
private theorem labelsCard : labels.card = 2 := by simp [labels]
private theorem noZero : 0 ∉ labels := by simp [labels]

private theorem rankTwo : rank labels 2 = 1 := by
  have hlt := (rank_lt twoMem fourMem).mpr (by decide)
  have hlo := rank_bounds twoMem
  have hhi := rank_bounds fourMem
  have hcard := labelsCard
  omega

private theorem rankFour : rank labels 4 = 2 := by
  have hlt := (rank_lt twoMem fourMem).mpr (by decide)
  have hlo := rank_bounds twoMem
  have hhi := rank_bounds fourMem
  have hcard := labelsCard
  omega

private theorem labelOne : label labels 1 = 2 := rankTwo ▸ label_rank twoMem
private theorem labelTwo : label labels 2 = 4 := rankFour ▸ label_rank fourMem

private def increasing : OnLabels labels :=
  ⟨[2, 4], (List.perm_ext_iff_of_nodup (by decide) (Finset.sort_nodup ..)).mpr (by simp [labels])⟩

private def decreasing : OnLabels labels :=
  ⟨[4, 2], (List.Perm.swap 2 4 []).trans increasing.property⟩

private theorem wordsDiffer : increasing ≠ decreasing := by
  intro h
  have he : ([2, 4] : List Nat) = [4, 2] := congrArg Subtype.val h
  contradiction

private theorem avoidsEmpty : Avoid2314 [] := by
  intro i j k hij hjk hk
  simp at hk

private theorem avoidsIncreasing : Avoid2314 increasing.val := by
  intro i j k hij hjk hk
  change k < 2 at hk
  omega

private theorem forbiddenOccurrence : ¬ Avoid2314 [2, 3, 1, 4] := by
  intro h
  exact h 0 2 3 (by decide) (by decide) (by decide) (by decide)

private abbrev alphabetMembersSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => Nat) (fun _ => List Nat)

private def alphabetMembersActual : Realization alphabetMembersSignature :=
  realize alphabetMembersSignature (fun _ _ n => alphabet n) (fun e => nomatch e)

private def alphabetMembersRejected : Realization alphabetMembersSignature :=
  realize alphabetMembersSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev alphabetMembersArena : Arena where
  signature := alphabetMembersSignature
  Law r := ∀ {n x : Nat}, x ∈ r.readout () () n ↔ 0 < x ∧ x ≤ n

private theorem alphabetMembersRejects : ¬ alphabetMembersArena.Law alphabetMembersRejected := by
  intro h
  have he : 1 ∈ ([] : List Nat) := (h (n := 1) (x := 1)).mpr (by decide)
  simp at he

def alphabetMembersFamily : Registration alphabetMembersArena (type_of% @mem_alphabet) where
  actual := alphabetMembersActual
  bridge := Iff.rfl
  variation := ⟨@mem_alphabet, alphabetMembersRejected, alphabetMembersRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    alphabetMembersArena.Law alphabetMembersActual alphabetMembersRejected alphabetMembersRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), 0, 1, by decide⟩

private abbrev wordMembersSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun s => OnLabels s) (fun _ => List Nat)

private def wordMembersActual : Realization wordMembersSignature :=
  realize wordMembersSignature (fun _ _ w => wordValues w) (fun e => nomatch e)

private def wordMembersRejected : Realization wordMembersSignature :=
  realize wordMembersSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev wordMembersArena : Arena where
  signature := wordMembersSignature
  Law r := ∀ {s : Finset Nat} (w : OnLabels s) {x : Nat}, x ∈ r.readout () s w ↔ x ∈ s

private theorem wordMembersRejects : ¬ wordMembersArena.Law wordMembersRejected := by
  intro h
  have he : 2 ∈ ([] : List Nat) := (h increasing).mpr twoMem
  simp at he

def wordMembersFamily : Registration wordMembersArena (type_of% @onLabels_mem) where
  actual := wordMembersActual
  bridge := Iff.rfl
  variation := ⟨@onLabels_mem, wordMembersRejected, wordMembersRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    wordMembersArena.Law wordMembersActual wordMembersRejected wordMembersRejects
  dependence := by
    intro role
    cases role
    exact ⟨labels, increasing, decreasing, by decide⟩

private abbrev wordNodupSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun s => OnLabels s) (fun _ => List Nat)

private def wordNodupActual : Realization wordNodupSignature :=
  realize wordNodupSignature (fun _ _ w => wordValues w) (fun e => nomatch e)

private def wordNodupRejected : Realization wordNodupSignature :=
  realize wordNodupSignature (fun _ _ _ => [2, 2]) (fun e => nomatch e)

private abbrev wordNodupArena : Arena where
  signature := wordNodupSignature
  Law r := ∀ {s : Finset Nat} (w : OnLabels s), (r.readout () s w).Nodup

private theorem wordNodupRejects : ¬ wordNodupArena.Law wordNodupRejected := by
  intro h
  have he : ([2, 2] : List Nat).Nodup := h increasing
  simp at he

def wordNodupFamily : Registration wordNodupArena (type_of% @onLabels_nodup) where
  actual := wordNodupActual
  bridge := Iff.rfl
  variation := ⟨@onLabels_nodup, wordNodupRejected, wordNodupRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    wordNodupArena.Law wordNodupActual wordNodupRejected wordNodupRejects
  dependence := by
    intro role
    cases role
    exact ⟨labels, increasing, decreasing, by decide⟩

private abbrev wordFinsetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun s => OnLabels s) (fun _ => List Nat)

private def wordFinsetActual : Realization wordFinsetSignature :=
  realize wordFinsetSignature (fun _ _ w => wordValues w) (fun e => nomatch e)

private def wordFinsetRejected : Realization wordFinsetSignature :=
  realize wordFinsetSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev wordFinsetArena : Arena where
  signature := wordFinsetSignature
  Law r := ∀ {s : Finset Nat} (w : OnLabels s), (r.readout () s w).toFinset = s

private theorem wordFinsetRejects : ¬ wordFinsetArena.Law wordFinsetRejected := by
  intro h
  have he : ([] : List Nat).toFinset = labels := h increasing
  have hm := he.symm ▸ twoMem
  simp at hm

def wordFinsetFamily : Registration wordFinsetArena (type_of% @onLabels_toFinset) where
  actual := wordFinsetActual
  bridge := Iff.rfl
  variation := ⟨@onLabels_toFinset, wordFinsetRejected, wordFinsetRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    wordFinsetArena.Law wordFinsetActual wordFinsetRejected wordFinsetRejects
  dependence := by
    intro role
    cases role
    exact ⟨labels, increasing, decreasing, by decide⟩

private abbrev boundedRankSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun _ => Nat) (fun _ => Nat)

private def boundedRankActual : Realization boundedRankSignature :=
  realize boundedRankSignature (fun _ s x => rank s x) (fun e => nomatch e)

private def boundedRankRejected : Realization boundedRankSignature :=
  realize boundedRankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev boundedRankArena : Arena where
  signature := boundedRankSignature
  Law r := ∀ {s : Finset Nat} {x : Nat}, x ∈ s →
          0 < r.readout () s x ∧ rank s x ≤ s.card

private theorem boundedRankRejects : ¬ boundedRankArena.Law boundedRankRejected := by
  intro h
  have he : 0 < 0 := (h twoMem).1
  omega

def boundedRankFamily : Registration boundedRankArena (type_of% @rank_bounds) where
  actual := boundedRankActual
  bridge := Iff.rfl
  variation := ⟨@rank_bounds, boundedRankRejected, boundedRankRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    boundedRankArena.Law boundedRankActual boundedRankRejected boundedRankRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, 2, 4, ?_⟩
    change rank labels 2 ≠ rank labels 4
    rw [rankTwo, rankFour]
    decide

private abbrev labelMemberSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun _ => Nat) (fun _ => Nat)

private def labelMemberActual : Realization labelMemberSignature :=
  realize labelMemberSignature (fun _ s r => label s r) (fun e => nomatch e)

private def labelMemberRejected : Realization labelMemberSignature :=
  realize labelMemberSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev labelMemberArena : Arena where
  signature := labelMemberSignature
  Law r := ∀ {s : Finset Nat} {i : Nat}, 0 < i ∧ i ≤ s.card → r.readout () s i ∈ s

private theorem labelMemberRejects : ¬ labelMemberArena.Law labelMemberRejected := by
  intro h
  exact noZero (h (s := labels) (i := 1) (by rw [labelsCard]; decide))

def labelMemberFamily : Registration labelMemberArena (type_of% @label_mem) where
  actual := labelMemberActual
  bridge := Iff.rfl
  variation := ⟨@label_mem, labelMemberRejected, labelMemberRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelMemberArena.Law labelMemberActual labelMemberRejected labelMemberRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, 1, 2, ?_⟩
    change label labels 1 ≠ label labels 2
    rw [labelOne, labelTwo]
    decide

private abbrev recoverLabelSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun _ => Nat) (fun _ => Nat)

private def recoverLabelActual : Realization recoverLabelSignature :=
  realize recoverLabelSignature (fun _ s x => label s (rank s x)) (fun e => nomatch e)

private def recoverLabelRejected : Realization recoverLabelSignature :=
  realize recoverLabelSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev recoverLabelArena : Arena where
  signature := recoverLabelSignature
  Law r := ∀ {s : Finset Nat} {x : Nat}, x ∈ s → r.readout () s x = x

private theorem recoverLabelRejects : ¬ recoverLabelArena.Law recoverLabelRejected := by
  intro h
  have he : 0 = 2 := h twoMem
  cases he

def recoverLabelFamily : Registration recoverLabelArena (type_of% @label_rank) where
  actual := recoverLabelActual
  bridge := Iff.rfl
  variation := ⟨@label_rank, recoverLabelRejected, recoverLabelRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    recoverLabelArena.Law recoverLabelActual recoverLabelRejected recoverLabelRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, 2, 4, ?_⟩
    change label labels (rank labels 2) ≠ label labels (rank labels 4)
    rw [label_rank twoMem, label_rank fourMem]
    decide

private abbrev recoverRankSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun _ => Nat) (fun _ => Nat)

private def recoverRankActual : Realization recoverRankSignature :=
  realize recoverRankSignature (fun _ s i => rank s (label s i)) (fun e => nomatch e)

private def recoverRankRejected : Realization recoverRankSignature :=
  realize recoverRankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev recoverRankArena : Arena where
  signature := recoverRankSignature
  Law r := ∀ {s : Finset Nat} {i : Nat}, 0 < i ∧ i ≤ s.card → r.readout () s i = i

private theorem recoverRankRejects : ¬ recoverRankArena.Law recoverRankRejected := by
  intro h
  have he : 0 = 1 := h (s := labels) (i := 1) (by rw [labelsCard]; decide)
  cases he

def recoverRankFamily : Registration recoverRankArena (type_of% @rank_label) where
  actual := recoverRankActual
  bridge := Iff.rfl
  variation := ⟨@rank_label, recoverRankRejected, recoverRankRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    recoverRankArena.Law recoverRankActual recoverRankRejected recoverRankRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, 1, 2, ?_⟩
    change rank labels (label labels 1) ≠ rank labels (label labels 2)
    rw [rank_label (show 0 < 1 ∧ 1 ≤ labels.card by rw [labelsCard]; decide),
      rank_label (show 0 < 2 ∧ 2 ≤ labels.card by rw [labelsCard]; decide)]
    decide

private abbrev rankOrderSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun _ => Nat) (fun _ => Nat)

private def rankOrderActual : Realization rankOrderSignature :=
  realize rankOrderSignature (fun _ s x => rank s x) (fun e => nomatch e)

private def rankOrderRejected : Realization rankOrderSignature :=
  realize rankOrderSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev rankOrderArena : Arena where
  signature := rankOrderSignature
  Law r := ∀ {s : Finset Nat} {x y : Nat}, x ∈ s → y ∈ s →
          (r.readout () s x < rank s y ↔ x < y)

private theorem rankOrderRejects : ¬ rankOrderArena.Law rankOrderRejected := by
  intro h
  exact (Nat.lt_irrefl 2) ((h twoMem twoMem).mp (rank_bounds twoMem).1)

def rankOrderFamily : Registration rankOrderArena (type_of% @rank_lt) where
  actual := rankOrderActual
  bridge := Iff.rfl
  variation := ⟨@rank_lt, rankOrderRejected, rankOrderRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    rankOrderArena.Law rankOrderActual rankOrderRejected rankOrderRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, 2, 4, ?_⟩
    change rank labels 2 ≠ rank labels 4
    rw [rankTwo, rankFour]
    decide

private abbrev labelOrderSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun _ => Nat) (fun _ => Nat)

private def labelOrderActual : Realization labelOrderSignature :=
  realize labelOrderSignature (fun _ s i => label s i) (fun e => nomatch e)

private def labelOrderRejected : Realization labelOrderSignature :=
  realize labelOrderSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev labelOrderArena : Arena where
  signature := labelOrderSignature
  Law r := ∀ {s : Finset Nat} {i j : Nat}, (0 < i ∧ i ≤ s.card) → (0 < j ∧ j ≤ s.card) →
          (r.readout () s i < label s j ↔ i < j)

private theorem labelOrderRejects : ¬ labelOrderArena.Law labelOrderRejected := by
  intro h
  have hb : 0 < 1 ∧ 1 ≤ labels.card := by rw [labelsCard]; decide
  have hl : 0 < label labels 1 := by rw [labelOne]; decide
  exact (Nat.lt_irrefl 1) ((h hb hb).mp hl)

def labelOrderFamily : Registration labelOrderArena (type_of% @label_lt) where
  actual := labelOrderActual
  bridge := Iff.rfl
  variation := ⟨@label_lt, labelOrderRejected, labelOrderRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    labelOrderArena.Law labelOrderActual labelOrderRejected labelOrderRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, 1, 2, ?_⟩
    change label labels 1 ≠ label labels 2
    rw [labelOne, labelTwo]
    decide

private abbrev restoreRankedSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun s => OnLabels s) (fun s => OnLabels s)

private def restoreRankedActual : Realization restoreRankedSignature :=
  realize restoreRankedSignature (fun _ s w => restore s (standardize w)) (fun e => nomatch e)

private def restoreRankedRejected : Realization restoreRankedSignature :=
  realize restoreRankedSignature (fun _ s _ => ⟨s.sort, List.Perm.refl _⟩) (fun e => nomatch e)

private abbrev restoreRankedArena : Arena where
  signature := restoreRankedSignature
  Law r := ∀ {s : Finset Nat} (w : OnLabels s), r.readout () s w = w

private theorem restoreRankedRejects : ¬ restoreRankedArena.Law restoreRankedRejected := by
  intro h
  exact wordsDiffer ((h increasing).symm.trans (h decreasing))

def restoreRankedFamily : Registration restoreRankedArena (type_of% @restore_standardize) where
  actual := restoreRankedActual
  bridge := Iff.rfl
  variation := ⟨@restore_standardize, restoreRankedRejected, restoreRankedRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    restoreRankedArena.Law restoreRankedActual restoreRankedRejected restoreRankedRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, increasing, decreasing, ?_⟩
    change restore labels (standardize increasing) ≠ restore labels (standardize decreasing)
    simpa only [restore_standardize] using wordsDiffer

private abbrev rankRestoredSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset Nat)
    (fun s => Standard s.card) (fun s => Standard s.card)

private def rankRestoredActual : Realization rankRestoredSignature :=
  realize rankRestoredSignature (fun _ s w => standardize (restore s w)) (fun e => nomatch e)

private def rankRestoredRejected : Realization rankRestoredSignature :=
  realize rankRestoredSignature (fun _ s _ => ⟨alphabet s.card, List.Perm.refl _⟩) (fun e => nomatch e)

private abbrev rankRestoredArena : Arena where
  signature := rankRestoredSignature
  Law r := ∀ (s : Finset Nat) (w : Standard s.card), r.readout () s w = w

private theorem rankRestoredRejects : ¬ rankRestoredArena.Law rankRestoredRejected := by
  intro h
  apply wordsDiffer
  have he := (h labels (standardize increasing)).symm.trans (h labels (standardize decreasing))
  simpa only [restore_standardize] using congrArg (restore labels) he

def rankRestoredFamily : Registration rankRestoredArena (type_of% @standardize_restore) where
  actual := rankRestoredActual
  bridge := Iff.rfl
  variation := ⟨@standardize_restore, rankRestoredRejected, rankRestoredRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    rankRestoredArena.Law rankRestoredActual rankRestoredRejected rankRestoredRejects
  dependence := by
    intro role
    cases role
    refine ⟨labels, standardize increasing, standardize decreasing, ?_⟩
    change standardize (restore labels (standardize increasing)) ≠
      standardize (restore labels (standardize decreasing))
    rw [standardize_restore, standardize_restore]
    intro h
    exact wordsDiffer (by simpa only [restore_standardize] using congrArg (restore labels) h)

private abbrev rankedAvoidanceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Bool)

private def rankedAvoidanceActual : Realization rankedAvoidanceSignature :=
  realize rankedAvoidanceSignature (fun _ _ w => @decide (Avoid2314 w) (avoidanceDecision w)) (fun e => nomatch e)

private def rankedAvoidanceRejected : Realization rankedAvoidanceSignature :=
  realize rankedAvoidanceSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev rankedAvoidanceArena : Arena where
  signature := rankedAvoidanceSignature
  Law r := ∀ {s : Finset Nat} (w : OnLabels s),
          (r.readout () () (standardize w).val = true ↔ Avoid2314 (wordValues w))

private theorem rankedAvoidanceRejects : ¬ rankedAvoidanceArena.Law rankedAvoidanceRejected := by
  intro h
  have he : false = true := (h increasing).mpr avoidsIncreasing
  cases he

private theorem rankedAvoidanceBridge :
    (type_of% @avoid_standardize_iff) ↔ rankedAvoidanceArena.Law rankedAvoidanceActual := by
  simp only [rankedAvoidanceActual, realize, decide_eq_true_eq]
  rfl

def rankedAvoidanceFamily : Registration rankedAvoidanceArena (type_of% @avoid_standardize_iff) where
  actual := rankedAvoidanceActual
  bridge := rankedAvoidanceBridge
  variation := ⟨rankedAvoidanceBridge.mp (@avoid_standardize_iff), rankedAvoidanceRejected, rankedAvoidanceRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    rankedAvoidanceArena.Law rankedAvoidanceActual rankedAvoidanceRejected rankedAvoidanceRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), [], [2, 3, 1, 4], ?_⟩
    change @decide (Avoid2314 []) (avoidanceDecision _) ≠
      @decide (Avoid2314 [2, 3, 1, 4]) (avoidanceDecision _)
    simp [avoidsEmpty, forbiddenOccurrence]

def alphabetMembersRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@mem_alphabet) (Realization alphabetMembersSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.mem_alphabet.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.alphabetMembersFamily
  realizationSource := none
  generated := false
  arena := .source ⟨alphabetMembersArena⟩
  objectArena := .source ⟨alphabetMembersArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source alphabetMembersArena ⟨alphabetMembersFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize alphabetMembersSignature (fun _ _ n => alphabet n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def wordMembersRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@onLabels_mem) (Realization wordMembersSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.onLabels_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.wordMembersFamily
  realizationSource := none
  generated := false
  arena := .source ⟨wordMembersArena⟩
  objectArena := .source ⟨wordMembersArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordMembersArena ⟨wordMembersFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordMembersSignature (fun _ _ w => wordValues w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def wordNodupRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@onLabels_nodup) (Realization wordNodupSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.onLabels_nodup.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.wordNodupFamily
  realizationSource := none
  generated := false
  arena := .source ⟨wordNodupArena⟩
  objectArena := .source ⟨wordNodupArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordNodupArena ⟨wordNodupFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordNodupSignature (fun _ _ w => wordValues w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def wordFinsetRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@onLabels_toFinset) (Realization wordFinsetSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.onLabels_toFinset.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.wordFinsetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨wordFinsetArena⟩
  objectArena := .source ⟨wordFinsetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordFinsetArena ⟨wordFinsetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordFinsetSignature (fun _ _ w => wordValues w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundedRankRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@rank_bounds) (Realization boundedRankSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.rank_bounds.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.boundedRankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundedRankArena⟩
  objectArena := .source ⟨boundedRankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundedRankArena ⟨boundedRankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundedRankSignature (fun _ s x => rank s x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def labelMemberRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@label_mem) (Realization labelMemberSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.label_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.labelMemberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelMemberArena⟩
  objectArena := .source ⟨labelMemberArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelMemberArena ⟨labelMemberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelMemberSignature (fun _ s r => label s r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def recoverLabelRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@label_rank) (Realization recoverLabelSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.label_rank.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.recoverLabelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recoverLabelArena⟩
  objectArena := .source ⟨recoverLabelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recoverLabelArena ⟨recoverLabelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recoverLabelSignature (fun _ s x => label s (rank s x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def recoverRankRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@rank_label) (Realization recoverRankSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.rank_label.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.recoverRankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨recoverRankArena⟩
  objectArena := .source ⟨recoverRankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recoverRankArena ⟨recoverRankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recoverRankSignature (fun _ s i => rank s (label s i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankOrderRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@rank_lt) (Realization rankOrderSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.rank_lt.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.rankOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankOrderArena⟩
  objectArena := .source ⟨rankOrderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankOrderArena ⟨rankOrderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankOrderSignature (fun _ s x => rank s x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def labelOrderRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@label_lt) (Realization labelOrderSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.label_lt.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.labelOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelOrderArena⟩
  objectArena := .source ⟨labelOrderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelOrderArena ⟨labelOrderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize labelOrderSignature (fun _ s i => label s i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def restoreRankedRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@restore_standardize) (Realization restoreRankedSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.restore_standardize.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.restoreRankedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨restoreRankedArena⟩
  objectArena := .source ⟨restoreRankedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source restoreRankedArena ⟨restoreRankedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize restoreRankedSignature (fun _ s w => restore s (standardize w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankRestoredRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@standardize_restore) (Realization rankRestoredSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.standardize_restore.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.rankRestoredFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankRestoredArena⟩
  objectArena := .source ⟨rankRestoredArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankRestoredArena ⟨rankRestoredFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankRestoredSignature (fun _ s w => standardize (restore s w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankedAvoidanceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@avoid_standardize_iff) (Realization rankedAvoidanceSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.avoid_standardize_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization.rankedAvoidanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankedAvoidanceArena⟩
  objectArena := .source ⟨rankedAvoidanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankedAvoidanceArena ⟨rankedAvoidanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankedAvoidanceSignature (fun _ _ w => @decide (Avoid2314 w) (avoidanceDecision w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Permutations.Standardization
