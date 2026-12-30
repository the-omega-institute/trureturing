import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts
import Mathlib.Combinatorics.Matroid.Constructions

/-! Source audits for contraction counts and balanced pairwise negative correlation. -/

namespace Reg.D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section

abbrev sig : Signature :=
  signature (Type u) (fun α => Matroid α) (fun α => Set α → ℕ)

def actual : Realization sig.{u} :=
  realize sig (fun _ _ M => containingCount M) (fun e => nomatch e)

def rejectedZero : Realization sig.{u} :=
  realize sig (fun _ _ _ _ => 0) (fun e => nomatch e)

def rejectedOne : Realization sig.{u} :=
  realize sig (fun _ _ _ _ => 1) (fun e => nomatch e)

private theorem basisCount_loopyOn {α : Type u} (E : Set α) :
    basisCount (Matroid.loopyOn E) = 1 := by
  have bases : {B : Set α | (Matroid.loopyOn E).IsBase B} = {∅} := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Matroid.loopyOn_isBase_iff]
  rw [basisCount, bases, Set.ncard_singleton]

private theorem containingCount_loopyOn_empty {α : Type u} (E : Set α) :
    containingCount (Matroid.loopyOn E) ∅ = 1 := by
  have bases : {B : Set α | (Matroid.loopyOn E).IsBase B ∧ ∅ ⊆ B} = {∅} := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Matroid.loopyOn_isBase_iff,
      Set.empty_subset, and_true]
  rw [containingCount, bases, Set.ncard_singleton]

private theorem containingCount_loopyOn_of_nonempty {α : Type u}
    (E S : Set α) (nonempty : S.Nonempty) :
    containingCount (Matroid.loopyOn E) S = 0 := by
  obtain ⟨x, hx⟩ := nonempty
  have bases : {B : Set α | (Matroid.loopyOn E).IsBase B ∧ S ⊆ B} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro B hB
    have member := hB.2 hx
    have empty : B = ∅ := Matroid.loopyOn_isBase_iff.mp hB.1
    simpa only [empty, Set.mem_empty_iff_false] using member
  rw [containingCount, bases, Set.ncard_empty]

private theorem containingCount_freeOn_ground {α : Type u} (E : Set α) :
    containingCount (Matroid.freeOn E) E = 1 := by
  have bases : {B : Set α | (Matroid.freeOn E).IsBase B ∧ E ⊆ B} = {E} := by
    ext B
    change ((Matroid.freeOn E).IsBase B ∧ E ⊆ B) ↔ B = E
    constructor
    · intro h
      exact Matroid.freeOn_isBase_iff.mp h.1
    · intro h
      subst B
      exact ⟨Matroid.freeOn_isBase_iff.mpr rfl, Set.Subset.rfl⟩
  rw [containingCount, bases, Set.ncard_singleton]

private theorem actual_dependence : ObservationalDependence sig.{u} actual := by
  intro role
  let α := ULift.{u} Unit
  let x : α := ULift.up ()
  refine ⟨α, Matroid.loopyOn {x}, Matroid.freeOn {x}, ?_⟩
  intro equal
  have atSingleton := congrFun equal ({x} : Set α)
  change containingCount (Matroid.loopyOn {x}) {x} =
    containingCount (Matroid.freeOn {x}) {x} at atSingleton
  rw [containingCount_loopyOn_of_nonempty _ _ (Set.singleton_nonempty x),
    containingCount_freeOn_ground] at atSingleton
  exact Nat.zero_ne_one atSingleton

namespace Contraction

def law (R : Realization sig.{u}) : Prop :=
  ∀ {α : Type u} (M : Matroid α) {S : Set α} (_hS : M.Indep S),
    R.readout () α M S = basisCount (M.contract S)

abbrev arena : Arena := ⟨sig, law.{u}⟩

private theorem rejected_law : ¬ law.{u} rejectedZero := by
  intro h
  have atEmpty := h (Matroid.loopyOn (∅ : Set (ULift.{u} Unit)))
    (S := ∅) (Matroid.empty_indep _)
  change (0 : ℕ) = basisCount ((Matroid.loopyOn (∅ : Set (ULift.{u} Unit))).contract ∅)
    at atEmpty
  rw [Matroid.contract_empty, basisCount_loopyOn] at atEmpty
  exact Nat.zero_ne_one atEmpty

def source : Registration arena.{u} (type_of% (@containing_count_eq_contraction.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@containing_count_eq_contraction, rejectedZero, rejected_law⟩
  sensitivity := sensitivity law actual rejectedZero rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
    (@containing_count_eq_contraction.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts.containing_count_eq_contraction.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts.Contraction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Contraction

namespace Correlation

def law (R : Realization sig.{u}) : Prop :=
  ∀ {α : Type u} (M : Matroid α) (_hM : Balanced M)
    (e : α) (_he : e ∈ M.E) (f : α) (_hf : f ∈ M.E) (_hef : e ≠ f),
    R.readout () α M {e, f} * containingCount M ∅ ≤
      containingCount M {e} * containingCount M {f}

abbrev arena : Arena := ⟨sig, law.{u}⟩

private theorem balanced_loopyOn {α : Type u} (E : Set α) :
    Balanced (Matroid.loopyOn E) := by
  intro N minor e _he f _hf _hef independent
  have inOriginal : (Matroid.loopyOn E).Indep {e, f} := independent.of_isMinor minor
  have empty : ({e, f} : Set α) = ∅ := Matroid.loopyOn_indep_iff.mp inOriginal
  have member : e ∈ ({e, f} : Set α) := by simp
  rw [empty] at member
  exact member.elim

private theorem rejected_law : ¬ law.{u} rejectedOne := by
  intro h
  let α := ULift.{u} Bool
  let E : Set α := Set.univ
  let e : α := ULift.up false
  let f : α := ULift.up true
  have different : e ≠ f := by
    intro equal
    have : (false : Bool) = true := congrArg ULift.down equal
    exact Bool.false_ne_true this
  have atLoops := h (Matroid.loopyOn E) (balanced_loopyOn E)
    e (by simp only [Matroid.loopyOn_ground, Set.mem_univ])
    f (by simp only [Matroid.loopyOn_ground, Set.mem_univ]) different
  change (1 : ℕ) * containingCount (Matroid.loopyOn E) ∅ ≤
    containingCount (Matroid.loopyOn E) {e} *
      containingCount (Matroid.loopyOn E) {f} at atLoops
  rw [containingCount_loopyOn_empty,
    containingCount_loopyOn_of_nonempty E {e} (Set.singleton_nonempty e),
    containingCount_loopyOn_of_nonempty E {f} (Set.singleton_nonempty f)] at atLoops
  exact (by decide : ¬ ((1 : ℕ) ≤ 0)) (by simpa only [mul_one, zero_mul] using atLoops)

def source : Registration arena.{u}
    (type_of% (@balanced_pairwise_negative_correlation.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@balanced_pairwise_negative_correlation, rejectedOne, rejected_law⟩
  sensitivity := sensitivity law actual rejectedOne rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
    (@balanced_pairwise_negative_correlation.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts.balanced_pairwise_negative_correlation.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts.Correlation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Correlation

#print axioms Contraction.source
#print axioms Contraction.registration
#print axioms Correlation.source
#print axioms Correlation.registration

end
end Reg.D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts
