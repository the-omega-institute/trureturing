import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit
import Reg.Support.DependentFamily

/-! Source-bound audits of the deficits of weights with nonnegative flip values.

The audited observations are: the weight of the empty set, as a function of the weights, in the
pair inequality; the symmetric difference of the members of a family, as a function of the
family, at the empty family, and the right side of its recursion, as a function of the new
member; the code span, as a function of the family, in the description of its members and in the
four statements that make it the least linear code containing the family; the total deficit, as
a function of the family, in the two bounds; and the weight of a member of the code span, as a
function of the member. Each rejected law replaces the observation by a constant and fails on
zero or one cell. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace symmDiff Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- Weights on the sets of cells, with the number of cells as parameter. -/
abbrev weightsSignature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Families of sets of cells with a family of sets as value. -/
abbrev familySignature : Signature where
  Params := ℕ
  State N := Finset (Finset (Fin N))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ N := Finset (Finset (Fin N))
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Families of sets of cells with a real value; the parameters are the number of cells and the
weights. -/
abbrev totalSignature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State p := Finset (Finset (Fin p.1))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- For zero cells and weight one on the empty set all flip values are nonnegative. -/
private theorem flip_one (A : Finset (Fin 0)) :
    0 ≤ mixture (fun _ : Finset (Fin 0) => (1 : ℝ)) 1 (signFlip A) := by
  rw [mixture_one_flip, Fintype.sum_subsingleton _ ∅]
  simp

/-- The code span of the empty family contains only the empty set. -/
private theorem eq_empty_of_mem {N : ℕ} {g : Finset (Fin N)} (h : g ∈ codeSpan ∅) : g = ∅ := by
  obtain ⟨G, hG, rfl⟩ := mem_codeSpan.mp h
  rw [Finset.subset_empty.mp hG, symmDiffSum_empty]

/-- The code span of a family depends on the family. -/
private theorem codeSpan_ne : codeSpan ({{0}} : Finset (Finset (Fin 1))) ≠ codeSpan ∅ := by
  intro h
  have h0 : ({0} : Finset (Fin 1)) ∈ codeSpan ∅ :=
    h ▸ subset_codeSpan _ (Finset.mem_singleton_self _)
  exact absurd (eq_empty_of_mem h0) (by decide)

/-! The weight of the empty set in the pair inequality, as a function of the weights. -/
namespace Pair

abbrev signature : Signature := weightsSignature

def actual : Realization signature :=
  realize signature (fun _ _ c => c ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ S T : Finset (Fin N), c S + c T ≤ r.readout () N c + c (S ∆ T)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h flip_one ∅ ∅
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  change (1 : ℝ) ≠ 0
  norm_num

def source_registration : Registration arena (type_of% @add_le_empty_add_symmDiff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@add_le_empty_add_symmDiff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Pair

def add_le_empty_add_symmDiff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@add_le_empty_add_symmDiff) (Realization Pair.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.add_le_empty_add_symmDiff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.Pair.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨Pair.arena⟩, objectArena := .source ⟨Pair.arena⟩
  realization := .source Pair.arena ⟨Pair.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize Pair.signature (fun _ _ c => c ∅) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The symmetric difference of the members, as a function of the family, at the empty family. -/
namespace SumEmpty

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Finset (Fin N))
  Role := Unit
  Output _ N := Finset (Fin N)
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ G => symmDiffSum G) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => Finset.univ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, r.readout () N ∅ = ∅

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (Finset.univ : Finset (Fin 1)) = ∅ := h
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, {{0}}, ∅, ?_⟩
  change symmDiffSum (insert {0} ∅) ≠ symmDiffSum ∅
  rw [symmDiffSum_insert (Finset.notMem_empty _), symmDiffSum_empty]
  decide

def source_registration : Registration arena (type_of% @symmDiffSum_empty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@symmDiffSum_empty, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SumEmpty

def symmDiffSum_empty_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@symmDiffSum_empty) (Realization SumEmpty.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.symmDiffSum_empty_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SumEmpty.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SumEmpty.arena⟩, objectArena := .source ⟨SumEmpty.arena⟩
  realization := .source SumEmpty.arena ⟨SumEmpty.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SumEmpty.signature (fun _ _ G => symmDiffSum G) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The right side `S ∆ symmDiffSum G` for a new member `S`, as a function of `S`. -/
namespace SumInsert

abbrev signature : Signature where
  Params := Σ N : ℕ, Finset (Finset (Fin N))
  State p := Finset (Fin p.1)
  Role := Unit
  Output _ p := Finset (Fin p.1)
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p S => S ∆ symmDiffSum p.2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {G : Finset (Finset (Fin N))} {S : Finset (Fin N)}, S ∉ G →
    symmDiffSum (insert S G) = r.readout () ⟨N, G⟩ S

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 1) (Finset.notMem_empty {0})
  rw [symmDiffSum_insert (Finset.notMem_empty _), symmDiffSum_empty] at h0
  change ({0} : Finset (Fin 1)) ∆ ∅ = ∅ at h0
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, ∅⟩, {0}, ∅, ?_⟩
  change ({0} : Finset (Fin 1)) ∆ symmDiffSum ∅ ≠ ∅ ∆ symmDiffSum ∅
  rw [symmDiffSum_empty]
  decide

def source_registration : Registration arena (type_of% @symmDiffSum_insert) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@symmDiffSum_insert, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SumInsert

def symmDiffSum_insert_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@symmDiffSum_insert) (Realization SumInsert.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.symmDiffSum_insert_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SumInsert.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SumInsert.arena⟩, objectArena := .source ⟨SumInsert.arena⟩
  realization := .source SumInsert.arena ⟨SumInsert.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SumInsert.signature (fun _ p S => S ∆ symmDiffSum p.2) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The code span whose members are characterized, as a function of the family. -/
namespace SpanMembers

abbrev signature : Signature := familySignature

def actual : Realization signature :=
  realize signature (fun _ _ F => codeSpan F) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {F : Finset (Finset (Fin N))} {g : Finset (Fin N)},
    g ∈ r.readout () N F ↔ ∃ G ⊆ F, symmDiffSum G = g

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact Finset.notMem_empty _
    ((h (N := 0) (F := ∅) (g := ∅)).mpr (mem_codeSpan.mp (empty_mem_codeSpan ∅)))

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, {{0}}, ∅, codeSpan_ne⟩

def source_registration : Registration arena (type_of% @mem_codeSpan) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_codeSpan, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SpanMembers

def mem_codeSpan_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_codeSpan) (Realization SpanMembers.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.mem_codeSpan_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SpanMembers.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SpanMembers.arena⟩, objectArena := .source ⟨SpanMembers.arena⟩
  realization := .source SpanMembers.arena ⟨SpanMembers.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SpanMembers.signature (fun _ _ F => codeSpan F) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The code span containing the empty set, as a function of the family. -/
namespace SpanEmpty

abbrev signature : Signature := familySignature

def actual : Realization signature :=
  realize signature (fun _ _ F => codeSpan F) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (F : Finset (Finset (Fin N))), ∅ ∈ r.readout () N F

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact Finset.notMem_empty _ (h (N := 0) ∅)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, {{0}}, ∅, codeSpan_ne⟩

def source_registration : Registration arena (type_of% @empty_mem_codeSpan) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@empty_mem_codeSpan, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SpanEmpty

def empty_mem_codeSpan_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@empty_mem_codeSpan) (Realization SpanEmpty.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.empty_mem_codeSpan_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SpanEmpty.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SpanEmpty.arena⟩, objectArena := .source ⟨SpanEmpty.arena⟩
  realization := .source SpanEmpty.arena ⟨SpanEmpty.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SpanEmpty.signature (fun _ _ F => codeSpan F) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The code span containing the family, as a function of the family. -/
namespace SpanContains

abbrev signature : Signature := familySignature

def actual : Realization signature :=
  realize signature (fun _ _ F => codeSpan F) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (F : Finset (Finset (Fin N))), F ⊆ r.readout () N F

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact Finset.notMem_empty _ (h (N := 0) {∅} (Finset.mem_singleton_self ∅))

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, {{0}}, ∅, codeSpan_ne⟩

def source_registration : Registration arena (type_of% @subset_codeSpan) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@subset_codeSpan, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SpanContains

def subset_codeSpan_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@subset_codeSpan) (Realization SpanContains.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.subset_codeSpan_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SpanContains.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SpanContains.arena⟩, objectArena := .source ⟨SpanContains.arena⟩
  realization := .source SpanContains.arena ⟨SpanContains.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SpanContains.signature (fun _ _ F => codeSpan F) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The code span inside every linear code containing the family, as a function of the family. -/
namespace SpanLeast

abbrev signature : Signature := familySignature

def actual : Realization signature :=
  realize signature (fun _ _ F => codeSpan F) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => Finset.univ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {F K : Finset (Finset (Fin N))}, ∅ ∈ K → (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    F ⊆ K → r.readout () N F ⊆ K

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 1) (F := ∅) (K := {∅}) (by decide) (by decide) (by decide)
    (Finset.mem_univ {0})
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, {{0}}, ∅, codeSpan_ne⟩

def source_registration : Registration arena (type_of% @codeSpan_subset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@codeSpan_subset, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SpanLeast

def codeSpan_subset_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@codeSpan_subset) (Realization SpanLeast.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.codeSpan_subset_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SpanLeast.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SpanLeast.arena⟩, objectArena := .source ⟨SpanLeast.arena⟩
  realization := .source SpanLeast.arena ⟨SpanLeast.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SpanLeast.signature (fun _ _ F => codeSpan F) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The code span containing the symmetric differences of its members, as a function of the family. -/
namespace SpanClosed

abbrev signature : Signature := familySignature

def actual : Realization signature :=
  realize signature (fun _ _ F => codeSpan F) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (F : Finset (Finset (Fin N))),
    ∀ S ∈ codeSpan F, ∀ T ∈ codeSpan F, S ∆ T ∈ r.readout () N F

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact Finset.notMem_empty _
    (h (N := 0) ∅ ∅ (empty_mem_codeSpan ∅) ∅ (empty_mem_codeSpan ∅))

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, {{0}}, ∅, codeSpan_ne⟩

def source_registration : Registration arena (type_of% @symmDiff_mem_codeSpan) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@symmDiff_mem_codeSpan, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SpanClosed

def symmDiff_mem_codeSpan_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@symmDiff_mem_codeSpan) (Realization SpanClosed.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.symmDiff_mem_codeSpan_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SpanClosed.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SpanClosed.arena⟩, objectArena := .source ⟨SpanClosed.arena⟩
  realization := .source SpanClosed.arena ⟨SpanClosed.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SpanClosed.signature (fun _ _ F => codeSpan F) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The total deficit bounding the deficit of the symmetric difference, as a function of the family. -/
namespace SumDeficit

abbrev signature : Signature := totalSignature

def actual : Realization signature :=
  realize signature (fun _ p F => ∑ S ∈ F, (p.2 ∅ - p.2 S)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ G : Finset (Finset (Fin N)), c ∅ - c (symmDiffSum G) ≤ r.readout () ⟨N, c⟩ G

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h flip_one ∅
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = ∅ then 1 else 0⟩, ∅, {{0}}, ?_⟩
  change ∑ S ∈ (∅ : Finset (Finset (Fin 1))), ((if (∅ : Finset (Fin 1)) = ∅ then (1 : ℝ) else 0) -
    if S = ∅ then 1 else 0) ≠ ∑ S ∈ ({{0}} : Finset (Finset (Fin 1))),
      ((if (∅ : Finset (Fin 1)) = ∅ then (1 : ℝ) else 0) - if S = ∅ then 1 else 0)
  simp

def source_registration : Registration arena (type_of% @empty_sub_symmDiffSum_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@empty_sub_symmDiffSum_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SumDeficit

def empty_sub_symmDiffSum_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@empty_sub_symmDiffSum_le) (Realization SumDeficit.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.empty_sub_symmDiffSum_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SumDeficit.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SumDeficit.arena⟩, objectArena := .source ⟨SumDeficit.arena⟩
  realization := .source SumDeficit.arena ⟨SumDeficit.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SumDeficit.signature (fun _ p F => ∑ S ∈ F, (p.2 ∅ - p.2 S)) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The total deficit bounding the deficits in the code span, as a function of the family. -/
namespace SpanDeficit

abbrev signature : Signature := totalSignature

def actual : Realization signature :=
  realize signature (fun _ p F => ∑ S ∈ F, (p.2 ∅ - p.2 S)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ {F : Finset (Finset (Fin N))} {g : Finset (Fin N)}, g ∈ codeSpan F →
      c ∅ - c g ≤ r.readout () ⟨N, c⟩ F

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h flip_one (empty_mem_codeSpan ∅)
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = ∅ then 1 else 0⟩, ∅, {{0}}, ?_⟩
  change ∑ S ∈ (∅ : Finset (Finset (Fin 1))), ((if (∅ : Finset (Fin 1)) = ∅ then (1 : ℝ) else 0) -
    if S = ∅ then 1 else 0) ≠ ∑ S ∈ ({{0}} : Finset (Finset (Fin 1))),
      ((if (∅ : Finset (Fin 1)) = ∅ then (1 : ℝ) else 0) - if S = ∅ then 1 else 0)
  simp

def source_registration : Registration arena (type_of% @empty_sub_le_of_mem_codeSpan) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@empty_sub_le_of_mem_codeSpan, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SpanDeficit

def empty_sub_le_of_mem_codeSpan_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@empty_sub_le_of_mem_codeSpan) (Realization SpanDeficit.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.empty_sub_le_of_mem_codeSpan_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SpanDeficit.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SpanDeficit.arena⟩, objectArena := .source ⟨SpanDeficit.arena⟩
  realization := .source SpanDeficit.arena ⟨SpanDeficit.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SpanDeficit.signature (fun _ p F => ∑ S ∈ F, (p.2 ∅ - p.2 S)) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The positive weight of a member of the code span, as a function of the member. -/
namespace SpanPositive

abbrev signature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State p := Finset (Fin p.1)
  Role := Unit
  Output _ _ := ℝ
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p g => p.2 g) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ {F : Finset (Finset (Fin N))}, ∑ S ∈ F, (c ∅ - c S) < c ∅ → ∀ {g : Finset (Fin N)},
      g ∈ codeSpan F → 0 < r.readout () ⟨N, c⟩ g

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h flip_one (F := ∅) (by simp) (empty_mem_codeSpan ∅)
  exact lt_irrefl (0 : ℝ) h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = ∅ then 1 else 0⟩, ∅, {0}, ?_⟩
  change (if (∅ : Finset (Fin 1)) = ∅ then (1 : ℝ) else 0) ≠ if ({0} : Finset (Fin 1)) = ∅ then 1 else 0
  simp

def source_registration : Registration arena (type_of% @pos_of_mem_codeSpan) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pos_of_mem_codeSpan, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SpanPositive

def pos_of_mem_codeSpan_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pos_of_mem_codeSpan) (Realization SpanPositive.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.pos_of_mem_codeSpan_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit.SpanPositive.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SpanPositive.arena⟩, objectArena := .source ⟨SpanPositive.arena⟩
  realization := .source SpanPositive.arena ⟨SpanPositive.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SpanPositive.signature (fun _ p g => p.2 g) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit, definition := none, coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit
