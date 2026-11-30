import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
import Mathlib.Algebra.Group.PUnit

/-! Source-bound registrations for difference weights and their fixed-size spectrum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights

open _root_.D5.S3.Combinatorics.AdditiveTripleSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support.UniverseSingleReadout (sensitivity)

noncomputable section
open scoped BigOperators
universe u v

namespace Incidence

private abbrev Parameters := Σ G : Type u, Σ _ : AddGroup G, Σ _ : DecidableEq G, Finset G

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => Finset p.1) (fun _ => ℕ)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => @tripleCount p.1 p.2.1 p.2.2.1 p.2.2.2 x) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {G : Type u} [g : AddGroup G] [e : DecidableEq G] (A B : Finset G),
    R.readout () ⟨G, g, e, A⟩ B = ∑ a ∈ A, differenceWeight B a

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (G := PUnit.{u + 1}) ∅ ∅
  simp [rejected, realize] at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let a : PUnit.{u + 1} := PUnit.unit
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance, {a}⟩, ∅, {a}, ?_⟩
  change tripleCount {a} ∅ ≠ tripleCount {a} {a}
  simp [tripleCount, a]

def family : Registration arena.{u} (type_of% @tripleCount_eq_sum_differenceWeight.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tripleCount_eq_sum_differenceWeight.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@tripleCount_eq_sum_differenceWeight.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.tripleCount_eq_sum_differenceWeight.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights.Incidence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => @tripleCount p.1 p.2.1 p.2.2.1 p.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Incidence

namespace Histogram

private abbrev Parameters := Σ α : Type u, Σ ι : Type v, Σ _ : DecidableEq ι, Σ _ : Finset α, α → ι

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u, v} (fun p => p.2.1) (fun _ => ℕ)

private def actual : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ p x => @fiberCard p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {α : Type u} {ι : Type v} [e : DecidableEq ι]
    (U : Finset α) (I : Finset ι) (label : α → ι) (weight : ι → ℕ),
    (∀ a ∈ U, label a ∈ I) → ∀ s k : ℕ,
    (∃ A ⊆ U, A.card = s ∧ (∑ a ∈ A, weight (label a)) = k) ↔
      ∃ c : ι → ℕ, (∀ i ∈ I, c i ≤ R.readout () ⟨α, ι, e, U, label⟩ i) ∧
        (∑ i ∈ I, c i) = s ∧ (∑ i ∈ I, c i * weight i) = k

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro law
  let a : PUnit.{u + 1} := PUnit.unit
  let i : PUnit.{v + 1} := PUnit.unit
  obtain ⟨c, hb, hs, _⟩ := (law {a} {i} (fun _ => i) (fun _ => 0)
    (by simp) 1 0).mp ⟨{a}, Finset.Subset.rfl, by simp, by simp⟩
  have hh := hb i (by simp)
  simp [rejected, realize] at hh
  simp [hh] at hs

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  let a : PUnit.{u + 1} := PUnit.unit
  let i : ULift.{v} Bool := ⟨false⟩
  let j : ULift.{v} Bool := ⟨true⟩
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} Bool, inferInstance, {a}, fun _ => i⟩, i, j, ?_⟩
  change fiberCard {a} (fun _ => i) i ≠ fiberCard {a} (fun _ => i) j
  simp [fiberCard, i, j]

def family : Registration arena.{u, v} (type_of% @exists_subset_card_sum_iff_fiberCounts.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_subset_card_sum_iff_fiberCounts.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@exists_subset_card_sum_iff_fiberCounts.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.exists_subset_card_sum_iff_fiberCounts.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights.Histogram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v} (fun _ p x => @fiberCard p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
    definition := none
    coordinates := #[0, 1, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Histogram

namespace TripleSpectrum

private abbrev Parameters := Σ G : Type u, Σ _ : AddGroup G, Σ _ : DecidableEq G, Finset G

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => Finset p.1) (fun _ => ℕ)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => @tripleCount p.1 p.2.1 p.2.2.1 x p.2.2.2) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {G : Type u} [g : AddGroup G] [e : DecidableEq G] [Fintype G] (B : Finset G) (s k : ℕ),
    let I := Finset.univ.image (differenceWeight B)
    (∃ A : Finset G, A.card = s ∧ R.readout () ⟨G, g, e, B⟩ A = k) ↔
      ∃ c : ℕ → ℕ, (∀ i ∈ I, c i ≤ fiberCard Finset.univ (differenceWeight B) i) ∧
        (∑ i ∈ I, c i) = s ∧ (∑ i ∈ I, c i * i) = k

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (G := PUnit.{u + 1}) ∅ 0 0).mpr
    ⟨fun _ => 0, (by simp), (by simp), (by simp)⟩
  obtain ⟨A, _, hA⟩ := h
  simp [rejected, realize] at hA

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let a : PUnit.{u + 1} := PUnit.unit
  refine ⟨⟨PUnit.{u + 1}, inferInstance, inferInstance, {a}⟩, ∅, {a}, ?_⟩
  change tripleCount ∅ {a} ≠ tripleCount {a} {a}
  simp [tripleCount, a]

def family : Registration arena.{u} (type_of% @exists_tripleCount_iff_fiberCounts.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_tripleCount_iff_fiberCounts.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@exists_tripleCount_iff_fiberCounts.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.exists_tripleCount_iff_fiberCounts.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights.TripleSpectrum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => @tripleCount p.1 p.2.1 p.2.2.1 x p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TripleSpectrum

namespace CoefficientCount

private abbrev Parameters := Σ α : Type u, Σ ι : Type v, Σ _ : DecidableEq ι, Σ _ : Finset α,
    Σ _ : Finset ι, Σ _ : α → ι, ι → ℕ

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u, v} (fun _ => ℕ × ℕ) (fun _ => ℕ)

private def actual : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ p x => (weightPolynomial p.2.2.2.2.1 p.2.2.2.2.2.2
      (@fiberCard p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1)).coeff x) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {α : Type u} {ι : Type v} [e : DecidableEq ι]
    (U : Finset α) (I : Finset ι) (label : α → ι) (weight : ι → ℕ),
    (∀ a ∈ U, label a ∈ I) → ∀ s k : ℕ,
    R.readout () ⟨α, ι, e, U, I, label, weight⟩ (s, k) =
      (U.powerset.filter fun A => A.card = s ∧ (∑ a ∈ A, weight (label a)) = k).card

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := law (α := PUnit.{u + 1}) (ι := PUnit.{v + 1})
    ∅ ∅ (fun _ => PUnit.unit) (fun _ => 0) (by simp) 0 0
  simp [rejected, realize, Finset.filter_singleton] at h

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, inferInstance, ∅, ∅,
    fun _ => PUnit.unit, fun _ => 0⟩, (0, 0), (1, 0), ?_⟩
  simp [actual, realize, weightPolynomial, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] <;> rfl

def family : Registration arena.{u, v} (type_of% @weightPolynomial_coeff_eq_card.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weightPolynomial_coeff_eq_card.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@weightPolynomial_coeff_eq_card.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.weightPolynomial_coeff_eq_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights.CoefficientCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v} (fun _ p x => (weightPolynomial p.2.2.2.2.1 p.2.2.2.2.2.2
      (@fiberCard p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1)).coeff x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
    definition := none
    coordinates := #[0, 1, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientCount

namespace CoefficientSupport

private abbrev Parameters := Σ ι : Type v, Σ _ : Finset ι, Σ _ : ι → ℕ, ι → ℕ

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{v} (fun _ => ℕ × ℕ) (fun _ => ℕ)

private def actual : Realization signature.{v} :=
  realize signature.{v} (fun _ p x => (weightPolynomial p.2.1 p.2.2.1 p.2.2.2).coeff x) (fun e => nomatch e)

private def rejected : Realization signature.{v} :=
  realize signature.{v} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{v}
  Law R := ∀ {ι : Type v} (I : Finset ι) (weight capacity : ι → ℕ) (s k : ℕ),
    0 < R.readout () ⟨ι, I, weight, capacity⟩ (s, k) ↔
      ∃ c : ι → ℕ, (∀ i ∈ I, c i ≤ capacity i) ∧
        (∑ i ∈ I, c i) = s ∧ (∑ i ∈ I, c i * weight i) = k

private theorem rejected_law : ¬ arena.{v}.Law rejected := by
  intro law
  have h := (law (ι := PUnit.{v + 1}) ∅ (fun _ => 0) (fun _ => 0) 0 0).mpr
    ⟨fun _ => 0, (by simp), (by simp), (by simp)⟩
  simp [rejected, realize] at h

private theorem dependence : ObservationalDependence signature.{v} actual := by
  intro _
  refine ⟨⟨PUnit.{v + 1}, ∅, fun _ => 0, fun _ => 0⟩, (0, 0), (1, 0), ?_⟩
  simp [actual, realize, weightPolynomial, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] <;> rfl

def family : Registration arena.{v} (type_of% @weightPolynomial_coeff_pos_iff_fiberCounts.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weightPolynomial_coeff_pos_iff_fiberCounts.{v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{v}.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@weightPolynomial_coeff_pos_iff_fiberCounts.{v}) (Realization signature.{v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.weightPolynomial_coeff_pos_iff_fiberCounts.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights.CoefficientSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{v} (fun _ p x => (weightPolynomial p.2.1 p.2.2.1 p.2.2.2).coeff x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientSupport

end

end Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
