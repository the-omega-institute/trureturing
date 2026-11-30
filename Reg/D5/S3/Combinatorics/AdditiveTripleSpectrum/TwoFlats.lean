import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
import Reg.Support.SingleDependentReadout

/-! Source-bound readouts for the ordered difference weights and spectra of two affine flats. -/

namespace Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.AdditiveTripleSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Space (n : ℕ) := Fin n → ZMod 3
private abbrev Direction (n : ℕ) := Submodule (ZMod 3) (Space n)

private def offset : Space 1 := fun _ => 1

private theorem offset_ne_zero : offset ≠ 0 := fun h => one_ne_zero (congrFun h 0)

private theorem offset_outside : offset ∉ (⊥ : Direction 1) ⊔ ⊥ := by
  simpa using offset_ne_zero

private theorem zero_mem_coset (U : Direction 1) : 0 ∈ twoFlatCoset 0 U :=
  mem_twoFlatCoset.mpr (by simp)

private theorem weight_at_zero_positive (B : Finset (Space 1)) (h : 0 ∈ B) :
    0 < differenceWeight B 0 := by
  apply Finset.card_pos.mpr
  exact ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h, h⟩, sub_self 0⟩⟩

private abbrev CountSignature :=
  signature (Σ n : ℕ, Finset (Space n)) (fun p => Finset (Space p.1)) (fun _ => ℕ)

private theorem countDependence :
    ObservationalDependence CountSignature
      (realize CountSignature (fun _ p B => tripleCount p.2 B) (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨1, {0}⟩, ∅, {0}, ?_⟩
  change tripleCount ({0} : Finset (Space 1)) ∅ ≠ tripleCount {0} {0}
  simp only [tripleCount, Finset.product_empty, Finset.filter_empty, Finset.card_empty,
    Finset.singleton_product_singleton, Finset.filter_singleton, zero_add, ite_true,
    Finset.card_singleton]
  exact Nat.zero_ne_one

namespace Spectrum

private abbrev arena : Arena where
  signature := CountSignature
  Law R := ∀ {n : ℕ} (b : Space n) (U W : Direction n) (_hb : b ∉ U ⊔ W) (s k : ℕ),
    (∃ A : Finset (Space n), A.card = s ∧ R.readout () ⟨n, A⟩ (twoFlatUnion b U W) = k) ↔
    ∃ c : Fin 5 → ℕ, (∀ i, c i ≤ (twoFlatClass b U W i).card) ∧
      (∑ i, c i) = s ∧ (∑ i, c i * twoFlatClassWeight U W i) = k

private def rejected : Realization CountSignature :=
  realize CountSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, h⟩ := (law offset ⊥ ⊥ offset_outside 0 0).mpr
    ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp, by simp⟩
  exact Nat.one_ne_zero h

private def actual : Realization CountSignature :=
  realize CountSignature (fun _ p B => tripleCount p.2 B) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlat_tripleCount_iff) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlat_tripleCount_iff, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := countDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlat_tripleCount_iff)
    (Realization CountSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlat_tripleCount_iff
      "__information_unit"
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
  readout := some (realize CountSignature
    (fun _ p B => tripleCount p.2 B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Spectrum

namespace WorkedExample

private abbrev ExampleSignature :=
  signature (Finset (Space 3)) (fun _ => Finset (Space 3)) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := ExampleSignature
  Law R := ∀ r : ℕ,
    (∃ A B : Finset (Space 3), A.card = 2 ∧ B.card = 6 ∧ R.readout () A B = r ∧
      ((∃ b U, B = twoFlatCoset b U) ∨
        ∃ b c U W, Disjoint (twoFlatCoset b U) (twoFlatCoset c W) ∧
          B = twoFlatCoset b U ∪ twoFlatCoset c W)) ↔
    r ∈ ({0, 1, 2, 3, 4, 6, 7, 9, 12} : Finset ℕ)

private def rejected : Realization ExampleSignature :=
  realize ExampleSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, h, _⟩ := (law 0).mpr (by decide)
  exact Nat.one_ne_zero h

private theorem dependence :
    ObservationalDependence ExampleSignature
      (realize ExampleSignature (fun _ A B => tripleCount A B) (fun e => nomatch e)) := by
  intro _
  refine ⟨{0}, ∅, {0}, ?_⟩
  change tripleCount ({0} : Finset (Space 3)) ∅ ≠ tripleCount {0} {0}
  simp only [tripleCount, Finset.product_empty, Finset.filter_empty, Finset.card_empty,
    Finset.singleton_product_singleton, Finset.filter_singleton, zero_add, ite_true,
    Finset.card_singleton]
  exact Nat.zero_ne_one

private def actual : Realization ExampleSignature :=
  realize ExampleSignature (fun _ A B => tripleCount A B) (fun e => nomatch e)

def family : Registration arena (type_of% @atMostTwoAffineFlats_example_spectrum) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨atMostTwoAffineFlats_example_spectrum, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@atMostTwoAffineFlats_example_spectrum)
    (Realization ExampleSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.atMostTwoAffineFlats_example_spectrum
      "__information_unit"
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
  readout := some (realize ExampleSignature
    (fun _ A B => tripleCount A B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "arg", "body", "arg",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WorkedExample

private abbrev CosetSignature :=
  signature (Σ n : ℕ, Space n) (fun p => Direction p.1) (fun p => Finset (Space p.1))

private theorem cosetDependence :
    ObservationalDependence CosetSignature
      (realize CosetSignature (fun _ p U => twoFlatCoset p.2 U) (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨1, 0⟩, ⊥, ⊤, fun h => ?_⟩
  change twoFlatCoset (0 : Space 1) ⊥ = twoFlatCoset 0 ⊤ at h
  have hm : offset ∈ twoFlatCoset 0 (⊤ : Direction 1) := mem_twoFlatCoset.mpr (by simp)
  rw [← h] at hm
  exact offset_ne_zero (by simpa using (mem_twoFlatCoset.mp hm))

private def emptyCoset : Realization CosetSignature :=
  realize CosetSignature (fun _ _ _ => ∅) (fun e => nomatch e)

namespace CosetMembership

private abbrev arena : Arena where
  signature := CosetSignature
  Law R := ∀ {n : ℕ} {b x : Space n} {U : Direction n},
    x ∈ R.readout () ⟨n, b⟩ U ↔ x - b ∈ U

private abbrev rejected := emptyCoset

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  exact Finset.notMem_empty 0 ((law (n := 1) (b := 0) (x := 0) (U := ⊥)).mpr (by simp))

private def actual : Realization CosetSignature :=
  realize CosetSignature (fun _ p U => twoFlatCoset p.2 U) (fun e => nomatch e)

def family : Registration arena (type_of% @mem_twoFlatCoset) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨mem_twoFlatCoset, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := cosetDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_twoFlatCoset)
    (Realization CosetSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.mem_twoFlatCoset
      "__information_unit"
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
  readout := some (realize CosetSignature
    (fun _ p U => twoFlatCoset p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosetMembership

namespace Disjointness

private abbrev arena : Arena where
  signature := CosetSignature
  Law R := ∀ {n : ℕ} (b c : Space n) (U W : Direction n),
    Disjoint (twoFlatCoset b U) (R.readout () ⟨n, c⟩ W) ↔ c - b ∉ U ⊔ W

private abbrev rejected := emptyCoset

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  exact (law (n := 1) 0 0 ⊥ ⊥).mp (by simp [rejected, emptyCoset, realize]) (by simp)

private def actual : Realization CosetSignature :=
  realize CosetSignature (fun _ p U => twoFlatCoset p.2 U) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlatCoset_disjoint_iff) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlatCoset_disjoint_iff, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := cosetDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlatCoset_disjoint_iff)
    (Realization CosetSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlatCoset_disjoint_iff
      "__information_unit"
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
  readout := some (realize CosetSignature
    (fun _ p U => twoFlatCoset p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Disjointness

namespace CrossCosets

private abbrev arena : Arena where
  signature := CosetSignature
  Law R := ∀ {n : ℕ} (b : Space n) (U W : Direction n), b ∉ U ⊔ W →
    Disjoint (R.readout () ⟨n, b⟩ (U ⊔ W)) (twoFlatCoset (-b) (U ⊔ W))

private def rejected : Realization CosetSignature :=
  realize CosetSignature (fun _ _ _ => Finset.univ) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have hd := law offset ⊥ ⊥ offset_outside
  have hm : -offset ∈ twoFlatCoset (-offset) ((⊥ : Direction 1) ⊔ ⊥) :=
    mem_twoFlatCoset.mpr (by simp)
  exact Finset.disjoint_left.mp hd (Finset.mem_univ _) hm

private def actual : Realization CosetSignature :=
  realize CosetSignature (fun _ p U => twoFlatCoset p.2 U) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlat_cross_cosets_disjoint) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlat_cross_cosets_disjoint, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := cosetDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlat_cross_cosets_disjoint)
    (Realization CosetSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlat_cross_cosets_disjoint
      "__information_unit"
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
  readout := some (realize CosetSignature
    (fun _ p U => twoFlatCoset p.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CrossCosets

private abbrev WeightSignature :=
  signature (Σ n : ℕ, Space n) (fun p => Finset (Space p.1)) (fun _ => ℕ)

private theorem weightDependence :
    ObservationalDependence WeightSignature
      (realize WeightSignature (fun _ p B => differenceWeight B p.2) (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨1, 0⟩, ∅, {0}, ?_⟩
  change differenceWeight (∅ : Finset (Space 1)) 0 ≠ differenceWeight {0} 0
  simp only [differenceWeight, Finset.product_empty, Finset.filter_empty, Finset.card_empty,
    Finset.singleton_product_singleton, Finset.filter_singleton, sub_self, ite_true,
    Finset.card_singleton]
  exact Nat.zero_ne_one

private def zeroWeight : Realization WeightSignature :=
  realize WeightSignature (fun _ _ _ => 0) (fun e => nomatch e)

namespace DifferenceWeight

private abbrev arena : Arena where
  signature := WeightSignature
  Law R := by
    classical
    exact ∀ {n : ℕ} (b a : Space n) (U W : Direction n), b ∉ U ⊔ W →
        R.readout () ⟨n, a⟩ (twoFlatUnion b U W) =
          (if a ∈ U then Nat.card U else 0) +
          (if a ∈ W then Nat.card W else 0) +
          (if a ∈ twoFlatCoset b (U ⊔ W) then Nat.card ↥(U ⊓ W) else 0) +
          (if a ∈ twoFlatCoset (-b) (U ⊔ W) then Nat.card ↥(U ⊓ W) else 0)

private abbrev rejected := zeroWeight

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have h := law offset 0 ⊥ ⊥ offset_outside
  rw [← twoFlat_differenceWeight offset 0 ⊥ ⊥ offset_outside] at h
  exact (weight_at_zero_positive _ (Finset.mem_union_left _ (zero_mem_coset ⊥))).ne h

private def actual : Realization WeightSignature :=
  realize WeightSignature (fun _ p B => differenceWeight B p.2) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlat_differenceWeight) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlat_differenceWeight, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := weightDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlat_differenceWeight)
    (Realization WeightSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlat_differenceWeight
      "__information_unit"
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
  readout := some (realize WeightSignature
    (fun _ p B => differenceWeight B p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DifferenceWeight

namespace NormalizeWeight

private abbrev arena : Arena where
  signature := WeightSignature
  Law R := ∀ {n : ℕ} (d c a : Space n) (U W : Direction n),
    Disjoint (twoFlatCoset d U) (twoFlatCoset c W) →
    R.readout () ⟨n, a⟩ (twoFlatCoset d U ∪ twoFlatCoset c W) =
      differenceWeight (twoFlatUnion (c - d) U W) a

private abbrev rejected := zeroWeight

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have hd := (twoFlatCoset_disjoint_iff 0 offset ⊥ ⊥).mpr (by simpa using offset_outside)
  have h := law 0 offset 0 ⊥ ⊥ hd
  exact (weight_at_zero_positive _ (Finset.mem_union_left _ (zero_mem_coset ⊥))).ne h

private def actual : Realization WeightSignature :=
  realize WeightSignature (fun _ p B => differenceWeight B p.2) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlat_differenceWeight_normalize) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlat_differenceWeight_normalize, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := weightDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlat_differenceWeight_normalize)
    (Realization WeightSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlat_differenceWeight_normalize
      "__information_unit"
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
  readout := some (realize WeightSignature
    (fun _ p B => differenceWeight B p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormalizeWeight

namespace ClassWeight

private abbrev arena : Arena where
  signature := WeightSignature
  Law R := ∀ {n : ℕ} (b : Space n) (U W : Direction n)
    (_hb : b ∉ U ⊔ W) {i : Fin 5} {a : Space n},
    a ∈ twoFlatClass b U W i →
      R.readout () ⟨n, a⟩ (twoFlatUnion b U W) = twoFlatClassWeight U W i

private abbrev rejected := zeroWeight

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have ha : 0 ∈ twoFlatClass offset ⊥ ⊥ 0 := by
    change 0 ∈ twoFlatCoset 0 ((⊥ : Direction 1) ⊓ ⊥)
    exact zero_mem_coset _
  have h := law offset ⊥ ⊥ offset_outside ha
  rw [← twoFlatClass_differenceWeight offset ⊥ ⊥ offset_outside ha] at h
  exact (weight_at_zero_positive _ (Finset.mem_union_left _ (zero_mem_coset ⊥))).ne h

private def actual : Realization WeightSignature :=
  realize WeightSignature (fun _ p B => differenceWeight B p.2) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlatClass_differenceWeight) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlatClass_differenceWeight, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := weightDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlatClass_differenceWeight)
    (Realization WeightSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlatClass_differenceWeight
      "__information_unit"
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
  readout := some (realize WeightSignature
    (fun _ p B => differenceWeight B p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClassWeight

namespace SumCard

private abbrev DirectionCardSignature := signature ℕ Direction (fun _ => ℕ)

private abbrev arena : Arena where
  signature := DirectionCardSignature
  Law R := ∀ {n : ℕ} (U W : Direction n),
    Nat.card ↥(U ⊔ W) = Nat.card U * R.readout () n W / Nat.card ↥(U ⊓ W)

private def rejected : Realization DirectionCardSignature :=
  realize DirectionCardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have h := law (n := 1) ⊥ ⊥
  simp [rejected, realize] at h

private theorem dependence :
    ObservationalDependence DirectionCardSignature
      (realize DirectionCardSignature (fun _ _ W => Nat.card W) (fun e => nomatch e)) := by
  intro _
  refine ⟨1, ⊥, ⊤, ?_⟩
  change Nat.card ↥(⊥ : Direction 1) ≠ Nat.card ↥(⊤ : Direction 1)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := ↥(⊥ : Direction 1)),
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := ↥(⊤ : Direction 1)),
    finrank_bot, finrank_top, Module.finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card]
  decide

private def actual : Realization DirectionCardSignature :=
  realize DirectionCardSignature (fun _ _ W => Nat.card W) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlat_sum_card) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlat_sum_card, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlat_sum_card)
    (Realization DirectionCardSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlat_sum_card
      "__information_unit"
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
  readout := some (realize DirectionCardSignature
    (fun _ _ W => Nat.card W) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SumCard

private abbrev FinsetCardSignature :=
  signature ℕ (fun n => Finset (Space n)) (fun _ => ℕ)

private def zeroCard : Realization FinsetCardSignature :=
  realize FinsetCardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem cardDependence :
    ObservationalDependence FinsetCardSignature
      (realize FinsetCardSignature (fun _ _ B => B.card) (fun e => nomatch e)) := by
  intro _
  exact ⟨1, ∅, {0}, Nat.zero_ne_one⟩

namespace ClassCard

private abbrev arena : Arena where
  signature := FinsetCardSignature
  Law R := ∀ {n : ℕ} (b : Space n) (U W : Direction n), b ∉ U ⊔ W → ∀ i : Fin 5,
    R.readout () n (twoFlatClass b U W i) =
      (![Nat.card ↥(U ⊓ W), Nat.card U - Nat.card ↥(U ⊓ W),
        Nat.card W - Nat.card ↥(U ⊓ W), 2 * Nat.card ↥(U ⊔ W),
        3 ^ n - (Nat.card U + Nat.card W - Nat.card ↥(U ⊓ W) +
          2 * Nat.card ↥(U ⊔ W))] : Fin 5 → ℕ) i

private abbrev rejected := zeroCard

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have h := law offset ⊥ ⊥ offset_outside 0
  exact (Nat.card_pos (α := ↥((⊥ : Direction 1) ⊓ ⊥))).ne h

private def actual : Realization FinsetCardSignature :=
  realize FinsetCardSignature (fun _ _ B => B.card) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlatClass_card) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlatClass_card, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := cardDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlatClass_card)
    (Realization FinsetCardSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlatClass_card
      "__information_unit"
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
  readout := some (realize FinsetCardSignature
    (fun _ _ B => B.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClassCard

namespace SupportCard

/-- The filter uses classical decidability. Its finset agrees with the source filter
by `Finset.filter_congr_decidable`. -/
private abbrev arena : Arena where
  signature := FinsetCardSignature
  Law R := ∀ {n : ℕ} (b : Space n) (U W : Direction n), b ∉ U ⊔ W →
    R.readout () n (@Finset.filter (Space n) (fun a => 0 < differenceWeight (twoFlatUnion b U W) a)
      (fun a => Classical.propDecidable (0 < differenceWeight (twoFlatUnion b U W) a))
      Finset.univ) =
      Nat.card U + Nat.card W - Nat.card ↥(U ⊓ W) + 2 * Nat.card ↥(U ⊔ W)

private abbrev rejected := zeroCard

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have h := law offset ⊥ ⊥ offset_outside
  rw [Finset.filter_congr_decidable] at h
  rw [← twoFlat_differenceSupport_card offset ⊥ ⊥ offset_outside] at h
  have hz := weight_at_zero_positive (twoFlatUnion offset ⊥ ⊥)
    (Finset.mem_union_left _ (zero_mem_coset ⊥))
  exact (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩).ne h

private def actual : Realization FinsetCardSignature :=
  realize FinsetCardSignature (fun _ _ B => B.card) (fun e => nomatch e)

private theorem sourceBridge :
    (type_of% @twoFlat_differenceSupport_card) ↔ arena.Law actual := by
  constructor <;> intro law n b U W hb
  · change (Finset.card (@Finset.filter (Space n)
      (fun a => 0 < differenceWeight (twoFlatUnion b U W) a)
      (fun a => Classical.propDecidable (0 < differenceWeight (twoFlatUnion b U W) a))
      Finset.univ)) = _
    rw [Finset.filter_congr_decidable]
    exact law b U W hb
  · have h := law b U W hb
    change (Finset.card (@Finset.filter (Space n)
      (fun a => 0 < differenceWeight (twoFlatUnion b U W) a)
      (fun a => Classical.propDecidable (0 < differenceWeight (twoFlatUnion b U W) a))
      Finset.univ)) = _ at h
    rw [Finset.filter_congr_decidable] at h
    exact h

def family : Registration arena (type_of% @twoFlat_differenceSupport_card) where
  actual := actual
  bridge := sourceBridge
  variation := ⟨sourceBridge.mp twoFlat_differenceSupport_card, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := cardDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlat_differenceSupport_card)
    (Realization FinsetCardSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlat_differenceSupport_card
      "__information_unit"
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
  readout := some (realize FinsetCardSignature
    (fun _ _ B => B.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportCard

namespace UnionCard

private abbrev arena : Arena where
  signature := FinsetCardSignature
  Law R := ∀ {n : ℕ} (b : Space n) (U W : Direction n), b ∉ U ⊔ W →
    R.readout () n (twoFlatUnion b U W) = Nat.card U + Nat.card W

private abbrev rejected := zeroCard

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have h := law offset ⊥ ⊥ offset_outside
  rw [← twoFlatUnion_card offset ⊥ ⊥ offset_outside] at h
  exact (Finset.card_pos.mpr ⟨0, Finset.mem_union_left _ (zero_mem_coset ⊥)⟩).ne h

private def actual : Realization FinsetCardSignature :=
  realize FinsetCardSignature (fun _ _ B => B.card) (fun e => nomatch e)

def family : Registration arena (type_of% @twoFlatUnion_card) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨twoFlatUnion_card, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := cardDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlatUnion_card)
    (Realization FinsetCardSignature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlatUnion_card
      "__information_unit"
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
  readout := some (realize FinsetCardSignature
    (fun _ _ B => B.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnionCard

end

end Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
