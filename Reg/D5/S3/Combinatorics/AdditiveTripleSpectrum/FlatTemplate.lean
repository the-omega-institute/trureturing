import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate

/-! Source-bound registrations for coordinate affine flats. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate

open _root_.D5.S3.Combinatorics.AdditiveTripleSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support.UniverseSingleReadout (sensitivity)

noncomputable section
open scoped BigOperators

namespace Disjointness

private abbrev Parameters := Σ ℓ : ℕ, Fin ℓ → ℕ

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun p => Fin p.1) (fun p => Set (FlatTemplateSpace p.2))

private def actual : Realization signature :=
  realize signature (fun _ p x => templateFlat p.2 x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ℓ : ℕ} (d : Fin ℓ → ℕ),
    Pairwise (fun i j => Disjoint (templateFlat d i) (R.readout () ⟨ℓ, d⟩ j))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (ℓ := 2) (fun _ => 0) (i := 0) (j := 1) (by decide)
  exact Set.disjoint_left.mp h ⟨0, rfl⟩ (Set.mem_univ _)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let d : Fin 2 → ℕ := fun _ => 0
  refine ⟨⟨2, d⟩, 0, 1, fun h => ?_⟩
  change templateFlat d 0 = templateFlat d 1 at h
  have hx : templatePoint d 0 0 ∈ templateFlat d 0 := ⟨0, rfl⟩
  exact Set.disjoint_left.mp (templateFlat_pairwiseDisjoint d (i := 0) (j := 1)
    (by decide)) hx (h ▸ hx)

def family : Registration arena (type_of% @templateFlat_pairwiseDisjoint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@templateFlat_pairwiseDisjoint, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@templateFlat_pairwiseDisjoint) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.templateFlat_pairwiseDisjoint.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate.Disjointness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => templateFlat p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Disjointness

namespace Dimension

private abbrev Parameters := ℕ

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun p => Fin p → ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Module.finrank (ZMod 3) (FlatTemplateSpace x)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ℓ : ℕ} (d : Fin ℓ → ℕ),
    R.readout () ℓ d = (∑ i, d i) + (ℓ - 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (ℓ := 1) (fun _ => 1)
  norm_num [rejected, realize, Fin.sum_univ_one] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
  change Module.finrank (ZMod 3) (FlatTemplateSpace (ℓ := 1) (fun _ => 0)) ≠
    Module.finrank (ZMod 3) (FlatTemplateSpace (ℓ := 1) (fun _ => 1))
  rw [finrank_flatTemplateSpace, finrank_flatTemplateSpace]
  simp [Fin.sum_univ_one]

def family : Registration arena (type_of% @finrank_flatTemplateSpace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finrank_flatTemplateSpace, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@finrank_flatTemplateSpace) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.finrank_flatTemplateSpace.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate.Dimension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Module.finrank (ZMod 3) (FlatTemplateSpace x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate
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

end Dimension

namespace Cardinality

private abbrev Parameters := ℕ

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun p => Fin p → ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => (flatTemplate x).ncard) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ℓ : ℕ} (d : Fin ℓ → ℕ),
    R.readout () ℓ d = ∑ i, 3 ^ d i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (ℓ := 1) (fun _ => 0)
  norm_num [rejected, realize, Fin.sum_univ_one] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
  change (flatTemplate (ℓ := 1) (fun _ => 0)).ncard ≠
    (flatTemplate (ℓ := 1) (fun _ => 1)).ncard
  norm_num [ncard_flatTemplate, Fin.sum_univ_one]

def family : Registration arena (type_of% @ncard_flatTemplate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ncard_flatTemplate, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@ncard_flatTemplate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.ncard_flatTemplate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate.Cardinality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => (flatTemplate x).ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate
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

end Cardinality

namespace AffineImage

private abbrev Parameters := Σ ℓ : ℕ, Σ n : ℕ, Σ d : Fin ℓ → ℕ,
    FlatTemplateSpace d →ₗ[ZMod 3] (Fin n → ZMod 3)

private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun p => Set (FlatTemplateSpace p.2.2.1)) (fun p => Set (Fin p.2.1 → ZMod 3))

private def actual : Realization signature :=
  realize signature (fun _ p x => (p.2.2.2 : FlatTemplateSpace p.2.2.1 → Fin p.2.1 → ZMod 3) '' x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ℓ n : ℕ} (d : Fin ℓ → ℕ) (B : Set (Fin n → ZMod 3)),
    HasFlatDecomposition d B ↔
      ∃ (a : Fin n → ZMod 3) (φ : FlatTemplateSpace d →ₗ[ZMod 3] (Fin n → ZMod 3)),
        Set.InjOn φ (flatTemplate d) ∧
          B = (fun x => a + x) '' (R.readout () ⟨ℓ, n, d, φ⟩ (flatTemplate d))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let d : Fin 0 → ℕ := Fin.elim0
  have hd : HasFlatDecomposition (n := 0) d ∅ := by
    refine ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun {i} => i.elim0), ?_⟩
    simp
  obtain ⟨a, φ, _, h⟩ := (law d ∅).mp hd
  have hm : a + 0 ∈ (∅ : Set (Fin 0 → ZMod 3)) :=
    h.symm ▸ ⟨0, Set.mem_univ _, rfl⟩
  exact hm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let d : Fin 0 → ℕ := Fin.elim0
  let φ : FlatTemplateSpace d →ₗ[ZMod 3] (Fin 0 → ZMod 3) := 0
  refine ⟨⟨0, 0, d, φ⟩, ∅, {0}, ?_⟩
  change φ '' (∅ : Set (FlatTemplateSpace d)) ≠ φ '' ({0} : Set (FlatTemplateSpace d))
  simp

def family : Registration arena (type_of% @hasFlatDecomposition_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hasFlatDecomposition_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, 0, 1, 0, 0, 0, _, _, 0, _, 0, 0}
    (@hasFlatDecomposition_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.hasFlatDecomposition_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate.AffineImage.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => (p.2.2.2 : FlatTemplateSpace p.2.2.1 → Fin p.2.1 → ZMod 3) '' x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "body",
        "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AffineImage

end

end Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate
