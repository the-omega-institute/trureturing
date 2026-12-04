import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset
open scoped BigOperators

noncomputable section

open private coordinateAxis from
  D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
open private splitAxis from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices

private def singleSection (n : ℕ) : Sections n :=
  fun s => if s = 0 then {0} else ∅

private theorem transverse_dep (n : ℕ) :
    transverseLoss (n := n) (fun _ => ∅) ≠ transverseLoss (singleSection n) := by
  simp [transverseLoss, cyclicOverlap, Fin.sum_univ_three, singleSection]

namespace SectionRange

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ Sections (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ T => transverseLoss T) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (T : Sections n),
    MixedMass.spread ((T 0).card, (T 1).card, (T 2).card) ≤ R.readout () n T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 0 (singleSection 0)
  change MixedMass.spread (((singleSection 0) 0).card, ((singleSection 0) 1).card,
    ((singleSection 0) 2).card) ≤ 0 at bad
  simp [singleSection, MixedMass.spread] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨0, fun _ => ∅, singleSection 0, transverse_dep 0⟩

def family : Registration arena (type_of% @sectionRange_le_transverseLoss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sectionRange_le_transverseLoss, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sectionRange_le_transverseLoss) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.sectionRange_le_transverseLoss.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices.SectionRange.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => transverseLoss T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end SectionRange

namespace ColumnRanges

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Sections (n + 1)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ T => transverseLoss T) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (i : Fin (n + 1)) (T : Sections (n + 1)),
    MixedMass.vertical (sliceMasses i (T 0)) (sliceMasses i (T 1)) (sliceMasses i (T 2))
      ≤ R.readout () n T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hslice (z : F) :
      productFiber (splitAxis (0 : Fin 1)) ({0} : Finset (Ambient 1)) z =
        if z = 0 then {0} else ∅ := by
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    simp only [mem_productFiber, mem_singleton]
    rw [← (splitAxis (0 : Fin 1)).symm.map_zero]
    rw [(splitAxis (0 : Fin 1)).symm.injective.eq_iff]
    by_cases hz : z = 0 <;> simp [hz]
  have hempty (z : F) :
      productFiber (splitAxis (0 : Fin 1)) (∅ : Finset (Ambient 1)) z = ∅ := by
    ext x
    simp [mem_productFiber]
  have bad := @h 0 (0 : Fin 1) (singleSection 1)
  change MixedMass.vertical (sliceMasses 0 (singleSection 1 0)) (sliceMasses 0 (singleSection 1 1))
    (sliceMasses 0 (singleSection 1 2)) ≤ 0 at bad
  simp [singleSection, sliceMasses, hslice, hempty, MixedMass.vertical, MixedMass.spread] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨0, fun _ => ∅, singleSection 1, transverse_dep 1⟩

def family : Registration arena (type_of% @column_ranges_le_transverseLoss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@column_ranges_le_transverseLoss, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@column_ranges_le_transverseLoss) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.column_ranges_le_transverseLoss.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices.ColumnRanges.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => transverseLoss T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end ColumnRanges

namespace ProductPattern

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset (Ambient 4 × F)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ B => B.card - shiftCount B (0, 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (B : Finset (Ambient 4 × F)) {m u v : ℕ}
      (_hm : m ≤ 40) (_huv : u ≤ v) (_hv : v ≤ 40)
      (_h0 : ((productSections B) 0).card = 81 - m)
      (_h1 : ((productSections B) 1).card = u) (_h2 : ((productSections B) 2).card = v)
      (_hcap : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i, 0) ≤ 24)
      (_htrans : R.readout () () B ≤ 24),
    ∃ steps : List (Fin 4),
      let U := steps.foldl compressSections (productSections B)
      (∀ s, CoordinateDownset (U s)) ∧
      (∀ s, (U s).card = ((productSections B) s).card) ∧
      (81 - m, u, v) = (42, 18, 18) ∧ lossTotals U = (39, 27, 27) ∧
      MixedMass.isExceptional (lossVector U 0, lossVector U 1, lossVector U 2,
        lossVector U 3) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  -- Zeroing the transverse loss admits a single full layer with zero horizontal losses.
  let B : Finset (Ambient 4 × F) := univ ×ˢ {0}
  have hsections (s : Fin 3) : productSections B s = if s = 0 then univ else ∅ := by
    ext x
    fin_cases s <;> simp [productSections, B, mem_productFiber]
    decide
  have h0 : ((productSections B) 0).card = 81 - 0 := by rw [hsections]; decide +kernel
  have h1 : ((productSections B) 1).card = 0 := by rw [hsections]; decide +kernel
  have h2 : ((productSections B) 2).card = 0 := by rw [hsections]; decide +kernel
  have hcap (i : Fin 4) : B.card - shiftCount B (coordinateAxis i, 0) ≤ 24 := by
    have retain : B.filter (fun b => (coordinateAxis i, 0) + b ∈ B) = B := by
      ext ⟨x, z⟩
      simp only [B, mem_filter, mem_product, mem_univ, true_and, mem_singleton]
      change (z = 0 ∧ 0 + z = 0) ↔ z = 0
      simp
    simp [shiftCount, retain]
  obtain ⟨steps, hsteps⟩ :=
    @h B 0 0 0 (by decide) (by decide) (by decide) h0 h1 h2 hcap (by decide)
  have bad : (81 - 0, 0, 0) = (42, 18, 18) := hsteps.2.2.1
  exact (by decide : (81 - 0, 0, 0) ≠ (42, 18, 18)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ∅, {0}, ?_⟩
  change (∅ : Finset (Ambient 4 × F)).card - shiftCount ∅ (0, 1) ≠
    ({0} : Finset (Ambient 4 × F)).card - shiftCount ({0} : Finset (Ambient 4 × F)) (0, 1)
  decide +kernel

def family : Registration arena (type_of% @compressed_only_pattern_of_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compressed_only_pattern_of_product, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compressed_only_pattern_of_product) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.compressed_only_pattern_of_product.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices.ProductPattern.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B.card - shiftCount B (0, 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "domain", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end ProductPattern

namespace ExceptionalDownsets

private def box (bounds : Fin 4 → ℕ) : Finset (Ambient 4) :=
  univ.filter fun x => ∀ i, (x i).val ≤ bounds i

private theorem box_down (bounds : Fin 4 → ℕ) : CoordinateDownset (box bounds) := by
  intro x y hx hle
  exact mem_filter.mpr ⟨mem_univ _, fun i => (hle i).trans ((mem_filter.mp hx).2 i)⟩

private theorem union_down {X Y : Finset (Ambient 4)}
    (hX : CoordinateDownset X) (hY : CoordinateDownset Y) : CoordinateDownset (X ∪ Y) := by
  intro x y hx hle
  rcases mem_union.mp hx with hx | hy
  · exact mem_union_left _ (hX hx hle)
  · exact mem_union_right _ (hY hy hle)

-- These sections realize the required masses and totals before the pattern test.
private def large : Finset (Ambient 4) :=
  box ![0, 2, 1, 2] ∪ box ![0, 2, 2, 1] ∪ box ![2, 2, 0, 2]

private def small : Finset (Ambient 4) := box ![2, 2, 1, 0]

private def sampleSections : Sections 4 := fun s => if s = 0 then large else small

private theorem sample_down (s : Fin 3) : CoordinateDownset (sampleSections s) := by
  by_cases hs : s = 0
  · simpa only [sampleSections, ite_eq_left hs, large] using
      (union_down (union_down (box_down ![0, 2, 1, 2]) (box_down ![0, 2, 2, 1]))
        (box_down ![2, 2, 0, 2]))
  · simpa only [sampleSections, ite_eq_right hs, small] using (box_down ![2, 2, 1, 0])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem sample_sizes :
    ((sampleSections 0).card, (sampleSections 1).card, (sampleSections 2).card) = (42, 18, 18) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem sample_totals : lossTotals sampleSections = (39, 27, 27) := by
  decide +kernel

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => MixedMass.Triple × MixedMass.Triple × MixedMass.Triple × MixedMass.Triple)
    (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ p => MixedMass.isExceptional p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (U : Sections 4)
      (_hdown : ∀ s, CoordinateDownset (U s))
      (_hsizes : ((U 0).card, (U 1).card, (U 2).card) = (42, 18, 18))
      (_htotals : lossTotals U = (39, 27, 27))
      (_hpattern : R.readout () () (lossVector U 0, lossVector U 1, lossVector U 2,
        lossVector U 3) = true), False

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h sampleSections sample_down sample_sizes sample_totals rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ((21, 0, 0), (6, 9, 9), (6, 9, 9), (6, 9, 9)),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)), ?_⟩
  change MixedMass.isExceptional ((21, 0, 0), (6, 9, 9), (6, 9, 9), (6, 9, 9)) ≠
    MixedMass.isExceptional ((0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
  decide +kernel

def family : Registration arena (type_of% @exceptional_downsets_impossible) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exceptional_downsets_impossible, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exceptional_downsets_impossible) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.exceptional_downsets_impossible.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices.ExceptionalDownsets.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => MixedMass.isExceptional p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "domain", "fn", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end ExceptionalDownsets

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices
