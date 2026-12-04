import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset
open scoped BigOperators

noncomputable section

open private basisLoss coordinateAxis from
  D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
open private totalWeight from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression

private def singleSection (n : ℕ) : Sections n :=
  fun s => if s = 0 then {0} else ∅

namespace BasisLoss

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Ambient n)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => basisLoss X coordinateAxis) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ n X => actual.readout () n X + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (X : Finset (Ambient n)),
    R.readout () n X = ∑ j, axisLoss X j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 1 (∅ : Finset (Ambient 1))
  change basisLoss (∅ : Finset (Ambient 1)) coordinateAxis + 1 = _ at bad
  rw [← basisLoss_eq_sum_axes] at bad
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, ∅, {0}, ?_⟩
  change basisLoss (∅ : Finset (Ambient 1)) coordinateAxis ≠
    basisLoss ({0} : Finset (Ambient 1)) coordinateAxis
  decide +kernel

def family : Registration arena (type_of% @basisLoss_eq_sum_axes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@basisLoss_eq_sum_axes, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@basisLoss_eq_sum_axes) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.basisLoss_eq_sum_axes.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression.BasisLoss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => basisLoss X coordinateAxis) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "fn", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end BasisLoss

namespace Downsets

-- The observation acts on the compressed sections bound by the source let.
abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ Sections (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ U => transverseLoss U) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (T : Sections n),
    ∃ steps : List (Fin n),
      let U := steps.foldl compressSections T
      (∀ s, CoordinateDownset (U s)) ∧
      (∀ s, (U s).card = (T s).card) ∧
      (∀ s j, axisLoss (U s) j ≤ axisLoss (T s) j) ∧
      (∀ s t, (T s ∩ T t).card ≤ (U s ∩ U t).card) ∧
      R.readout () n U ≤ transverseLoss T ∧
      ∀ other : List (Fin n), totalWeight U ≤ totalWeight (other.foldl compressSections T)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨steps, hsteps⟩ := @h 0 (fun _ => ∅)
  have bad := hsteps.2.2.2.2.1
  change 1 ≤ transverseLoss (n := 0) (fun _ => ∅) at bad
  have hzero : transverseLoss (n := 0) (fun _ => ∅) = 0 := by decide +kernel
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, fun _ => ∅, singleSection 0, ?_⟩
  change transverseLoss (n := 0) (fun _ => ∅) ≠ transverseLoss (singleSection 0)
  decide +kernel

def family : Registration arena (type_of% @exists_coordinateDownsets) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_coordinateDownsets, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_coordinateDownsets) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.exists_coordinateDownsets.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression.Downsets.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ U => transverseLoss U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "arg", "body", "body", "arg", "arg", "arg",
          "arg", "fn", "arg", "fn", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end Downsets

namespace HorizontalLoss

-- The axis is a parameter and the product set is the shift-count operand.
abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ n : ℕ, Fin n) (fun p => Finset (Ambient p.1 × F)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p B => shiftCount B (coordinateAxis p.2, 0)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n × F)) (i : Fin n),
    (∑ s, axisLoss (productSections B s) i) = B.card - R.readout () ⟨n, i⟩ B

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let B : Finset (Ambient 1 × F) := {0}
  have bad := @h 1 B 0
  change (∑ s, axisLoss (productSections B s) 0) = B.card - 1 at bad
  rw [sum_axisLoss_productSections] at bad
  have hcount : shiftCount B (coordinateAxis 0, 0) = 0 := by decide +kernel
  have hcard : B.card = 1 := rfl
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 0⟩, ∅, univ, ?_⟩
  change shiftCount (∅ : Finset (Ambient 1 × F)) (coordinateAxis 0, 0) ≠
    shiftCount (univ : Finset (Ambient 1 × F)) (coordinateAxis 0, 0)
  decide +kernel

def family : Registration arena (type_of% @sum_axisLoss_productSections) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_axisLoss_productSections, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_axisLoss_productSections) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.sum_axisLoss_productSections.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression.HorizontalLoss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => shiftCount B (coordinateAxis p.2, 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression
    definition := none
    coordinates := #[0, 2]
    readouts := #[
      { path := #["body", "body", "body", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["fn", "arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end HorizontalLoss

namespace TransverseProductLoss

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Ambient n × F)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ B => B.card - shiftCount B (0, 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ n B => actual.readout () n B + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Finset (Ambient n × F)),
    transverseLoss (productSections B) = R.readout () n B

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let B : Finset (Ambient 0 × F) := {0}
  have bad := @h 0 B
  change transverseLoss (productSections B) = B.card - shiftCount B (0, 1) + 1 at bad
  rw [transverseLoss_productSections] at bad
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, ∅, {0}, ?_⟩
  change (∅ : Finset (Ambient 0 × F)).card - shiftCount ∅ (0, 1) ≠
    ({0} : Finset (Ambient 0 × F)).card - shiftCount ({0} : Finset (Ambient 0 × F)) (0, 1)
  decide +kernel

def family : Registration arena (type_of% @transverseLoss_productSections) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transverseLoss_productSections, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transverseLoss_productSections) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.transverseLoss_productSections.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression.TransverseProductLoss.family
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
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression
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

end TransverseProductLoss

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression
