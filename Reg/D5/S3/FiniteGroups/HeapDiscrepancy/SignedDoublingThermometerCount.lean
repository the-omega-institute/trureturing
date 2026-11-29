import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometerCount
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometerCount

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Params := Σ A : Type u, Σ _ : Group A, Nat

private abbrev signature := Reg.Support.UniverseSingleReadout.signature
  Params.{u} (fun _ => Nat) (fun _ => Nat)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p r =>
    @Nat.card (Samples (@ofGroup p.1 p.2.1) r p.2.2)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {A : Type u} [g : Group A] [Finite A] (r j : Nat)
    (_ : 1 ≤ j) (_ : j ≤ 2 ^ (r + 1)),
      L.readout () ⟨A, g, j⟩ (r + 1) = Nat.card A * Nat.card {x : A // x ^ j = 1}

private abbrev Probe := ULift.{u} (Multiplicative (ZMod 2))

private theorem probe_card : Nat.card Probe.{u} = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem one_torsion_card (A : Type u) [Group A] :
    Nat.card {x : A // x ^ (1 : Nat) = 1} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨1, by simp⟩, ?_⟩
  intro x
  apply Subtype.ext
  exact (pow_one x.val).symm.trans x.property

private theorem zero_rows_card (A : Type u) [Group A] :
    Nat.card (Samples (ofGroup A) 0 1) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨[], 1, 1, rfl, rfl⟩, ?_⟩
  rintro ⟨qs, o, b, hq, _⟩
  exact Subtype.ext hq

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have e := h (A := Probe.{u}) 0 1 (by decide) (by decide)
  change 0 = Nat.card Probe.{u} * Nat.card {x : Probe.{u} // x ^ (1 : Nat) = 1} at e
  rw [probe_card, one_torsion_card] at e
  contradiction

noncomputable def family : Registration arena.{u} (type_of% (@measurement_count.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@measurement_count, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨Probe.{u}, inferInstance, 1⟩, 0, 1, ?_⟩
    intro h
    change Nat.card (Samples (ofGroup Probe.{u}) 0 1) =
      Nat.card (Samples (ofGroup Probe.{u}) 1 1) at h
    rw [zero_rows_card, measurement_count 0 1 (by decide) (by decide),
      probe_card, one_torsion_card] at h
    contradiction

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@measurement_count.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer.measurement_count.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometerCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p r =>
    @Nat.card (Samples (@ofGroup p.1 p.2.1) r p.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometerCount
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometerCount
