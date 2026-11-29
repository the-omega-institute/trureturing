import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars
import Mathlib.Algebra.Group.ULift

/-! Vary the exponent in the observed power of the full group order. -/

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars

noncomputable section
universe u

private abbrev Parameters := Σ G : Type u, Fintype G

private abbrev sig : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun _ => ℕ) (fun _ => ℕ)

private def powers : Realization sig.{u} := realize sig
  (fun _ p s => @Fintype.card p.1 p.2 ^ s) (fun e => nomatch e)

private def zero : Realization sig.{u} := realize sig
  (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {G : Type u} [Group G] [fg : Fintype G] (_ : Odd (Fintype.card G))
    (n s : ℕ) [DecidableEq G],
      (∑ g ∈ univ.filter (fun g : G => g ^ n = 1),
        Nat.card (Subgroup.centralizer ({g} : Set G)) ^ s) ≡
        (univ.filter (fun g : G => g ^ n = 1)).card * R.readout () ⟨G, fg⟩ s [MOD 4]

private abbrev Trivial := ULift.{u} PUnit.{1}

private theorem fails : ¬ arena.{u}.Law zero := by
  classical
  intro h
  have hcard : Odd (Fintype.card Trivial.{u}) := by simp [Trivial]
  have bad := @h Trivial.{u} _ _ hcard 0 0 _
  change (∑ g ∈ univ.filter (fun g : Trivial.{u} => g ^ 0 = 1),
    Nat.card (Subgroup.centralizer ({g} : Set Trivial.{u})) ^ 0) ≡
    (univ.filter (fun g : Trivial.{u} => g ^ 0 = 1)).card * 0 [MOD 4] at bad
  simp [Trivial, Nat.ModEq] at bad

private theorem depends : ObservationalDependence sig.{u} powers := by
  intro _
  refine ⟨⟨ULift.{u} (Fin 3), inferInstance⟩, 0, 1, ?_⟩
  change Fintype.card (ULift.{u} (Fin 3)) ^ 0 ≠ Fintype.card (ULift.{u} (Fin 3)) ^ 1
  simp

def family : Registration arena.{u} (type_of% @centralizer_moment_mod_four.{u}) where
  actual := powers
  bridge := Iff.rfl
  variation := ⟨@centralizer_moment_mod_four.{u}, zero, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centralizer_moment_mod_four.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} powers.readout powers.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars
