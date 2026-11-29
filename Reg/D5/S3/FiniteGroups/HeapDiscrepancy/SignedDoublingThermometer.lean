import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

-- Match the source theorem's Lean Nat power instance in the Mathlib import environment.
local notation "twoPow" =>
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2

-- The dependence probes only use the operations, while the theorem law quantifies over groups.
private def probeOps : Omega.AddGroup (ULift.{u} Int) :=
  Omega.AddGroup.ofOperations ⟨0⟩ (fun a b => ⟨a.down + b.down⟩) (fun a => ⟨-a.down⟩)

private theorem probeLaws : probeOps.{u}.Laws := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    exact congrArg ULift.up (Int.add_assoc a.down b.down c.down)
  · intro a
    exact congrArg ULift.up (Int.zero_add a.down)
  · intro a
    apply congrArg ULift.up
    change -a.down + a.down = 0
    omega

namespace Spec

private abbrev Params := Σ A : Type u, Σ _ : Omega.AddGroup A, Σ _ : Nat, Σ _ : Nat, A

private abbrev signature := Reg.Support.UniverseSingleReadout.signature
  Params.{u} (fun p => p.1) (fun p => List (Row p.1))

private def actual : Realization signature.{u} :=
  realize signature (fun _ p b => measurement p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 b) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {A : Type u} (G : Omega.AddGroup A) (_ : G.Laws) (r j : Nat) (_ : 1 ≤ j)
    (_ : j ≤ twoPow r) (o b : A),
      (L.readout () ⟨A, G, r, j, o⟩ b).length = r ∧
        (passes G r j o b ↔ multiple G (G.sub b o) j = G.zero)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro e
  have h := e probeOps.{u} probeLaws 1 1 (by decide) (by decide) ⟨0⟩ ⟨0⟩
  exact Nat.noConfusion h.1

def family : Registration arena.{u} (type_of% (@measurement_spec.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@measurement_spec, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨ULift Int, probeOps, 1, 1, ⟨0⟩⟩, ⟨0⟩, ⟨1⟩, ?_⟩
    intro e
    have h := measurement_injective probeOps.{u} 0 1 (by decide)
      (a₁ := (⟨0⟩, ⟨0⟩)) (a₂ := (⟨0⟩, ⟨1⟩)) e
    exact (by decide : (0 : Int) ≠ 1) (congrArg (fun p : ULift Int × ULift Int => p.2.down) h)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@measurement_spec.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer.measurement_spec.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer.Spec.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => measurement p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
    definition := none
    coordinates := #[0, 1, 3, 4, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Spec

namespace Injective

private abbrev Params := Σ A : Type u, Σ _ : Omega.AddGroup A, Σ _ : Nat, Nat

private abbrev signature := Reg.Support.UniverseSingleReadout.signature
  Params.{u} (fun p => p.1 × p.1) (fun p => List (Row p.1))

private def actual : Realization signature.{u} :=
  realize signature (fun _ p ab => measurement p.2.1 (p.2.2.1 + 1) p.2.2.2 ab.1 ab.2)
    (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {A : Type u} (G : Omega.AddGroup A) (r j : Nat) (_ : j ≤ twoPow (r + 1)),
    Function.Injective (L.readout () ⟨A, G, r, j⟩)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro e
  have h := e probeOps.{u} 0 1 (by decide) (a₁ := (⟨0⟩, ⟨0⟩)) (a₂ := (⟨0⟩, ⟨1⟩)) rfl
  exact (by decide : (0 : Int) ≠ 1) (congrArg (fun p : ULift Int × ULift Int => p.2.down) h)

def family : Registration arena.{u} (type_of% (@measurement_injective.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@measurement_injective, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨ULift Int, probeOps, 0, 1⟩, (⟨0⟩, ⟨0⟩), (⟨0⟩, ⟨1⟩), ?_⟩
    intro e
    have h := measurement_injective probeOps.{u} 0 1 (by decide) e
    exact (by decide : (0 : Int) ≠ 1) (congrArg (fun p : ULift Int × ULift Int => p.2.down) h)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@measurement_injective.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer.measurement_injective.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer.Injective.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p ab => measurement p.2.1 (p.2.2.1 + 1) p.2.2.2 ab.1 ab.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Injective
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
