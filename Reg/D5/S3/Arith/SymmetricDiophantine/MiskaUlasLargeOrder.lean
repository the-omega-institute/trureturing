import D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder

open _root_.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder (last_coordinate_le)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ d => (d : ℚ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2428418) (fun e => nomatch e)

/-- Substitute the rational readout of the final coordinate in the upper bound. -/
def arena : Arena where
  signature := signature
  Law R := ∀ (Z : Multiset ℕ) (b c d : ℕ) (_hN : 32 ≤ Z.card)
    (_hmax : ∀ x ∈ Z, 0 < x ∧ x ≤ b) (_hb : 0 < b) (_hbc : b ≤ c)
    (_ha : (0 : ℚ) < (Z.prod : ℚ) - Z.sum)
    (_he : ((Z.prod : ℚ) - Z.sum) * c * d = (Z.esymm 2 : ℚ) * ((c : ℚ) + d) + Z.esymm 3)
    (_ht : (1 : ℚ) ≤ ((Z.prod : ℚ) - Z.sum) * c - Z.esymm 2),
    let n : ℚ := (Z.card : ℚ) + 2
    R.readout () () d ≤ 1 / 12 * (27 * n ^ 4 - 190 * n ^ 3 + 471 * n ^ 2 - 500 * n + 216)

private def witnessPrefix : Multiset ℕ := 2 ::ₘ 33 ::ₘ Multiset.replicate 30 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hcard : witnessPrefix.card = 32 := by simp [witnessPrefix]
  have hN : 32 ≤ witnessPrefix.card := by rw [hcard]
  have hmax : ∀ x ∈ witnessPrefix, 0 < x ∧ x ≤ 33 := by
    intro x hx
    simp [witnessPrefix] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hprod : witnessPrefix.prod = 66 := by decide
  have hsum : witnessPrefix.sum = 65 := by decide
  have htwo : witnessPrefix.esymm 2 = 1551 := by decide
  have hthree : witnessPrefix.esymm 3 = 21265 := by decide
  have ha : (0 : ℚ) < (witnessPrefix.prod : ℚ) - witnessPrefix.sum := by norm_num [hprod, hsum]
  have he : ((witnessPrefix.prod : ℚ) - witnessPrefix.sum) * 1552 * 2428417 =
      (witnessPrefix.esymm 2 : ℚ) * (1552 + 2428417) + witnessPrefix.esymm 3 := by
    norm_num [hprod, hsum, htwo, hthree]
  have ht : (1 : ℚ) ≤ ((witnessPrefix.prod : ℚ) - witnessPrefix.sum) * 1552 - witnessPrefix.esymm 2 := by
    norm_num [hprod, hsum, htwo]
  have hbound := h witnessPrefix 33 1552 2428417 hN hmax (by decide) (by decide) ha he ht
  change (let n : ℚ := (witnessPrefix.card : ℚ) + 2
      (2428418 : ℚ) ≤ 1 / 12 * (27 * n ^ 4 - 190 * n ^ 3 + 471 * n ^ 2 - 500 * n + 216)) at hbound
  norm_num [hcard] at hbound

def family : Registration arena (type_of% (@last_coordinate_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨last_coordinate_le, rejected, rejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℚ) ≠ 1
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@last_coordinate_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder.last_coordinate_le.__information_unit
  realizationName := `Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => (d : ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder
