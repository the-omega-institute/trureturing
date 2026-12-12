import D5.S3.Geometry.Polygons.Roldan.Main
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.Polygons.Roldan

open _root_.D5.S3.Geometry.Polygons.Roldan (roldan_three_piece_defect_minimum)
open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice (Pieces)
open _root_.D5.S3.Geometry.Polygons.Roldan.Defect (candidate source_floor spread)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)

/-- The candidate minimum measured in unit lattice triangles. -/
def actual : Realization signature :=
  realize signature (fun _ _ n => candidate n (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ) / 2)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 7) (fun e => nomatch e)

/-- Vary the candidate while preserving the source telescope and attainable defects. -/
def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (_hn : 2 ≤ n),
    let _k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    IsLeast
      {d : ℤ | ∃ p : Pieces, p.Partitions n ∧ p.Noncongruent ∧
        spread p.first.card p.second.card p.third.card = d}
      (R.readout () () n)

private theorem actual_two : actual.readout () () 2 = 6 := by
  change candidate 2 (⌊(2 : ℝ) * Real.sqrt 3⌋₊ : ℕ) / 2 = 6
  rw [show ⌊(2 : ℝ) * Real.sqrt 3⌋₊ = Nat.sqrt (3 * 2 ^ 2) from source_floor 2,
    ← Nat.eq_sqrt'.2 (show 3 ^ 2 ≤ 3 * 2 ^ 2 ∧ 3 * 2 ^ 2 < (3 + 1) ^ 2 by decide)]
  decide

private theorem actual_three : actual.readout () () 3 = 8 := by
  change candidate 3 (⌊(3 : ℝ) * Real.sqrt 3⌋₊ : ℕ) / 2 = 8
  rw [show ⌊(3 : ℝ) * Real.sqrt 3⌋₊ = Nat.sqrt (3 * 3 ^ 2) from source_floor 3,
    ← Nat.eq_sqrt'.2 (show 5 ^ 2 ≤ 3 * 3 ^ 2 ∧ 3 * 3 ^ 2 < (5 + 1) ^ 2 by decide)]
  decide

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hactual : arena.Law actual := roldan_three_piece_defect_minimum
  have hone := hactual 2 (by decide)
  have hbad := h 2 (by decide)
  change IsLeast _ (actual.readout () () 2) at hone
  rw [actual_two] at hone
  have himpossible : (7 : ℤ) ≤ 6 := hbad.2 hone.1
  omega

def family : Registration arena (type_of% (@roldan_three_piece_defect_minimum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨roldan_three_piece_defect_minimum, rejected, rejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), (2 : ℕ), (3 : ℕ), ?_⟩
    change actual.readout () () 2 ≠ actual.readout () () 3
    rw [actual_two, actual_three]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@roldan_three_piece_defect_minimum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Polygons.Roldan.roldan_three_piece_defect_minimum.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.Roldan.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => candidate n (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ) / 2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.Roldan.Main
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Polygons.Roldan
