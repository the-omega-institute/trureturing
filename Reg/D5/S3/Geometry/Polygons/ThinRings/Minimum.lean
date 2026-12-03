import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Polygons.ThinRings.Minimum
import D5.S3.Geometry.Polygons.ThinRings.VertexCounts
import Reg.D5.S3.Geometry.Polygons.MehrdadThinRing

namespace Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MehrdadThinRing

noncomputable section

open _root_.MehrdadAllRadii
open _root_.Reg.D5.S3.Geometry.Polygons.MehrdadThinRing

private def rejected : Realization Sector.signature :=
  realize Sector.signature (fun _ _ _ => 0) (fun e => nomatch e)

-- Source readout for MehrdadAllRadii.thin_ring_lower.
namespace Lower

abbrev arena : Arena where
  signature := Sector.signature
  Law R := ∀ {n : ℕ}, 1 ≤ n → ∀ {p : ℤ × ℤ}, p ∈ ring (hull n) n →
    2 * n * n + 2 * n + 1 ≤ R.readout () n p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨p, hp⟩ := exists_lattice_vertex 1
  exact (by decide : ¬ 5 ≤ 0) (law (n := 1) (by decide) (vertex_mem_ring hp))

def binding : Registration arena (type_of% @_root_.MehrdadAllRadii.thin_ring_lower) where
  actual := Sector.actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadAllRadii.thin_ring_lower, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    Sector.actual rejected rejected_law
  dependence := Sector.binding.dependence

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadAllRadii.thin_ring_lower) (Realization Sector.signature) Unit Unit := {
  unitName := `MehrdadAllRadii.thin_ring_lower.«Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum/Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum.Lower.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum.Lower.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize Sector.signature Sector.readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.ThinRings.Minimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Lower

-- Source readout for MehrdadAllRadii.thin_ring_minimum.
namespace Attainment

abbrev arena : Arena where
  signature := Sector.signature
  Law R := ∀ {n : ℕ}, 1 ≤ n →
    (∀ p ∈ ring (hull n) n,
      2 * n * n + 2 * n + 1 ≤ (neighbors (hull n) n p).card) ∧
    ∃ p ∈ ring (hull n) n, embed p ∈ (hull n).extremePoints ℝ ∧
      R.readout () n p = 2 * n * n + 2 * n + 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, hcount⟩ := (law (n := 1) (by decide)).2
  exact (by decide : (0 : ℕ) ≠ 5) hcount

def binding : Registration arena (type_of% @_root_.MehrdadAllRadii.thin_ring_minimum) where
  actual := Sector.actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadAllRadii.thin_ring_minimum, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    Sector.actual rejected rejected_law
  dependence := Sector.binding.dependence

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadAllRadii.thin_ring_minimum) (Realization Sector.signature) Unit Unit := {
  unitName := `MehrdadAllRadii.thin_ring_minimum.«Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum/Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum.Attainment.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum.Attainment.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize Sector.signature Sector.readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.ThinRings.Minimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Attainment

end
end Reg.D5.S3.Geometry.Polygons.ThinRings.Minimum
