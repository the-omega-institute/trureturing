import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Polygons.ThinRings.VertexCounts
import Reg.D5.S3.Geometry.Polygons.MehrdadThinRing
import Mathlib.Analysis.Convex.Extreme

namespace Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MehrdadThinRing

noncomputable section

open _root_.Reg.D5.S3.Geometry.Polygons.MehrdadThinRing

private def rejected : Realization Sector.signature :=
  realize Sector.signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem hull_zero : hull 0 = {(0, 0)} := by
  have h : directions 0 = ∅ := by decide
  simp [hull, h, embed]

private theorem embed_away_outside : embed (1, 0) ∉ hull 0 := by
  simp [hull_zero, embed]


-- Source readout for MehrdadThinRing.vertex_counts.
namespace Counts

abbrev arena : Arena where
  signature := Sector.signature
  Law R := ∀ {n : ℕ} {p : ℤ × ℤ}, embed p ∈ (hull n).extremePoints ℝ →
    R.readout () n p = 2 * n * n + 2 * n + 1 ∧
    (hullNeighbors (hull n) n p).card = 2 * n * n + 2 * n + 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨p, hp⟩ := exists_lattice_vertex 1
  exact (by decide : (0 : ℕ) ≠ 5) (law hp).1

def binding : Registration arena (type_of% @_root_.MehrdadThinRing.vertex_counts) where
  actual := Sector.actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadThinRing.vertex_counts, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    Sector.actual rejected rejected_law
  dependence := Sector.binding.dependence

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadThinRing.vertex_counts) (Realization Sector.signature) Unit Unit := {
  unitName := `MehrdadThinRing.vertex_counts.«Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts/Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts.Counts.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts.Counts.binding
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
    owner := `D5.S3.Geometry.Polygons.ThinRings.VertexCounts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Counts

-- Source readout for MehrdadThinRing.vertex_mem_ring.
namespace RingMembership

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ × ℤ) (fun _ => ℝ × ℝ)

def readout (_ : Unit) (_ : Unit) (p : ℤ × ℤ) : ℝ × ℝ := embed p

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {p : ℤ × ℤ}, R.readout () () p ∈ (hull n).extremePoints ℝ →
    p ∈ ring (hull n) n

private theorem rejected_law : ¬ arena.Law RingMembership.rejected := by
  intro law
  obtain ⟨p, hp⟩ := exists_lattice_vertex 0
  have hzero : embed p = (0, 0) := by
    simpa [hull_zero] using extremePoints_subset hp
  have hp' : ((0, 0) : ℝ × ℝ) ∈ (hull 0).extremePoints ℝ := hzero ▸ hp
  exact embed_away_outside (law (p := (1, 0)) hp').1

def binding : Registration arena (type_of% @_root_.MehrdadThinRing.vertex_mem_ring) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadThinRing.vertex_mem_ring, RingMembership.rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual RingMembership.rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), (0, 0), (1, 0), ?_⟩
    intro h
    have hx := congrArg Prod.fst (show embed (0, 0) = embed (1, 0) from h)
    norm_num [embed] at hx

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadThinRing.vertex_mem_ring) (Realization signature) Unit Unit := {
  unitName := `MehrdadThinRing.vertex_mem_ring.«Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts/Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts.RingMembership.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts.RingMembership.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.ThinRings.VertexCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end RingMembership

-- Source readout for MehrdadThinRing.exists_lattice_vertex.
namespace VertexExistence

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ × ℤ) (fun _ => ℝ × ℝ)

def readout (_ : Unit) (_ : Unit) (p : ℤ × ℤ) : ℝ × ℝ := embed p

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => embed (1, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, ∃ p : ℤ × ℤ, R.readout () () p ∈ (hull n).extremePoints ℝ

private theorem rejected_law : ¬ arena.Law VertexExistence.rejected := by
  intro law
  obtain ⟨_, hp⟩ := law 0
  exact embed_away_outside (extremePoints_subset hp)

def binding : Registration arena (type_of% @_root_.MehrdadThinRing.exists_lattice_vertex) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadThinRing.exists_lattice_vertex, VertexExistence.rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual VertexExistence.rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), (0, 0), (1, 0), ?_⟩
    intro h
    have hx := congrArg Prod.fst (show embed (0, 0) = embed (1, 0) from h)
    norm_num [embed] at hx

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadThinRing.exists_lattice_vertex) (Realization signature) Unit Unit := {
  unitName := `MehrdadThinRing.exists_lattice_vertex.«Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts/Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts.VertexExistence.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts.VertexExistence.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.ThinRings.VertexCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end VertexExistence

end
end Reg.D5.S3.Geometry.Polygons.ThinRings.VertexCounts
