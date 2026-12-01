import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

open _root_.MehrdadSixBases

-- Source readout for MehrdadSixBases.six_bases_for_lattice_hull.
namespace ShellCertificate

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => List Point) (fun _ => ℕ)

def readout (_ : Unit) (_ : Unit) (l : List Point) : ℕ := l.length

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem facets_one : facets 1 (width 1) =
    [⟨-1, 0, 0⟩, ⟨1, 0, 3⟩, ⟨1, 1, 5⟩, ⟨-1, -1, -1⟩,
      ⟨0, 1, 3⟩, ⟨0, -1, 0⟩, ⟨-1, 1, 2⟩, ⟨1, -1, 2⟩,
      ⟨-1, 0, 0⟩, ⟨1, 0, 3⟩, ⟨0, -1, 0⟩, ⟨0, 1, 3⟩] := rfl

private theorem outside_one : ¬ Poly (facets 1 (width 1)) (1, -1) := by
  intro hp
  have h := hp ⟨0, -1, 0⟩ (by rw [facets_one]; simp)
  change (1 : ℤ) ≤ 0 at h
  omega

private theorem shell_one : LatticeShell (Poly (facets 1 (width 1))) 1 (1, 0) := by
  refine ⟨?_, fun h => outside_one (h (1, -1) ?_)⟩
  · intro f hf
    change f.a * 1 + f.b * 0 ≤ f.c
    rw [facets_one] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · change (((1 : ℤ) - 2 ≤ 1 ∧ 1 ≤ 1 + 2) ∧ (0 - 2 ≤ -1 ∧ -1 ≤ (0 : ℤ) + 2))
    decide

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), 1 ≤ n → n ≤ 6 →
    ∀ {K : Point → Prop}, (∀ q, K q ↔ Poly (facets n (width n)) q) →
    ∀ (p : Point), LatticeShell K n p →
    ∃ l : List Point, l.Nodup ∧ threshold n ≤ R.readout () () l ∧
      ∀ q, q ∈ l ↔ InBox n p q ∧ LatticeShell K n q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, hcount, _⟩ :=
    law 1 (by decide) (by decide) (fun _ => Iff.rfl) (1, 0) shell_one
  exact (by decide : ¬ threshold 1 ≤ 0) hcount

def binding : Registration arena (type_of% @_root_.MehrdadSixBases.six_bases_for_lattice_hull) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadSixBases.six_bases_for_lattice_hull, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), [], [(1, 0)], ?_⟩
    exact (by decide : (0 : ℕ) ≠ 1)

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadSixBases.six_bases_for_lattice_hull) (Realization signature) Unit Unit := {
  unitName := `MehrdadSixBases.six_bases_for_lattice_hull.«Reg.D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate/Reg.D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate.ShellCertificate.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate.ShellCertificate.binding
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
    owner := `D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end ShellCertificate

end
end Reg.D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate
