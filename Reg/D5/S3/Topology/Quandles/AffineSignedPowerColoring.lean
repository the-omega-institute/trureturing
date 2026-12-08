import D5.S3.Topology.Quandles.AffineSignedPowerColoring
import Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum

namespace Reg.D5.S3.Topology.Quandles.AffineSignedPowerColoring

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.QuandleMarkovColoring
open _root_.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum
open _root_.D5.S3.Topology.Quandles.AffineSignedPowerColoring
open Reg.D5.S3.Topology.Quandles.AffineClosedColoringSpectrum.CountEquality
  (signature actual rejected dependence)

noncomputable section

universe u v

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [Finite K] [Module.Finite K V] (t : V ≃ₗ[K] V) (k : ℤ),
    letI := affineQuandle t
    letI : Finite V := Module.finite_of_finite K
    R.readout () () (coloringCount V ⟨⟨2, by decide⟩, generator ^ k⟩)
      (if k = 0 then Nat.card K ^ (2 * Module.finrank K V) else closedCount t k.natAbs)

private theorem rejection : ¬ arena.{u,v}.Law rejected := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact h (LinearEquiv.refl (ULift.{u} (ZMod 2)) (ULift.{v} (ZMod 2))) 0

def evidence : Registration arena.{u,v} (type_of% (@coloring_count_zpow.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coloring_count_zpow.{u,v}, rejected, rejection⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law
    actual rejected rejection
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coloring_count_zpow.{u,v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.Quandles.AffineSignedPowerColoring.unit
  realizationName := `Reg.D5.S3.Topology.Quandles.AffineSignedPowerColoring.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨evidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n expected => n = expected) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Quandles.AffineSignedPowerColoring
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Topology.Quandles.AffineSignedPowerColoring
