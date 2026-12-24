import D5.S3.Combinatorics.Polycubes.BalancedFillProbe
import Reg.D5.S3.Combinatorics.Polycubes.OrderedFillProbe

/-! Readout of the radius at which the full parity grid is optimized. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.BalancedFillProbe

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.BalancedFillProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := OrderedFillProbe.probeArena.signature

private abbrev probeArena : Arena where
  signature := signature
  Law T := ∀ {d k : ℕ} {left right : Fin d → ℕ} (e : Fin k ≃ Axis left right)
    (_ : Monotone (marginGap left right ∘ e)) (D r : ℕ)
    (hA : (signFamily left right D).Nonempty) (_ : (bilateralAxes left right).card ≤ D),
    ∃ t : Axis left right → Fin (r+1),
      (∀ i, 0 ≤ alignedCoordinate t i) ∧ Monotone (alignedCoordinate t ∘ e) ∧
      (∀ i j, marginGap left right i = marginGap left right j →
        alignedCoordinate t j ≤ alignedCoordinate t i + 2) ∧
      probeMin (signFamily left right D) hA t =
        gridLevel (signFamily left right D) hA (T.readout () () r) ∧
      ∀ n, AttainableBy left right (r+1) D n ↔
        (2 : ℤ)*(r+1)*D + probeMin (signFamily left right D) hA t ≤
          2*n+(bilateralAxes left right).card*(r : ℤ)

private theorem zero_rejected : ¬ probeArena.Law OrderedFillProbe.zeroRadius := by
  intro law
  apply OrderedFillProbe.zero_rejected
  intro d k left right e he D r hA hk
  obtain ⟨t, hpos, hordered, _, hscore, htime⟩ := law e he D r hA hk
  exact ⟨t, hpos, hordered, hscore, htime⟩

def probeFamily : Registration probeArena (type_of% @balanced_fill_probe) where
  actual := OrderedFillProbe.probeFamily.actual
  bridge := Iff.rfl
  variation := ⟨@balanced_fill_probe, OrderedFillProbe.zeroRadius, zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_rejected
  dependence := OrderedFillProbe.probeFamily.dependence

def probeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_fill_probe) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.BalancedFillProbe.balanced_fill_probe "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BalancedFillProbe.probeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨probeArena⟩
  objectArena := .source ⟨probeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source probeArena ⟨probeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BalancedFillProbe
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Combinatorics.Polycubes.BalancedFillProbe
