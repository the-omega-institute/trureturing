import D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The loss spectrum observes the original parity-grid score. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum

open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowSharpness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Set

noncomputable section

private abbrev scoreSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def actual : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

private def shifted : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ) + 1) (fun e => nomatch e)

private abbrev scoreArena : Arena where
  signature := scoreSignature
  Law T := ∀ r : ℕ,
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      ∃ x ∈ (realScoreBox r).extremePoints ℝ, (∀ y ∈ realScoreBox r, y none ≤ x none) ∧
        x none -
          T.readout () () (gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS r) =
          if r = 1 then 0 else
            (![0, 5 / 3, 4 / 3, 1, 2 / 3, 7 / 3] : Fin 6 → ℝ)
              ⟨r % 6, Nat.mod_lt _ (by decide)⟩

private theorem shifted_rejected : ¬ scoreArena.Law shifted := by
  intro h
  obtain ⟨hs, x, hx, hxmax, hbad⟩ := h 0
  obtain ⟨ht, y, hy, hymax, hreal, hgrid⟩ := original_rectangle_optima 0
  have hsame : x none = y none := le_antisymm
    (hymax x (mem_extremePoints_iff_left.mp hx).1)
    (hxmax y (mem_extremePoints_iff_left.mp hy).1)
  have hxzero : x none = 0 := by rw [hsame, hreal]; norm_num
  have hpzero : gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hs 0 = 0 := by
    norm_num at hgrid
    exact hgrid
  norm_num [shifted, scoreSignature, realize, hxzero, hpzero] at hbad

def scoreFamily : Registration scoreArena (type_of% @original_rectangle_loss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@original_rectangle_loss, shifted, shifted_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, scoreSignature, realize]⟩

def scoreRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@original_rectangle_loss) (Realization scoreSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum.original_rectangle_loss.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum.scoreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scoreArena⟩
  objectArena := .source ⟨scoreArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scoreArena ⟨scoreFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum
