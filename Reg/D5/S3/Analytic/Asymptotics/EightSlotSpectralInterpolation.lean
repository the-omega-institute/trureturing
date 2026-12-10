import D5.S3.Analytic.Asymptotics.EightSlotSpectralInterpolation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The real inverse Fourier coefficient is the grid weight. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.EightSlotSpectralInterpolation
open LeanInformationAudit
open scoped BigOperators ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Asymptotics.EightSlotSpectralInterpolation

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => z.re) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def gridLaw (R : Realization signature) : Prop :=
  ∀ a : ZMod 8 → ℝ, a 0 = 1 → (∀ j, a (-j) = a j) →
    let realPart := fun z : ℂ => R.readout () () z
    let w := fun k : ZMod 8 => realPart (𝓕⁻ (fun j => (a j : ℂ)) k)
    let fits := fun v : ZMod 8 → ℝ =>
      ∀ j : ZMod 8, (∑ k : ZMod 8, ZMod.stdAddChar (j*k) * (v k : ℂ)) = a j
    (∑ k, w k = 1) ∧ fits w ∧
    (∀ v, fits v → v = w) ∧
    ((∀ k, 0 ≤ w k) ↔ ∃ v, (∀ k, 0 ≤ v k) ∧ (∑ k, v k = 1) ∧ fits v) ∧
    ∀ k, (1 - ∑ j ∈ Finset.univ.erase (0 : ZMod 8), |a j|) / 8 ≤ w k

private abbrev arena : Arena := ⟨signature, gridLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law (fun _ => 1) rfl (fun _ => rfl)).1
  norm_num [erased, realize] at h

def source : Registration arena (type_of% @eight_slot_spectral_interpolation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eight_slot_spectral_interpolation, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℂ).re ≠ (1 : ℂ).re
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eight_slot_spectral_interpolation) (Realization signature) Unit Unit where
  unitName := `EightSlotSpectralInterpolation.eight_slot_spectral_interpolation.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.EightSlotSpectralInterpolation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.EightSlotSpectralInterpolation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.EightSlotSpectralInterpolation
