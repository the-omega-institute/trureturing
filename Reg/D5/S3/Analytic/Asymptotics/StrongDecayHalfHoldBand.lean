import D5.S3.Analytic.Asymptotics.StrongDecayHalfHoldBand
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The cosine of the phase radius is the support readout. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.StrongDecayHalfHoldBand
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.StrongDecayHalfHoldBand

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.cos x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def bandLaw (R : Realization signature) : Prop :=
  ∀ s h : ℝ, 0 < s → 3*s^2 ≤ 1 → 0 ≤ h → h ≤ Real.pi →
    let c := R.readout () () h
    let edge := (s^2+2*s-1)/(2*(1-s))
    (∀ {ι : Type u} [Fintype ι] (w f : ι → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i, w i = 1) → (∀ i, |f i| ≤ h) →
      phaseReturn w f 1 = s^2 → phaseReturn w f 2 = s^4 →
      c ≤ edge ∧ (c = edge →
        (∑ i, w i * Real.cos (f i)) = s ∧ (∑ i, w i * Real.sin (f i)) = 0 ∧
        (∑ i, w i * Real.cos (2*f i)) = -s^2 ∧ (∑ i, w i * Real.sin (2*f i)) = 0 ∧
        ∀ i, 0 < w i → Real.cos (f i) = 1 ∨ Real.cos (f i) = c)) ∧
    (c ≤ edge → ∃ w f : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, |f i| ≤ h) ∧ phaseReturn w f 1 = s^2 ∧ phaseReturn w f 2 = s^4)

private abbrev arena : Arena := ⟨signature, bandLaw.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro law
  obtain ⟨w, f, _, hw, hf, hp, _⟩ := (law (1/2) 0 (by norm_num) (by norm_num)
    le_rfl Real.pi_pos.le).2 (by norm_num [erased, realize])
  have hf0 (i : Fin 3) : f i = 0 := by
    have h := abs_le.mp (hf i)
    linarith
  norm_num [phaseReturn, hf0, hw] at hp

def source : Registration arena.{u} (type_of% @strong_decay_half_hold_band.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strong_decay_half_hold_band.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Real.pi, ?_⟩
    change Real.cos 0 ≠ Real.cos Real.pi
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strong_decay_half_hold_band.{u}) (Realization signature) Unit Unit where
  unitName := `StrongDecayHalfHoldBand.strong_decay_half_hold_band.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.StrongDecayHalfHoldBand.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.cos x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.StrongDecayHalfHoldBand
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.StrongDecayHalfHoldBand
