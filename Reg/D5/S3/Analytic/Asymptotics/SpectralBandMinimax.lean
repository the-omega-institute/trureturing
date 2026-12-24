import D5.S3.Analytic.Asymptotics.SpectralBandMinimax
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the band-edge cosine loss. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralBandMinimax
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe v

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralBandMinimax

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ b => Real.cos b) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def bandLaw (A : Realization signature) : Prop :=
  ∀ {ι : Type v} [Fintype ι] (b S R : ℝ),
    0 < b → b < Real.pi → 0 ≤ S → 0 ≤ R →
    ((1 - Real.cos (b / 2)) / (1 - Real.cos b)) * S ≤ R →
    ∀ (w u : ι → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, |u i| ≤ b) →
    let D := 1 - A.readout () () b
    let d := 1 - Real.cos (b / 2)
    let c := d / D
    let Lfull := ∑ i, w i * (1 - Real.cos (u i))
    let Lhalf := ∑ i, w i * (1 - Real.cos (u i / 2))
    let E := max ((R - c * S) / (1 + c)) (max (S - D) (R - d))
    Lhalf ≤ c * Lfull ∧
      E ≤ max |Lfull - S| |Lhalf - R| ∧
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ max |p * D - S| |p * d - R| = E

private abbrev arena : Arena := ⟨signature, bandLaw.{v}⟩

private theorem erased_fails : ¬ (arena.{v}).Law erased := by
  intro law
  have h0 : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have bad := (law (ι := ULift.{v} Unit) (Real.pi / 2) 0 0
    h0 hpi le_rfl le_rfl (by simp) (fun _ => 1) (fun _ => Real.pi / 2)
    (by simp) (by simp) (by intro; simp [abs_of_pos h0])).1
  simp [erased, realize] at bad
  have hc : Real.cos (Real.pi / 2 / 2) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  rw [Real.cos_zero] at hc
  linarith

def source : Registration arena.{v} (type_of% @spectral_band_minimax.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_band_minimax.{v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Real.pi, ?_⟩
    change Real.cos 0 ≠ Real.cos Real.pi
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_band_minimax.{v}) (Realization signature) Unit Unit where
  unitName :=
    `SpectralBandMinimax.spectral_band_minimax.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralBandMinimax.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => Real.cos b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralBandMinimax
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralBandMinimax
