import D5.S3.Analytic.Asymptotics.SpectralWindowMinimax
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the band-edge cosine in the window certificate. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralWindowMinimax
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe v

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralWindowMinimax

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => Real.cos r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def windowLaw (R : Realization signature) : Prop :=
  ∀ {ι : Type v} [Fintype ι] (w u : ι → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, |u i| ≤ 1) →
    let D := fun r : ℝ => 1 - R.readout () () r
    let L := fun r : ℝ => ∑ i, w i * (1 - Real.cos (r * u i))
    (∀ r, 0 ≤ r → r ≤ Real.pi → 0 ≤ L r ∧ L r ≤ D r) ∧
    (∀ s t, 0 < s → s ≤ t → t ≤ Real.pi → L s * D t ≤ L t * D s) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∃ wEdge uEdge : Fin 2 → ℝ, (∀ i, 0 ≤ wEdge i) ∧
        (∑ i, wEdge i = 1) ∧ (∀ i, |uEdge i| ≤ 1) ∧
        (∀ r : ℝ, (∑ i, wEdge i * (1 - Real.cos (r * uEdge i))) = p * D r)) ∧
    (∀ (A : ℝ → ℝ) (s t p e : ℝ),
      0 < s → s ≤ t → t ≤ Real.pi → 0 ≤ p → p ≤ 1 → 0 ≤ e →
      A s - p * D s = e → A t - p * D t = -e →
      e ≤ max |L s - A s| |L t - A t| ∧
        max |p * D s - A s| |p * D t - A t| = e)

private abbrev arena : Arena := ⟨signature, windowLaw.{v}⟩

private theorem erased_fails : ¬ (arena.{v}).Law erased := by
  intro law
  have cap := ((law (ι := ULift.{v} Unit) (fun _ => 1) (fun _ => 1)
    (by simp) (by simp) (by intro; norm_num)).1 Real.pi Real.pi_pos.le le_rfl).2
  norm_num [erased, realize] at cap

def source : Registration arena.{v} (type_of% @spectral_window_minimax.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_window_minimax.{v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Real.pi, ?_⟩
    change Real.cos 0 ≠ Real.cos Real.pi
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_window_minimax.{v}) (Realization signature) Unit Unit where
  unitName := `SpectralWindowMinimax.spectral_window_minimax.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralWindowMinimax.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => Real.cos r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralWindowMinimax
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value",
        "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralWindowMinimax
