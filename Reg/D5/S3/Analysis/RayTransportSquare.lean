import D5.S3.Analysis.RayTransportSquare
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration of the averaged transport integral, with a one-label witness. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace Reg.D5.S3.Analysis.RayTransportSquare

open _root_.Omega
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature RayLabelSpace.{u}
    (fun p => Measure p.Label × ℝ × ℝ × (p.Label → ℝ → ℝ)) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p x => rayTransportReadout p x) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R :=
    ∀ p : RayLabelSpace.{u},
      let observe := R.readout () p
      ∀ (μ : Measure p.Label) [μ.IsOpenPosMeasure] (a b : ℝ) (q : p.Label → ℝ → ℝ),
        (∀ x, Continuous (q x)) →
        Continuous (fun x => ∫ t in a..b, q x t) →
        Integrable (fun x => (∫ t in a..b, q x t) ^ 2) μ →
        observe (μ, a, b, q) = -(1 / 4 : ℝ) * (∫ x, (∫ t in a..b, q x t) ^ 2 ∂μ) ∧
          (observe (μ, a, b, q) = 0 ↔ ∀ x, (∫ t in a..b, q x t) = 0)

private abbrev Label := ULift.{u} Unit

private instance : TopologicalSpace Label.{u} := ⊥

private instance : MeasurableSpace Label.{u} := ⊤

private abbrev sample : RayLabelSpace.{u} where
  Label := Label.{u}

private abbrev label : Label.{u} := ⟨()⟩

private abbrev μ₀ : Measure Label.{u} := Measure.dirac label

private instance : μ₀.{u}.IsOpenPosMeasure where
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    have hl : label ∈ U := (Subsingleton.elim x label) ▸ hx
    have hm : MeasurableSet U := trivial
    rw [Measure.dirac_apply' _ hm, Set.indicator_of_mem hl]
    exact one_ne_zero

private theorem sample_square_integrable (c : ℝ) :
    Integrable (fun _ : Label.{u} => (∫ _ in (0 : ℝ)..1, c) ^ 2) μ₀ := by
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
    (integrable_const (μ := μ₀.{u}) (c ^ 2))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  have hc : Continuous (fun _ : Label.{u} => ∫ _ in (0 : ℝ)..1, (1 : ℝ)) :=
    continuous_const
  have hz := ((law sample μ₀ 0 1 (fun _ _ => 1) (fun _ => continuous_const) hc
    (sample_square_integrable 1)).2.mp rfl) label
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, one_ne_zero] using hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  have hc : Continuous (fun _ : Label.{u} => ∫ _ in (0 : ℝ)..1, (1 : ℝ)) :=
    continuous_const
  have h := (ray_transport_readout_eq_neg_square_and_zero_iff sample μ₀ 0 1 (fun _ _ => 1)
    (fun _ => continuous_const) hc (sample_square_integrable 1)).1
  have hzero : rayTransportReadout sample (μ₀.{u}, (0 : ℝ), (1 : ℝ), fun _ _ => 0) = 0 := by
    simp [rayTransportReadout]
  refine ⟨sample, (μ₀, 0, 1, fun _ _ => 1),
    (μ₀, 0, 1, fun _ _ => 0), ?_⟩
  change rayTransportReadout sample (μ₀.{u}, (0 : ℝ), (1 : ℝ), fun _ _ => 1) ≠
    rayTransportReadout sample (μ₀.{u}, (0 : ℝ), (1 : ℝ), fun _ _ => 0)
  rw [h, hzero]
  norm_num [intervalIntegral.integral_const, integral_const, μ₀]

def source :
    Registration arena.{u} (type_of% @ray_transport_readout_eq_neg_square_and_zero_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ray_transport_readout_eq_neg_square_and_zero_iff.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ray_transport_readout_eq_neg_square_and_zero_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Omega.ray_transport_readout_eq_neg_square_and_zero_iff.__information_unit
  realizationName := `Reg.D5.S3.Analysis.RayTransportSquare.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => rayTransportReadout p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.RayTransportSquare
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.RayTransportSquare
