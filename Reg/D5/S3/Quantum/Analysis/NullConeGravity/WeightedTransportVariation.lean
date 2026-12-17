import D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Source-bound registration for the weighted transported integral. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open MeasureTheory Filter
open scoped Topology

universe u v

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℝ → ℝ)
    (fun _ => TransportPoint) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ φ point => weightedTest φ point) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ φ : ℝ → ℝ,
      let observe := R.readout () φ
      ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsFiniteMeasure μ] (l : Filter ι)
        (φ' : ℝ → ℝ) (z m a d : Ω → ℝ)
        (a₀ d₀ : ι → Ω → ℝ) (τ e : ι → ℝ) (M F L A D : ℝ),
        Measurable φ → Measurable φ' → Measurable z → Measurable m →
        Integrable a μ → Integrable d μ →
        (∀ i, Measurable (a₀ i)) → (∀ i, Measurable (d₀ i)) →
        (0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ L ∧ 0 ≤ A ∧ 0 ≤ D) →
        (∀ᵐ x ∂μ, |m x| ≤ M ∧ |φ (z x)| ≤ F ∧ |φ' (z x)| ≤ L) →
        (∀ i, ∀ᵐ x ∂μ, |a₀ i x| ≤ A ∧ |d₀ i x| ≤ D) →
        (∀ i, τ i ≠ 0) →
        (∀ i, 0 ≤ e i) →
        (∀ i, ∀ᵐ x ∂μ, |φ (z x + τ i * a₀ i x) - φ (z x) -
          τ i * (φ' (z x) * a₀ i x)| ≤ |τ i| * e i) →
        Tendsto τ l (𝓝 0) → Tendsto e l (𝓝 0) →
        Tendsto (fun i => ∫ x, |a₀ i x - a x| ∂μ) l (𝓝 0) →
        Tendsto (fun i => ∫ x, |d₀ i x - d x| ∂μ) l (𝓝 0) →
        let Q := fun i => ((∫ x, observe ⟨τ i,z x,a₀ i x,m x,d₀ i x⟩ ∂μ) -
          ∫ x, φ (z x) * m x ∂μ) / τ i
        let Q' := ∫ x, m x * φ' (z x) * a x + φ (z x) * d x ∂μ
        (∀ i, |Q i - Q'| ≤
          (μ Set.univ).toReal * (M * e i + D * (|τ i| * (L * A + e i))) +
            M * L * (∫ x, |a₀ i x - a x| ∂μ) +
            F * (∫ x, |d₀ i x - d x| ∂μ)) ∧
        Tendsto Q l (𝓝 Q')

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro h
  let μ : Measure (ULift.{u} Unit) := Measure.dirac ⟨()⟩
  let l : Filter (ULift.{v} ℕ) := Filter.map ULift.up atTop
  let τ : ULift.{v} ℕ → ℝ := fun n => 1 / ((n.down : ℝ) + 1)
  have hτ : Tendsto τ l (𝓝 0) := by
    rw [show l = Filter.map ULift.up atTop from rfl, tendsto_map'_iff]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hbad := h (fun _ => (1 : ℝ)) μ l (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1) τ (fun _ => 0)
    1 1 0 0 1 measurable_const measurable_const measurable_const measurable_const
    (integrable_const 0) (integrable_const 1) (fun _ => measurable_const)
    (fun _ => measurable_const) (by norm_num) (by simp) (by simp)
    (by intro i; dsimp [τ]; positivity) (by simp) (by simp)
    hτ tendsto_const_nhds (by simp)
    (by simp)
  have hzero := hbad.1 ⟨0⟩
  norm_num [erased, realize, μ, τ] at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fun _ => 1, ⟨1,0,0,1,0⟩, ⟨1,0,0,1,1⟩, ?_⟩
  change weightedTest (fun _ => 1) ⟨1,0,0,1,0⟩ ≠ weightedTest (fun _ => 1) ⟨1,0,0,1,1⟩
  norm_num [weightedTest]

def source : Registration arena.{u,v} (type_of% @weighted_transport_first_variation.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨weighted_transport_first_variation, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_transport_first_variation.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation.weighted_transport_first_variation.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ φ point => weightedTest φ point) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation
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
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation
