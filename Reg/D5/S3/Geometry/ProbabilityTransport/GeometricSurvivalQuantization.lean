import D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the dependence of the radius on the ratio and of the error bound on the cap. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization

open _root_.CostTransport.GeometricSurvivalQuantization
open _root_.CostTransport.GlobalSurvivalQuantization
open _root_.CostTransport.ReciprocalMomentCorrection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped NNReal

noncomputable section

private abbrev radiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def radiusActual : Realization radiusSignature :=
  realize radiusSignature (fun _ _ q => q) (fun a => nomatch a)

private def radiusRejected : Realization radiusSignature :=
  realize radiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev radiusArena : Arena where
  signature := radiusSignature
  Law O := ∀ {a q : ℝ}, 0 < a → 1 < q → ∀ (n : ℕ)
    (v : Fin n → ℝ), (∀ i, 0 < v i) →
    ∃ w ∈ Icc a (a*q^(2*n)), ∀ i, 1-1/(O.readout () () q) ≤ cost w (v i)

private theorem radius_rejected : ¬ radiusArena.Law radiusRejected := by
  intro law
  obtain ⟨w, hw, hall⟩ := law (a := 1) (q := 2) (by norm_num) (by norm_num)
    1 (fun _ => 1) (by intro; norm_num)
  have hlow : (1 : ℝ) ≤ w := hw.1
  have hp : 0 < w := zero_lt_one.trans_le hlow
  have bad := hall 0
  change (1 : ℝ) - 1/0 ≤ cost w 1 at bad
  rw [div_zero, sub_zero, cost, max_eq_left hlow, abs_of_nonneg (sub_nonneg.mpr hlow)] at bad
  have impossible := (le_div_iff₀ hp).mp bad
  linarith

private abbrev stabilitySignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ≥0) (fun _ => ℝ≥0)

private def stabilityActual : Realization stabilitySignature :=
  realize stabilitySignature (fun _ _ cap => cap) (fun a => nomatch a)

private def stabilityRejected : Realization stabilitySignature :=
  realize stabilitySignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev stabilityArena : Arena where
  signature := stabilitySignature
  Law O := ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] {a q : ℝ},
    0 < a → 1 < q → ∀ (n : ℕ), (∀ᵐ w ∂μ, a ≤ w) → ∀ (Δ : ℝ≥0)
    (d pos neg : ℝ), (feasible μ Δ d pos neg).Nonempty →
    ∀ (R : ℝ → ℝ) {M : ℝ}, (∀ t, 0 ≤ t → |R t| ≤ M) →
    let B := a * q ^ (2 * (n + 1))
    let Q := quantize q n a
    let ν := μ.map Q
    let sites := Finset.univ.image (fun i : Fin (n + 1) => a * q ^ (2 * (i : ℕ) + 1))
    Measurable Q ∧
    (∀ w ∈ Icc a B, cost w (Q w) ≤ 1 - 1 / q) ∧
    ν = ∑ v ∈ sites, μ (Q ⁻¹' {v}) • Measure.dirac v ∧
    |sInf (errors μ Δ d pos neg R) - sInf (errors ν Δ d pos neg R)| ≤
      (O.readout () () Δ : ℝ) * ((1 - 1 / q) * μ.real (Icc a B) + μ.real (Ioi B))

private theorem dirac_feasible (w : ℝ) :
    (fun _ : ℝ => (1 : ℝ)) ∈ feasible (Measure.dirac w) 1 1 1 0 := by
  simp [feasible, integral_dirac]

private def cutoffResidual (t : ℝ) : ℝ := -max (1 - t / 4) 0

private theorem stability_rejected : ¬ stabilityArena.Law stabilityRejected := by
  intro law
  let μ := Measure.dirac (4 : ℝ)
  let ν := Measure.dirac (2 : ℝ)
  have hμ : ∀ᵐ w ∂μ, (1 : ℝ) ≤ w := by norm_num [μ, ae_dirac_eq]
  have hR (t : ℝ) (ht : 0 ≤ t) : |cutoffResidual t| ≤ 1 := by
    rw [cutoffResidual, abs_neg, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_one
  obtain ⟨hQ, _, _, hb⟩ := law μ (a := 1) (q := 2) (by norm_num) (by norm_num) 0 hμ
    1 1 1 0 ⟨_, dirac_feasible 4⟩ cutoffResidual hR
  have hν : μ.map (quantize 2 0 1) = ν := by
    change (Measure.dirac (4 : ℝ)).map (quantize 2 0 1) = Measure.dirac 2
    rw [Measure.map_dirac' hQ]
    congr 1
    norm_num [quantize]
  change |sInf (errors μ 1 1 1 0 cutoffResidual) -
    sInf (errors (μ.map (quantize 2 0 1)) 1 1 1 0 cutoffResidual)| ≤
      (0 : ℝ) * _ at hb
  rw [hν, zero_mul] at hb
  have zero_error : sInf (errors μ 1 1 1 0 cutoffResidual) = 0 := by
    have he : errors μ 1 1 1 0 cutoffResidual = {0} := by
      ext E
      constructor
      · rintro ⟨f, hf, rfl⟩
        have hf4 : f 4 = 1 := by simpa [μ, integral_dirac] using hf.2.2.1
        have img : ((fun t => |cutoffResidual t + correction μ f t|) '' Ici 0) = {0} := by
          ext e
          simp [cutoffResidual, correction, μ, integral_dirac, hf4]
        change sSup ((fun t => |cutoffResidual t + correction μ f t|) '' Ici 0) ∈ {0}
        simp [img]
      · intro h
        have : E = 0 := Set.mem_singleton_iff.mp h
        subst E
        refine ⟨fun _ => 1, dirac_feasible 4, ?_⟩
        have img : ((fun t => |cutoffResidual t + correction μ (fun _ => 1) t|) '' Ici 0) =
            {0} := by
          ext e
          simp [cutoffResidual, correction, μ, integral_dirac]
        change sSup ((fun t => |cutoffResidual t + correction μ (fun _ => 1) t|) '' Ici 0) = 0
        simp [img]
    simp [he]
  have positive_error : (1/2 : ℝ) ≤ sInf (errors ν 1 1 1 0 cutoffResidual) := by
    apply le_csInf (s := errors ν 1 1 1 0 cutoffResidual) ⟨_, _, dirac_feasible 2, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf2 : f 2 = 1 := by simpa [ν, integral_dirac] using hf.2.2.1
    change (1/2 : ℝ) ≤ sSup ((fun t => |cutoffResidual t + correction ν f t|) '' Ici 0)
    apply le_csSup
    · refine ⟨2, ?_⟩
      rintro _ ⟨t, (ht : 0 ≤ t), rfl⟩
      have hk : |max (1 - t / 2) 0| ≤ 1 := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) zero_le_one
      simpa [correction, ν, integral_dirac, hf2, one_add_one_eq_two] using
        (abs_add_le (cutoffResidual t) (max (1 - t / 2) 0)).trans (add_le_add (hR t ht) hk)
    · refine ⟨2, mem_Ici.mpr (by norm_num), ?_⟩
      norm_num [cutoffResidual, correction, ν, integral_dirac, hf2]
  have same := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  linarith

def radiusSource : Registration radiusArena (type_of% @geometric_radius_lower_bound) where
  actual := radiusActual
  bridge := Iff.rfl
  variation := ⟨@geometric_radius_lower_bound, radiusRejected, radius_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    radiusArena.Law radiusActual radiusRejected radius_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def radiusAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@geometric_radius_lower_bound) (Realization radiusSignature) Unit Unit where
  unitName := `CostTransport.GeometricSurvivalQuantization.geometric_radius_lower_bound.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization.radiusSource
  realizationSource := none
  generated := false
  arena := .source ⟨radiusArena⟩
  objectArena := .source ⟨radiusArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source radiusArena ⟨radiusSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusSignature (fun _ _ q => q) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def stabilitySource : Registration stabilityArena (type_of% @geometric_quantization_stability) where
  actual := stabilityActual
  bridge := Iff.rfl
  variation := ⟨@geometric_quantization_stability, stabilityRejected, stability_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    stabilityArena.Law stabilityActual stabilityRejected stability_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def stabilityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@geometric_quantization_stability) (Realization stabilitySignature) Unit Unit where
  unitName := `CostTransport.GeometricSurvivalQuantization.geometric_quantization_stability.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization.stabilitySource
  realizationSource := none
  generated := false
  arena := .source ⟨stabilityArena⟩
  objectArena := .source ⟨stabilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stabilityArena ⟨stabilitySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stabilitySignature (fun _ _ cap => cap) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization
