import D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the readout coefficient while retaining the actual survival cost and profile cap. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout

open _root_.CostTransport.JointSurvivalReadout
open _root_.CostTransport.ReciprocalMomentCorrection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped NNReal

noncomputable section

private abbrev SignatureForCap : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ≥0) (fun _ => ℝ≥0)

private def actual : Realization SignatureForCap :=
  realize SignatureForCap (fun _ _ cap => cap) (fun a => nomatch a)

private def rejected : Realization SignatureForCap :=
  realize SignatureForCap (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev jointArena : Arena where
  signature := SignatureForCap
  Law O := ∀ (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (hπ : CostTransport.IsCoupling π P Q)
    (hsP : ∀ᵐ w ∂P, 0 < w) (hsQ : ∀ᵐ w ∂Q, 0 < w)
    (h F G : ℝ → ℝ) (hh : AEMeasurable h P) (hF : Measurable F) (hG : Measurable G)
    (hFi : Integrable F P) (hGi : Integrable G Q) (Δ : ℝ≥0)
    (hcap : ∀ᵐ w ∂P, |h w| ≤ Δ) (hzero : ∫ w, h w ∂P = 0),
    ∃ k : ℝ → ℝ, Measurable k ∧ (∀ᵐ v ∂Q, |k v| ≤ Δ) ∧ (∫ v, k v ∂Q) = 0 ∧
      (∫ v, max (k v) 0 ∂Q) ≤ (∫ w, max (h w) 0 ∂P) ∧
      (∫ v, max (-k v) 0 ∂Q) ≤ (∫ w, max (-h w) 0 ∂P) ∧
      Integrable (tail P h F) ∧ Integrable (tail Q k G) ∧
      |tailNorm P h F - tailNorm Q k G| ≤ (O.readout () () Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π ∧
      ∀ t, 0 ≤ t → |correction P h t - correction Q k t| ≤
        (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π

private abbrev shiftedArena : Arena where
  signature := SignatureForCap
  Law O := ∀ (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (_hπ : CostTransport.IsCoupling π P Q)
    (_hsP : ∀ᵐ w ∂P, 0 < w) (_hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G : ℝ → ℝ) (_hF : Measurable F) (_hG : Measurable G)
    (_hFi : Integrable F P) (_hGi : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε : ℝ)
    (_hfP : (admissible P Δ pos neg ε).Nonempty)
    (_hfQ : (admissible Q Δ pos neg ε).Nonempty),
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (O.readout () () Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    value P F Δ pos neg ε ≤ value Q G Δ pos neg (ε+C) + D ∧
    value Q G Δ pos neg ε ≤ value P F Δ pos neg (ε+C) + D

private abbrev sameArena : Arena where
  signature := SignatureForCap
  Law O := ∀ (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (_hπ : CostTransport.IsCoupling π P Q)
    (_hsP : ∀ᵐ w ∂P, 0 < w) (_hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G : ℝ → ℝ) (_hF : Measurable F) (_hG : Measurable G)
    (_hFi : Integrable F P) (_hGi : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε : ℝ) (_hε : 0 < ε)
    (_hfP : (admissible P Δ pos neg ε).Nonempty)
    (_hfQ : (admissible Q Δ pos neg ε).Nonempty),
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (O.readout () () Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    let M := (Δ : ℝ) * max (∫ w, |F w| ∂P) (∫ v, |G v| ∂Q)
    |value P F Δ pos neg ε - value Q G Δ pos neg ε| ≤ D + C / (ε + C) * M

private def μ : Measure ℝ := Measure.dirac 1 + Measure.dirac 2
private def diagonal : Measure (ℝ × ℝ) := Measure.dirac (1, 1) + Measure.dirac (2, 2)
private def profile (w : ℝ) : ℝ := if w = 2 then 1 else -1
private def readout (w : ℝ) : ℝ := w - 1
private def step (r y : ℝ) : ℝ := if r < y then 1 else 0

local instance : IsFiniteMeasure μ := by unfold μ; infer_instance

private theorem diagonal_coupling : CostTransport.IsCoupling diagonal μ μ := by
  constructor
  · simp [diagonal, μ, Measure.map_add, measurable_fst, Measure.map_dirac']
  · simp [diagonal, μ, Measure.map_add, measurable_snd, Measure.map_dirac']

private theorem μ_pos : ∀ᵐ w ∂μ, 0 < w := by norm_num [μ, ae_add_measure_iff, ae_dirac_eq]

private theorem int_μ (f : ℝ → ℝ) : (∫ w, f w ∂μ) = f 1 + f 2 := by
  simp [μ, integral_add_measure, integrable_dirac, integral_dirac]

private theorem prof_meas : Measurable profile :=
  measurable_const.ite (measurableSet_singleton 2) measurable_const

private theorem read_meas : Measurable readout := measurable_id.sub_const 1

private theorem read_int : Integrable readout μ := by
  unfold μ
  exact integrable_add_measure.mpr ⟨integrable_dirac enorm_lt_top, integrable_dirac enorm_lt_top⟩

private theorem profile_cap : ∀ᵐ w ∂μ, |profile w| ≤ (1 : ℝ≥0) := by
  norm_num [μ, ae_add_measure_iff, ae_dirac_eq, profile]

private theorem profile_mass : (∫ w, profile w ∂μ) = 0 := by
  norm_num [int_μ, profile]

private theorem source_tail (f : ℝ → ℝ) (hf : (∫ w, f w ∂μ) = 0) (r : ℝ) :
    tail μ f readout r = (Ico (0 : ℝ) 1).indicator (fun _ => f 2) r := by
  rw [int_μ] at hf
  change (∫ w, f w * step r (readout w) ∂μ) = _
  rw [int_μ]
  norm_num [readout]
  by_cases h0 : r < 0
  · have h1 : r < 1 := h0.trans zero_lt_one
    simp [step, h0, h1, not_le.mpr h0, hf]
  · by_cases h1 : r < 1 <;> simp [step, h0, h1, le_of_not_gt h0]

private theorem source_norm (f : ℝ → ℝ) (hf : (∫ w, f w ∂μ) = 0) :
    tailNorm μ f readout = |f 2| := by
  have he (r : ℝ) : |tail μ f readout r| =
      (Ico (0 : ℝ) 1).indicator (fun _ => |f 2|) r := by
    rw [source_tail f hf]
    by_cases hr : r ∈ Ico (0 : ℝ) 1 <;> simp [hr]
  simp_rw [tailNorm, he]
  norm_num [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le]

private theorem target_tail (f : ℝ → ℝ) (hf : (∫ w, f w ∂μ) = 0) (r : ℝ) :
    tail μ f (fun _ => 0) r = 0 := by
  change (∫ w, f w * step r 0 ∂μ) = _
  rw [integral_mul_const, hf, zero_mul]

private theorem target_norm (f : ℝ → ℝ) (hf : (∫ w, f w ∂μ) = 0) :
    tailNorm μ f (fun _ => 0) = 0 := by
  simp only [tailNorm, target_tail f hf, abs_zero, integral_zero]

private theorem survival_cost_zero :
    (∫ z, |z.1 - z.2| / max z.1 z.2 ∂diagonal) = 0 := by
  norm_num [diagonal, integral_add_measure, integrable_dirac, integral_dirac]

private theorem source_admissible : profile ∈ admissible μ 1 1 1 1 := by
  refine ⟨⟨prof_meas.aemeasurable, profile_cap, profile_mass, ?_, ?_⟩, ?_⟩
  · norm_num [int_μ, profile]
  · norm_num [int_μ, profile]
  · intro t ht
    have h1 : max (1 - t) 0 ≤ (1 : ℝ) := max_le (by linarith) zero_le_one
    have h2 : max (1 - t / 2) 0 ≤ (1 : ℝ) :=
      max_le (by linarith [div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2)]) zero_le_one
    norm_num [correction, int_μ, profile]
    rw [abs_le]
    have hn₁ : (0 : ℝ) ≤ max (1 - t) 0 := le_max_right _ _
    have hn₂ : (0 : ℝ) ≤ max (1 - t / 2) 0 := le_max_right _ _
    constructor <;> linarith

private theorem source_value : 1 ≤ value μ readout 1 1 1 1 := by
  have hb : BddAbove ((fun h => tailNorm μ h readout) '' admissible μ 1 1 1 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    change tailNorm μ f readout ≤ 1
    rw [source_norm f hf.1.2.2.1]
    have hcap := hf.1.2.1
    have hsecond := (ae_add_measure_iff.mp hcap).2
    simpa only [ae_dirac_eq, Filter.eventually_pure, NNReal.coe_one] using hsecond
  have hp := le_csSup hb (mem_image_of_mem (fun h => tailNorm μ h readout) source_admissible)
  change tailNorm μ profile readout ≤ value μ readout 1 1 1 1 at hp
  norm_num [source_norm profile profile_mass, profile] at hp
  exact hp

private theorem target_value : value μ (fun _ => 0) 1 1 1 1 = 0 := by
  have hi : (fun h => tailNorm μ h (fun _ => 0)) '' admissible μ 1 1 1 1 = {0} := by
    ext x
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact Set.mem_singleton_iff.mpr (target_norm f hf.1.2.2.1)
    · intro hx
      subst x
      exact ⟨profile, source_admissible, target_norm profile profile_mass⟩
  simp [value, hi]

private theorem rejected_readout (cap : ℝ≥0) : rejected.readout () () cap = 0 := rfl

private theorem joint_rejected : ¬ jointArena.Law rejected := by
  intro law
  obtain ⟨k, _, _, hk, _, _, _, _, hbound, _⟩ :=
    law μ μ diagonal diagonal_coupling μ_pos μ_pos profile readout (fun _ => 0)
      prof_meas.aemeasurable read_meas measurable_const read_int (integrable_const 0)
      1 profile_cap profile_mass
  norm_num [rejected_readout, source_norm profile profile_mass, profile, target_norm k hk] at hbound

private theorem shifted_rejected : ¬ shiftedArena.Law rejected := by
  intro law
  have hc := law μ μ diagonal diagonal_coupling μ_pos μ_pos readout (fun _ => 0)
    read_meas measurable_const read_int (integrable_const 0) 1 1 1 1
    ⟨profile, source_admissible⟩ ⟨profile, source_admissible⟩
  have hb := hc.1
  norm_num [rejected_readout, survival_cost_zero, target_value] at hb
  linarith [source_value]

private theorem same_rejected : ¬ sameArena.Law rejected := by
  intro law
  have hb := law μ μ diagonal diagonal_coupling μ_pos μ_pos readout (fun _ => 0)
    read_meas measurable_const read_int (integrable_const 0) 1 1 1 1 zero_lt_one
    ⟨profile, source_admissible⟩ ⟨profile, source_admissible⟩
  norm_num [rejected_readout, survival_cost_zero, target_value] at hb
  linarith [source_value]

def jointSource : Registration jointArena (type_of% @joint_transport) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@joint_transport, rejected, joint_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    jointArena.Law actual rejected joint_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def jointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@joint_transport) (Realization SignatureForCap) Unit Unit where
  unitName := `CostTransport.JointSurvivalReadout.joint_transport.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout.jointSource
  realizationSource := none
  generated := false
  arena := .source ⟨jointArena⟩
  objectArena := .source ⟨jointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source jointArena ⟨jointSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SignatureForCap (fun _ _ cap => cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg",
        "arg", "fn", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def shiftedSource : Registration shiftedArena (type_of% @shifted_both) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shifted_both, rejected, shifted_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    shiftedArena.Law actual rejected shifted_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def shiftedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_both) (Realization SignatureForCap) Unit Unit where
  unitName := `CostTransport.JointSurvivalReadout.shifted_both.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout.shiftedSource
  realizationSource := none
  generated := false
  arena := .source ⟨shiftedArena⟩
  objectArena := .source ⟨shiftedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shiftedArena ⟨shiftedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SignatureForCap (fun _ _ cap => cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "value", "fn", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sameSource : Registration sameArena (type_of% @same_tolerance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@same_tolerance, rejected, same_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    sameArena.Law actual rejected same_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def sameAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@same_tolerance) (Realization SignatureForCap) Unit Unit where
  unitName := `CostTransport.JointSurvivalReadout.same_tolerance.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout.sameSource
  realizationSource := none
  generated := false
  arena := .source ⟨sameArena⟩
  objectArena := .source ⟨sameArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sameArena ⟨sameSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SignatureForCap (fun _ _ cap => cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value", "fn", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout
