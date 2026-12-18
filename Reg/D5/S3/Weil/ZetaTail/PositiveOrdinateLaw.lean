import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! The exponent in the reference-law moment is the observed quantity. -/

namespace Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw

open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped ENNReal

noncomputable section

@[reducible] def signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

@[reducible] def arena : Arena where
  signature := signature
  Law O := (RiemannHypothesis → IsProbabilityMeasure referenceLaw) ∧
    ∃ G : ℝ, 2 ≤ G ∧ ∀ g : ℝ, G ≤ g → ∀ s : ℝ, 0 ≤ s →
      let tail := ∫⁻ t in Ioi g, ENNReal.ofReal (t / Real.log t ^ (O.readout () () s))
        ∂referenceLaw
      (2 < s →
        let bound := Real.log g ^ (2 - s) / ((s - 2) * Real.log 2)
        ENNReal.ofReal (1 / firstLiMass) *
            ENNReal.ofReal (((1 / (4 * Real.pi)) / 2 ^ (s + 1)) * bound) ≤ tail ∧
          tail ≤ ENNReal.ofReal (2 / firstLiMass) *
            ENNReal.ofReal ((1 / Real.pi) * (Real.log g ^ (1 - s) + bound))) ∧
      (s ≤ 2 → tail = ∞)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, G, _, hG⟩ := h
  obtain ⟨_, K, _, hK⟩ := referenceLaw_logMomentTail
  let g := max G K
  have hfinite := ((hG g (le_max_left G K) 3 (by norm_num)).1 (by norm_num)).2
  have hinfinite := (hK g (le_max_right G K) 2 (by norm_num)).2 le_rfl
  dsimp [rejected, realize, signature] at hfinite
  rw [hinfinite] at hfinite
  exact not_lt_of_ge hfinite
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, zero_ne_one⟩

def sourceRegistration : Registration arena (type_of% (@referenceLaw_logMomentTail)) where
  actual := realize signature (fun _ _ s => s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨referenceLaw_logMomentTail, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def registration_1 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_logMomentTail) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.referenceLaw_logMomentTail.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "body", "body", "body", "value",
        "arg", "body", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


open Filter
open scoped Topology

def twoTermArena : Arena where
  signature := signature
  Law O := ∀ {s : ℝ}, 2 < s →
    ∃ G₀ C : ℝ, 1 < G₀ ∧ 0 ≤ C ∧ ∀ G, G₀ ≤ G →
      |(∫ t in Ioi G, t / Real.log t ^ s ∂referenceLaw) -
        (1 / (Real.pi * firstLiMass)) *
          (Real.log G ^ (2 - O.readout () () s) / (s - 2) -
            Real.log (2 * Real.pi) * (Real.log G ^ (1 - s) / (s - 1)))| ≤
        C * (Real.log G ^ (2 - s) / G)

private theorem twoTerm_rejected_law : ¬ twoTermArena.Law rejected := by
  intro h
  obtain ⟨G₀, C, _, _, hbad⟩ := h (s := 3) (by norm_num)
  let f (t : ℝ) := t / Real.log t ^ (3 : ℝ)
  have htail0 : Tendsto (fun G => ∫ x in Ioi G, f x ∂referenceLaw) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := f) (μ := referenceLaw) tendsto_id
  have hlog1 : Tendsto (fun t : ℝ => Real.log t ^ (2 - 3 : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).comp
      Real.tendsto_log_atTop using 1
    ext t
    norm_num
  have hlog2 : Tendsto (fun t : ℝ => Real.log t ^ (1 - 3 : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp
      Real.tendsto_log_atTop using 1
    ext t
    norm_num
  let c := 1 / (Real.pi * firstLiMass)
  have hdensity : Tendsto
      (fun G : ℝ => c * (1 - Real.log (2 * Real.pi) * (Real.log G ^ (1 - 3 : ℝ) / (3 - 1)))) atTop
        (𝓝 c) := by
    simpa only [zero_div, mul_zero, sub_zero, mul_one] using
      (((hlog2.div_const (3 - 1)).const_mul (Real.log (2 * Real.pi))).const_sub 1).const_mul c
  have hrhs : Tendsto (fun G : ℝ => C * (Real.log G ^ (2 - 3 : ℝ) / G)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (hlog1.mul tendsto_inv_atTop_zero).const_mul C
  have hfinite := (htail0.sub hdensity).abs
  have hle : |(0 : ℝ) - c| ≤ 0 := le_of_tendsto_of_tendsto hfinite hrhs (by
    filter_upwards [eventually_ge_atTop G₀] with G hG
    have he := hbad G hG
    change |(∫ t in Ioi G, f t ∂referenceLaw) -
      c * (Real.log G ^ (2 - 2 : ℝ) / (3 - 2) -
        Real.log (2 * Real.pi) * (Real.log G ^ (1 - 3 : ℝ) / (3 - 1)))| ≤ _ at he
    simpa only [sub_self, Real.rpow_zero, show (3 : ℝ) - 2 = 1 by norm_num,
      div_one, id_eq] using he)
  have hM := _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds.firstLiMass_pos
  have hc : 0 < c := by dsimp [c]; positivity
  rw [zero_sub, abs_neg, abs_of_pos hc] at hle
  exact hc.not_ge hle

def twoTermSource :
    Registration twoTermArena (type_of% (@referenceLaw_logMomentTail_twoTerms)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@referenceLaw_logMomentTail_twoTerms, rejected, twoTerm_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity twoTermArena.Law
    actual rejected twoTerm_rejected_law
  dependence := dependence

def registration_two_terms :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_logMomentTail_twoTerms) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.referenceLaw_logMomentTail_twoTerms.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.twoTermSource
  realizationSource := none
  generated := false
  arena := .source ⟨twoTermArena⟩
  objectArena := .source ⟨twoTermArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source twoTermArena ⟨twoTermSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "body",
        "body", "fn", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def rejectedMassDenominator : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

@[reducible]
def strictMassArena : Arena where
  signature := signature
  Law O := ∃ G₀ C : ℝ, 1 < G₀ ∧ 0 ≤ C ∧ ∀ G, G₀ ≤ G →
    |referenceLaw.real (Ioi G) -
      (Real.log (G / (2 * Real.pi)) + 1) / (Real.pi * firstLiMass * O.readout () () G)| ≤
    C * (Real.log G ^ 2 / G ^ 2)

private theorem strictMass_rejected_law :
    ¬ strictMassArena.Law rejectedMassDenominator := by
  intro h
  obtain ⟨G₀, C, hG₀, _, hbad⟩ := h
  obtain ⟨G₁, D, hG₁, _, hgood⟩ := referenceLaw_strictMass_twoTerms
  let scale := Real.pi * firstLiMass
  have hscale : 0 < scale := mul_pos Real.pi_pos
    _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds.firstLiMass_pos
  have heventually : ∀ᶠ G : ℝ in atTop,
      1 / (2 * scale) ≤ (C + D) * (Real.log G / G) := by
    have hlog : ∀ᶠ G : ℝ in atTop, 2 * |Real.log (2 * Real.pi)| ≤ Real.log G :=
      Real.tendsto_log_atTop.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop G₀, eventually_ge_atTop G₁, hlog] with
      G hG0 hG1 hlg
    have hG : 1 < G := hG₀.trans_le hG0
    have hpositive : 0 < G := zero_lt_one.trans hG
    have hratio : 0 < Real.log G / G := div_pos (Real.log_pos hG) hpositive
    have hzero := hbad G hG0
    change |referenceLaw.real (Ioi G) -
      (Real.log (G / (2 * Real.pi)) + 1) / (scale * 0)| ≤ _ at hzero
    simp only [mul_zero, div_zero, sub_zero] at hzero
    let main := (Real.log (G / (2 * Real.pi)) + 1) / (scale * G)
    have hupper : main ≤ (C + D) * (Real.log G ^ 2 / G ^ 2) := by
      have ha : main ≤ |referenceLaw.real (Ioi G)| +
          |referenceLaw.real (Ioi G) - main| := by
        linarith [le_abs_self (referenceLaw.real (Ioi G)),
          neg_abs_le (referenceLaw.real (Ioi G) - main)]
      exact ha.trans ((add_le_add hzero (hgood G hG1)).trans_eq (by ring))
    have hlower : (1 / (2 * scale)) * (Real.log G / G) ≤ main := by
      have heq : (1 / (2 * scale)) * (Real.log G / G) =
          (Real.log G / 2) / (scale * G) := by ring
      rw [heq]
      dsimp [main]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hscale.le hpositive.le)
      rw [Real.log_div hpositive.ne' (by positivity : (2 * Real.pi) ≠ 0)]
      linarith [le_abs_self (Real.log (2 * Real.pi))]
    apply le_of_mul_le_mul_right ?_ hratio
    calc
      _ ≤ main := hlower
      _ ≤ (C + D) * (Real.log G ^ 2 / G ^ 2) := hupper
      _ = _ := by ring
  have hlim : Tendsto (fun G : ℝ => (C + D) * (Real.log G / G)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun G : ℝ => Real.log G / G) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using hlog.const_mul (C + D)
  have hle : 1 / (2 * scale) ≤ 0 := ge_of_tendsto hlim heventually
  exact (show 0 < 1 / (2 * scale) by positivity).not_ge hle

def strictMassSource :
    Registration strictMassArena (type_of% (@referenceLaw_strictMass_twoTerms)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_strictMass_twoTerms, rejectedMassDenominator, strictMass_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity strictMassArena.Law
    actual rejectedMassDenominator strictMass_rejected_law
  dependence := dependence

def registration_strict_mass :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_strictMass_twoTerms) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.referenceLaw_strictMass_twoTerms.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.strictMassSource
  realizationSource := none
  generated := false
  arena := .source ⟨strictMassArena⟩
  objectArena := .source ⟨strictMassArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source strictMassArena ⟨strictMassSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "arg", "body", "body",
        "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
