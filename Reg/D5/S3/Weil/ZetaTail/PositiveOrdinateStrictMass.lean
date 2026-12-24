import D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass
import Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw

/-! The varying readout is the cutoff factor in the leading-term denominator. -/

namespace Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass

open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass (referenceLaw_strictMass_twoTerms)
open Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (signature actual)
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

noncomputable section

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
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration_strict_mass :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_strictMass_twoTerms) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass.referenceLaw_strictMass_twoTerms.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass.strictMassSource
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
    owner := `D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass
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

end Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass
