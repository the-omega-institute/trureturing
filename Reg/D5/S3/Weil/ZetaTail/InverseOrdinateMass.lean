import D5.S3.Weil.ZetaTail.InverseOrdinateMass
import Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw

/-! Vary the inverse ordinate in the leading term of the uniform estimate. -/

namespace Reg.D5.S3.Weil.ZetaTail.InverseOrdinateMass

open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.Weil.ZetaTail.InverseOrdinateMass (referenceLaw_inverseOrdinateMass_twoTerms)
open Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (signature actual)
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

noncomputable section

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

@[reducible]
def inverseMassArena : Arena where
  signature := signature
  Law O := ∀ {A : ℝ}, 0 < A →
    ∃ G₀ C : ℝ, 1 < G₀ ∧ 0 ≤ C ∧ ∀ G, G₀ ≤ G →
      ∀ x ∈ Icc 0 A,
        |G / Real.log G * referenceLaw.real {u : ℝ | 0 < u ∧ G / u < x} -
          O.readout () () x / (Real.pi * firstLiMass) -
          (x * (1 - Real.log (2 * Real.pi)) - x * Real.log x) /
            (Real.pi * firstLiMass * Real.log G)| ≤ C * (Real.log G / G)

private theorem zeroReadout_rejected : ¬ inverseMassArena.Law zeroReadout := by
  intro bad
  obtain ⟨G₀, C, _, _, hbad⟩ := bad (A := 1) zero_lt_one
  obtain ⟨G₁, D, _, _, hgood⟩ := referenceLaw_inverseOrdinateMass_twoTerms (A := 1) zero_lt_one
  have hx : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let scale := Real.pi * firstLiMass
  let correction (G : ℝ) := (1 * (1 - Real.log (2 * Real.pi)) - 1 * Real.log 1) /
    (Real.pi * firstLiMass * Real.log G)
  let f (G : ℝ) := G / Real.log G * referenceLaw.real {u : ℝ | 0 < u ∧ G / u < 1} -
    correction G
  have eventuallyLe : ∀ᶠ G : ℝ in atTop, 1 / scale ≤ (C + D) * (Real.log G / G) := by
    filter_upwards [eventually_ge_atTop G₀, eventually_ge_atTop G₁] with G hG₀ hG₁
    have hz := hbad G hG₀ 1 hx
    change |G / Real.log G * referenceLaw.real {u : ℝ | 0 < u ∧ G / u < 1} -
      0 / scale - correction G| ≤ _ at hz
    have hzero : |f G| ≤ C * (Real.log G / G) := by
      simpa only [zero_div, sub_zero, f] using hz
    have hactual : |f G - 1 / scale| ≤ D * (Real.log G / G) := by
      have h := hgood G hG₁ 1 hx
      rw [sub_right_comm (G / Real.log G * _) (1 / scale) (correction G)] at h
      exact h
    calc
      _ ≤ |f G| + |f G - 1 / scale| := by
        linarith [le_abs_self (f G), neg_abs_le (f G - 1 / scale)]
      _ ≤ _ := (add_le_add hzero hactual).trans_eq (by ring)
  have ratioTendsZero : Tendsto (fun G : ℝ => Real.log G / G) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim : Tendsto (fun G : ℝ => (C + D) * (Real.log G / G)) atTop (𝓝 0) := by
    simpa using ratioTendsZero.const_mul (C + D)
  have hscale : 0 < scale := mul_pos Real.pi_pos firstLiMass_pos
  exact (div_pos zero_lt_one hscale).not_ge (ge_of_tendsto hlim eventuallyLe)

def inverseMassSource :
    Registration inverseMassArena (type_of% (@referenceLaw_inverseOrdinateMass_twoTerms)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@referenceLaw_inverseOrdinateMass_twoTerms, zeroReadout, zeroReadout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity inverseMassArena.Law
    actual zeroReadout zeroReadout_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration_inverseMass :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@referenceLaw_inverseOrdinateMass_twoTerms) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.ZetaTail.InverseOrdinateMass.referenceLaw_inverseOrdinateMass_twoTerms.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.InverseOrdinateMass.inverseMassSource
  realizationSource := none
  generated := false
  arena := .source ⟨inverseMassArena⟩
  objectArena := .source ⟨inverseMassArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseMassArena ⟨inverseMassSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.InverseOrdinateMass
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg",
        "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.InverseOrdinateMass
