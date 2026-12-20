import D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the parameter that separates the sector times. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower

open _root_.D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower (referenceLaw_tail_subcritical_sector_lower)
open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ B => B) (fun e => nomatch e)

private def flattened : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev sectorArena : Arena where
  signature := signature
  Law O := ∀ {κ K a B : ℝ}, 1/4 < κ → κ < 1/3 → 0 < K → 0 < a → 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ n : ℕ, (n : ℝ) ≤ K*(Real.exp ((1-3*κ)*L)*L^2) →
      ∀ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q →
        (∀ x, Q x ∈ sites) → (∀ x ∈ sites, Real.exp (κ*L) ≤ x) →
        sites.card ≤ n →
          let w := fun u : ℝ => a * Real.sqrt (1 + (O.readout () () B)^2 * u⁻¹ ^ 2)
          C * Real.exp (-L) / L ≤ ∫ x in Ioi (Real.exp (κ*L)),
            |w x - w (Q x)| / max (w x) (w (Q x)) ∂referenceLaw

private theorem flat_sector_impossible : ¬ sectorArena.Law flattened := by
  intro h
  obtain ⟨C, hC, hL⟩ := h (κ := 3/10) (K := 1) (a := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L, hb, hL1⟩ := (hL.and (eventually_ge_atTop (1:ℝ))).exists
  have hL0 : 0 < L := by linarith
  let H := Real.exp ((3/10:ℝ)*L)
  have hbudget : (1:ℝ) ≤ (1:ℝ)*(Real.exp ((1-3*(3/10:ℝ))*L)*L^2) := by
    rw [one_mul]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg (by norm_num) hL0.le)) (one_le_pow₀ hL1)
  have hz := hb 1 (by simpa using hbudget) (fun _ => H) {H} measurable_const
    (fun _ => Finset.mem_singleton_self H)
    (fun x hx => (Finset.mem_singleton.mp hx).ge) (by simp)
  change C * Real.exp (-L) / L ≤ ∫ x in Ioi H,
    |(1:ℝ) * Real.sqrt (1 + 0^2 * x⁻¹ ^ 2) - 1 * Real.sqrt (1 + 0^2 * H⁻¹ ^ 2)| /
      max (1 * Real.sqrt (1 + 0^2 * x⁻¹ ^ 2)) (1 * Real.sqrt (1 + 0^2 * H⁻¹ ^ 2)) ∂referenceLaw at hz
  simp at hz
  exact (not_le_of_gt (div_pos (mul_pos hC (Real.exp_pos _)) hL0)) hz

def sectorSource : Registration sectorArena
    (type_of% @referenceLaw_tail_subcritical_sector_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_subcritical_sector_lower, flattened, flat_sector_impossible⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    sectorArena.Law actual flattened flat_sector_impossible
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def sectorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_subcritical_sector_lower) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower.referenceLaw_tail_subcritical_sector_lower.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower.sectorSource
  realizationSource := none
  generated := false
  arena := .source ⟨sectorArena⟩
  objectArena := .source ⟨sectorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sectorArena ⟨sectorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value", "body", "arg", "arg", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailSubcriticalSectorLower
