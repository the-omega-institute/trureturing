import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling

/-! The minimum certificate count as a source-bound clearance readout. -/

noncomputable section

open Set Real LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling

namespace Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling

abbrev signature : Signature where
  Params := ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ z ε => minimumCertificateCount z ε) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ z : ℝ, maximizingOffset z ∧
    ∃ c Cmax ε₀ : ℝ, 0 < c ∧ 0 < Cmax ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo 0 ε₀,
        let N := R.readout () z ε
        leastCertificateCount z ε N ∧ c / √ε ≤ (N : ℝ) ∧ (N : ℝ) ≤ Cmax / √ε

private theorem bridge : (type_of% minimum_count_sqrt_bounds) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨z, _, c, _, ε₀, hc, _, hε₀, hbounds⟩ := h
  have hε : ε₀ / 2 ∈ Ioo (0 : ℝ) ε₀ := ⟨div_pos hε₀ two_pos, by linarith⟩
  have hbad : c / √(ε₀ / 2) ≤ (0 : ℝ) := by
    simpa only [rejected, realize, Nat.cast_zero] using (hbounds _ hε).2.1
  exact (not_le_of_gt (div_pos hc (Real.sqrt_pos.2 hε.1))) hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨z, _, c, _, ε₀, hc, _, hε₀, hbounds⟩ := minimum_count_sqrt_bounds
  let ε₁ := ε₀ / 2
  let q := c / ((minimumCertificateCount z ε₁ : ℝ) + 1)
  have hden : 0 < (minimumCertificateCount z ε₁ : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hq : 0 < q := div_pos hc hden
  let ε₂ := min ε₁ (q ^ 2) / 2
  have hε₁ : 0 < ε₁ := div_pos hε₀ two_pos
  have hε₂ : 0 < ε₂ := div_pos (lt_min hε₁ (sq_pos_of_pos hq)) two_pos
  have hε₂window : ε₂ ∈ Ioo (0 : ℝ) ε₀ := by
    have hm : min ε₁ (q ^ 2) ≤ ε₁ := min_le_left _ _
    exact ⟨hε₂, by dsimp [ε₂, ε₁] at *; linarith⟩
  have hroot : √ε₂ < q := by
    have hm : min ε₁ (q ^ 2) ≤ q ^ 2 := min_le_right _ _
    have hh : ε₂ < q ^ 2 := by dsimp [ε₂]; linarith [sq_pos_of_pos hq]
    simpa [Real.sqrt_sq hq.le] using Real.sqrt_lt_sqrt hε₂.le hh
  have hstrict : (minimumCertificateCount z ε₁ : ℝ) + 1 < c / √ε₂ := by
    apply (lt_div_iff₀ (Real.sqrt_pos.2 hε₂)).mpr
    have hh := (lt_div_iff₀ hden).mp hroot
    simpa [mul_comm] using hh
  have hcount := hstrict.trans_le (hbounds ε₂ hε₂window).2.1
  refine ⟨z, ε₁, ε₂, ?_⟩
  intro h
  change minimumCertificateCount z ε₁ = minimumCertificateCount z ε₂ at h
  rw [← h] at hcount
  linarith

def source : Registration arena (type_of% minimum_count_sqrt_bounds) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp minimum_count_sqrt_bounds, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    minimum_count_sqrt_bounds (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
