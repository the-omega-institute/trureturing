import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit

/-! Source-bound variation of the exact minimum-count limit. -/

noncomputable section

open Real Set Filter LeanInformationAudit
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockClearanceScaling
open _root_.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit

namespace Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit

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
    let β := deriv (mixedChordHeight z) z
    let κ := -(deriv (deriv (fun t => mixedChordHeight t t)) z)/2
    0 < β ∧ 0 < κ ∧ Tendsto (fun ε : ℝ =>
      let N := R.readout () z ε
      √ε * (N : ℝ)) (𝓝[>] 0) (𝓝 (π*β/√κ))

private theorem bridge : (type_of% minimum_count_exact_limit) ↔ arena.Law actual := Iff.rfl

private theorem constant_count_limit (N : ℕ) :
    Tendsto (fun ε : ℝ => √ε * (N : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
  simpa using h.mul tendsto_const_nhds

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨z, _, hβ, hκ, hlim⟩ := h
  have hpos := div_pos (mul_pos Real.pi_pos hβ) (Real.sqrt_pos.mpr hκ)
  have hzero : Tendsto (fun ε : ℝ => √ε * (rejected.readout () z ε : ℝ))
      (𝓝[>] 0) (𝓝 0) := constant_count_limit 0
  exact hpos.ne' (tendsto_nhds_unique hlim hzero)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  by_contra! h
  obtain ⟨z, _, hβ, hκ, hlim⟩ := minimum_count_exact_limit
  have hpos := div_pos (mul_pos Real.pi_pos hβ) (Real.sqrt_pos.mpr hκ)
  have he (ε : ℝ) : minimumCertificateCount z ε = minimumCertificateCount z 1 := h z ε 1
  have hzero : Tendsto (fun ε : ℝ => √ε * (minimumCertificateCount z ε : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simp only [he]
    exact constant_count_limit _
  exact hpos.ne' (tendsto_nhds_unique hlim hzero)

def source : Registration arena (type_of% minimum_count_exact_limit) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp minimum_count_exact_limit, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    minimum_count_exact_limit (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "arg", "arg",
        "fn", "fn", "arg", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.TwoActiveClockExactLimit
