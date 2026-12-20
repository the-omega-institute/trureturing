import D5.S3.Geometry.ProbabilityTransport.OrderedJointQuantization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the relative time radius while keeping the occupied cells fixed. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.OrderedJointQuantization

open _root_.CostTransport.OrderedJointQuantization
open _root_.CostTransport.GeometricSurvivalQuantization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev GridSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization GridSignature :=
  realize GridSignature (fun _ _ q => q) (fun a => nomatch a)

private def rejected : Realization GridSignature :=
  realize GridSignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev gridArena : Arena where
  signature := GridSignature
  Law O := ∀ (μ : Measure ℝ) [IsFiniteMeasure μ]
    (S : Set ℝ) (_hS : MeasurableSet S) (_hμ : ∀ᵐ w ∂μ, w ∈ S)
    (_hpos : ∀ w ∈ S, 0 < w) (F : ℝ → ℝ) (_hF : Measurable F)
    (_hFi : Integrable F μ)
    (a q b η : ℝ) (_ha : 0 < a) (_hq : 1 ≤ q) (n m : ℕ)
    (v : ℝ) (_hv : v ∈ S),
    let A := S ∩ Icc (timeCuts a q 0) (timeCuts a q (n + 1)) ∩
      F ⁻¹' Icc (readCuts b η 0) (readCuts b η (m + 1))
    ((∀ x ∈ A, ∀ y ∈ A, bin (timeCuts a q) n x < bin (timeCuts a q) n y →
      bin (readCuts b η) m (F x) ≤ bin (readCuts b η) m (F y)) ∨
    (∀ x ∈ A, ∀ y ∈ A, bin (timeCuts a q) n x < bin (timeCuts a q) n y →
      bin (readCuts b η) m (F y) ≤ bin (readCuts b η) m (F x))) →
    ∃ Q : ℝ → ℝ, Measurable Q ∧ (∀ w, Q w ∈ S) ∧
      (∀ w ∈ A, Q w ∈ A ∧
        bin (timeCuts a q) n (Q w) = bin (timeCuts a q) n w ∧
        bin (readCuts b η) m (F (Q w)) = bin (readCuts b η) m (F w)) ∧
      (∀ x ∈ A, ∀ y ∈ A, bin (timeCuts a q) n x = bin (timeCuts a q) n y →
        bin (readCuts b η) m (F x) = bin (readCuts b η) m (F y) → Q x = Q y) ∧
      (∀ w ∉ A, Q w = v) ∧
      (∃ sites : Finset ℝ, Set.range Q ⊆ sites ∧ sites.card ≤ n + m + 2) ∧
      Integrable F (μ.map Q) ∧
      let π := μ.map fun w => (w, Q w)
      CostTransport.IsCoupling π μ (μ.map Q) ∧
      (∫ z, cost z.1 z.2 ∂π) ≤
        (1 - 1 / (O.readout () () q) ^ 2) * μ.real A + (∫ w in Aᶜ, cost w v ∂μ) ∧
      (∫ z, |F z.1 - F z.2| ∂π) ≤ η * μ.real A + ∫ w in Aᶜ, |F w - F v| ∂μ

private theorem reject_zero_time_radius : gridArena.Law rejected → False := by
  intro law
  let μ : Measure ℝ := Measure.dirac 1 + Measure.dirac 2
  let S : Set ℝ := {1, 2}
  have hS : MeasurableSet S := ((Set.finite_singleton (2 : ℝ)).insert 1).measurableSet
  have hμ : ∀ᵐ x ∂μ, x ∈ S := by simp [μ, S, ae_add_measure_iff, ae_dirac_eq]
  have hs (x : ℝ) (hx : x ∈ S) : 0 < x := by
    simp [S] at hx
    rcases hx with rfl | rfl <;> norm_num
  have h1 : (1 : ℝ) ∈ S := by simp [S]
  obtain ⟨Q, hQ, hSup, _, hSame, _, _, _, _, hcost, _⟩ :=
    law μ S hS hμ hs (fun _ => 0) measurable_const (integrable_const 0)
      1 2 0 1 (by norm_num) (by norm_num) 0 0 1 h1 (Or.inl (fun x _ y _ hlt => by
        have hx : (bin (timeCuts 1 2) 0 x).val < 1 := (bin (timeCuts 1 2) 0 x).isLt
        have hy : (bin (timeCuts 1 2) 0 y).val < 1 := (bin (timeCuts 1 2) 0 y).isLt
        change (bin (timeCuts 1 2) 0 x).val < (bin (timeCuts 1 2) 0 y).val at hlt
        omega))
  let A := S ∩ Icc (timeCuts 1 2 0) (timeCuts 1 2 1) ∩
    (fun _ : ℝ => (0 : ℝ)) ⁻¹' Icc (readCuts 0 1 0) (readCuts 0 1 1)
  have hA : A = S := by
    ext x
    constructor
    · exact fun h => h.1.1
    · intro hx
      have hxs := hx
      simp [S] at hxs
      rcases hxs with rfl | rfl <;> norm_num [A, timeCuts, readCuts, hx]
  have hA₁ : (1 : ℝ) ∈ A := hA.symm ▸ h1
  have hA₂ : (2 : ℝ) ∈ A := hA.symm ▸ (by simp [S])
  have hlabel : bin (timeCuts 1 2) 0 1 = bin (timeCuts 1 2) 0 2 := by
    apply Fin.ext
    simp [bin]
  have he : Q 1 = Q 2 := hSame 1 hA₁ 2 hA₂ hlabel rfl
  have hzero : μ Aᶜ = 0 := by
    rw [hA]
    dsimp [μ]
    have h₁ : (1 : ℝ) ∈ S := by simp [S]
    have h₂ : (2 : ℝ) ∈ S := by simp [S]
    simp [Measure.dirac_apply' _ hS.compl, h₁, h₂]
  have hOff : (∫ w in Aᶜ, cost w 1 ∂μ) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hzero]
    simp
  have hc : Measurable (fun z : ℝ × ℝ => cost z.1 z.2) :=
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
      (measurable_fst.max measurable_snd)
  change (∫ z, cost z.1 z.2 ∂(μ.map (fun x => (x, Q x)))) ≤
    (1 - 1 / (rejected.readout () () 2) ^ 2) * μ.real A + (∫ w in Aᶜ, cost w 1 ∂μ) at hcost
  have hgraph : Measurable (fun x : ℝ => (x, Q x)) := measurable_id.prodMk hQ
  rw [integral_map hgraph.aemeasurable hc.aestronglyMeasurable] at hcost
  have hr : rejected.readout () () 2 = 1 := rfl
  have hval : (∫ x, cost x (Q x) ∂μ) = cost 1 (Q 1) + cost 2 (Q 2) := by
    simp [μ, integral_add_measure, integrable_dirac, integral_dirac]
  change (∫ x, cost x (Q x) ∂μ) ≤ _ at hcost
  rw [hval, ← he, hOff, hr] at hcost
  have hq := hSup 1
  simp [S] at hq
  rcases hq with hq | hq <;> norm_num [hq, cost, max_def] at hcost

def gridSource : Registration gridArena (type_of% @exists_geometric_graph) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_geometric_graph, rejected, reject_zero_time_radius⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    gridArena.Law actual rejected reject_zero_time_radius
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def gridAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_geometric_graph) (Realization GridSignature) Unit Unit where
  unitName := `CostTransport.OrderedJointQuantization.exists_geometric_graph.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.OrderedJointQuantization.gridSource
  realizationSource := none
  generated := false
  arena := .source ⟨gridArena⟩
  objectArena := .source ⟨gridArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gridArena ⟨gridSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize GridSignature (fun _ _ q => q) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.OrderedJointQuantization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "body", "arg", "fn", "arg", "arg", "fn", "arg", "fn", "arg", "arg",
        "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.OrderedJointQuantization
