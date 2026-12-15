import D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The height-indexed joint label law as a dependent readout on the positive zeta spectrum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint

open Filter Set LeanInformationAudit
open scoped ENNReal Topology
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.SameOrdinateCalibration
open _root_.D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open _root_.D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero ordinate)
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder (positiveCutoff)
open _root_.D5.S3.Analytic.Oscillation.OrdinateCounting (Spectrum)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev cut := positiveCutoff riemannHypothesis
private abbrev weight (j : PositiveZetaZero) := Zeta23.zeroMult j.val

private def pairMass (q : (Σ _ : Fin 8, Fin 8)) (H : ℝ) : ℝ≥0∞ :=
  (∑ j ∈ cut H, if phaseLabel 2 (ordinate j) = q.1.val ∧ phaseLabel 3 (ordinate j) = q.2.val
    then (weight j : ℝ≥0∞) else 0) / ((∑ j ∈ cut H, weight j : ℕ) : ℝ≥0∞)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    ((Σ _ : Fin 8, Fin 8)) (fun _ => ℝ) (fun _ => ℝ≥0∞)

private def original : Realization signature :=
  realize signature (fun _ q H => pairMass q H) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{0,0,0,0,0} where
  signature := signature
  Law r := ∀ b c : Fin 8,
    Tendsto (r.readout () ⟨b, c⟩) atTop (𝓝 (1/64)) ∧
    Tendsto (fun H : ℝ =>
      (∑ j ∈ cut H, if phaseLabel 2 (ordinate j) = b.val ∧ phaseLabel 2 (ordinate j) = c.val
        then (weight j : ℝ≥0∞) else 0) / ((∑ j ∈ cut H, weight j : ℕ) : ℝ≥0∞)) atTop
      (𝓝 (if b = c then 1/8 else 0))

private theorem rejected : ¬ arena.Law erased := by
  intro h
  have h1 : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 (1/64)) := (h 0 0).1
  have he := tendsto_nhds_unique tendsto_const_nhds h1
  have hpositive : (0 : ℝ≥0∞) < 1/64 := ENNReal.div_pos (by norm_num) (by norm_num)
  exact hpositive.ne he

private theorem actual_changes : ObservationalDependence signature original := by
  rintro ⟨⟩
  have hcut : cut 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hbound : j.val.im ≤ 0 := by
      change j ∈ ((zetaSpectrum riemannHypothesis).finite_le 0).toFinset at hj
      exact ((zetaSpectrum riemannHypothesis).finite_le 0).mem_toFinset.mp hj
    exact (not_lt_of_ge hbound) j.property.2
  have hz : pairMass ⟨0, 0⟩ 0 = 0 := by simp [pairMass, hcut]
  have hlim : Tendsto (pairMass ⟨0, 0⟩) atTop (𝓝 (1/64)) := (zeta_sameOrdinate_label_limits 0 0).1
  have hpos : ∀ᶠ H in atTop, 0 < pairMass ⟨0, 0⟩ H :=
    hlim.eventually (Ioi_mem_nhds (ENNReal.div_pos (by norm_num) (by norm_num) : (0 : ℝ≥0∞) < 1/64))
  obtain ⟨H, hH⟩ := hpos.exists
  refine ⟨⟨0, 0⟩, 0, H, ?_⟩
  change pairMass ⟨0, 0⟩ 0 ≠ pairMass ⟨0, 0⟩ H
  rw [hz]
  exact hH.ne

noncomputable def source : Registration arena (type_of% @zeta_sameOrdinate_label_limits) where
  actual := original
  bridge := Iff.rfl
  variation := ⟨zeta_sameOrdinate_label_limits, erased, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law original erased rejected
  dependence := actual_changes

/-- Keep the diagonal label law literal and audit the height-indexed joint readout. -/
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zeta_sameOrdinate_label_limits) (Realization signature) Unit Unit where
  unitName :=
    (`D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint.zeta_sameOrdinate_label_limits).str
      "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q H => pairMass q H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace EndpointAudit

open _root_.D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation (realEndpoint)
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum (observeResetPair decodeResetPair)
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision (successProbability)
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth

private abbrev jointLaw := empiricalPairLaw cut weight ordinate 3

private def fullSuccess (H : ℝ) : ℝ :=
  optimalSuccess (pairOnce (jointLaw H)) (pairTwice (jointLaw H)) realEndpoint

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def original : Realization signature :=
  realize signature (fun _ _ => fullSuccess) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{0,0,0,0,0} where
  signature := signature
  Law r :=
    let w₂₃ := empiricalPairLaw cut weight ordinate 3
    let w₂ (H : ℝ) (b : Fin 8) := empiricalPairLaw cut weight ordinate 2 H (b,b)
    Tendsto (r.readout () ()) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
      (observeResetPair ∘ realEndpoint)) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => realEndpoint (i,i))) atTop (𝓝 (3/4)) ∧
    Tendsto (fun H => optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => observeResetPair (realEndpoint (i,i)))) atTop (𝓝 (3/4)) ∧
    Tendsto (fun H => successProbability (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
      (observeResetPair ∘ realEndpoint) decodeResetPair) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => successProbability (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair) atTop (𝓝 (3/4)) ∧
    (∀ᶠ H in atTop,
      optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H)) realEndpoint =
        successProbability (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
          (observeResetPair ∘ realEndpoint) decodeResetPair ∧
      optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H)) (observeResetPair ∘ realEndpoint) =
        successProbability (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
          (observeResetPair ∘ realEndpoint) decodeResetPair ∧
      optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H)) (fun i => realEndpoint (i,i)) =
        successProbability (sideOnce (w₂ H)) (sideTwice (w₂ H))
          (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair ∧
      optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
          (fun i => observeResetPair (realEndpoint (i,i))) =
        successProbability (sideOnce (w₂ H)) (sideTwice (w₂ H))
          (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair)

private theorem erased_rejected : ¬ arena.Law erased := by
  intro h
  have hlim : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (7/8)) := h.1
  have hbad := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at hbad

private theorem fullSuccess_zero : fullSuccess 0 = 0 := by
  have hcut : cut 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hbound : j.val.im ≤ 0 := by
      change j ∈ ((zetaSpectrum riemannHypothesis).finite_le 0).toFinset at hj
      exact ((zetaSpectrum riemannHypothesis).finite_le 0).mem_toFinset.mp hj
    exact (not_lt_of_ge hbound) j.property.2
  have hmass : jointLaw 0 = 0 := by
    funext b
    simp [empiricalPairLaw, hcut]
  have hshort : pairOnce (0 : Fin 8 × Fin 8 → ℝ) = 0 := by
    funext b
    rcases b with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have hlong : pairTwice (0 : Fin 8 × Fin 8 → ℝ) = 0 := by
    funext b
    simp [pairTwice]
  rw [fullSuccess, hmass, hshort, hlong, optimalSuccess]
  have hconstant : successProbability (0 : UniformSideLaw.Side × UniformSideLaw.Side → ℝ) 0 realEndpoint = fun _ => 0 := by
    funext d
    simp [successProbability]
  rw [hconstant]
  simp

private theorem actual_changes : ObservationalDependence signature original := by
  rintro ⟨⟩
  have hlim : Tendsto fullSuccess atTop (𝓝 (7/8)) := zeta_sameOrdinate_endpoint_limits.1
  have hpos : ∀ᶠ H in atTop, 0 < fullSuccess H :=
    hlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 7/8))
  obtain ⟨H, hH⟩ := hpos.exists
  refine ⟨(), 0, H, ?_⟩
  change fullSuccess 0 ≠ fullSuccess H
  rw [fullSuccess_zero]
  exact hH.ne

noncomputable def endpointSource : Registration arena (type_of% @zeta_sameOrdinate_endpoint_limits) where
  actual := original
  bridge := Iff.rfl
  variation := ⟨zeta_sameOrdinate_endpoint_limits, erased, erased_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law original erased erased_rejected
  dependence := actual_changes

/-- Audit the height dependence of the optimal full projective decision. -/
def endpointRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zeta_sameOrdinate_endpoint_limits) (Realization signature) Unit Unit where
  unitName :=
    (`D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint.zeta_sameOrdinate_endpoint_limits).str
      "__information_unit"
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint.EndpointAudit.endpointSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨endpointSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => fullSuccess) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end EndpointAudit

end

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.ZetaPrimePairEndpoint
