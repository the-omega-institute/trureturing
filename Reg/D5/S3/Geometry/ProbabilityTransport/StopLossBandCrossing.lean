import D5.S3.Geometry.ProbabilityTransport.StopLossBandCrossing
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The right endpoint determines whether the open-tail inequality is required. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.StopLossBandCrossing

open _root_.CostTransport.StopLossBandCrossing
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.CostTransport.InfiniteReciprocalSurvival (weighted)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter

noncomputable section

private abbrev EndpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization EndpointSignature :=
  realize EndpointSignature (fun _ _ r => r) (fun a => nomatch a)

private def rejected : Realization EndpointSignature :=
  realize EndpointSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := EndpointSignature
  Law O := ∀
      (Q : Measure ℝ) (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l r q : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (_hq : q ∈ Icc l r),
      let μ := weighted (Q.restrict (Ioo l r)) g
      let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
      IsMinOn (correction Q g) (Icc l r) q ↔
        (q = O.readout () () r ∨ μ.real (Ioi q) ≤ b) ∧
          (q = l ∨ b ≤ μ.real (Ici q))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := Measure.dirac 3
  let g : ℝ → ℝ := fun _ => 1
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by norm_num [Q, ae_dirac_eq]
  have hmin : IsMinOn (correction Q g) (Icc 1 2) 2 := by
    intro t ht
    change correction Q g 2 ≤ correction Q g t
    simp only [correction, Q, g, one_mul, integral_dirac]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 2 / 3),
      max_eq_left (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t / 3)]
    linarith [ht.2]
  have h := ((law Q g (by exact integrable_dirac (by exact enorm_lt_top))
    (c := 1) (l := 1) (r := 2) (q := 2) zero_lt_one le_rfl hQ
    (by simp [g]) (right_mem_Icc.mpr (by norm_num))).mp hmin).1
  have hb : (∫ w in Ici (2 : ℝ), w⁻¹ * g w ∂Q) = 1 / 3 := by
    rw [show Q.restrict (Ici (2 : ℝ)) = Q by
      exact Measure.restrict_eq_self_of_ae_mem (by norm_num [Q, ae_dirac_eq])]
    norm_num [Q, g, integral_dirac]
  change (2 : ℝ) = -1 ∨
    (weighted (Q.restrict (Ioo 1 2)) g).real (Ioi 2) ≤ -(∫ w in Ici 2, w⁻¹ * g w ∂Q) at h
  rcases h with h | h
  · norm_num at h
  · rw [hb] at h
    have h0 : 0 ≤ (weighted (Q.restrict (Ioo 1 2)) g).real (Ioi 2) :=
      ENNReal.toReal_nonneg
    linarith

def family : Registration arena (type_of% @band_minimizer_iff_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@band_minimizer_iff_tail, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@band_minimizer_iff_tail) (Realization EndpointSignature) Unit Unit where
  unitName := `CostTransport.StopLossBandCrossing.band_minimizer_iff_tail.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.StopLossBandCrossing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EndpointSignature (fun _ _ r => r) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.StopLossBandCrossing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn",
        "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.StopLossBandCrossing
