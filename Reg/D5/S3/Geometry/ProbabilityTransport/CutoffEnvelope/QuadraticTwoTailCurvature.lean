import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the budget contribution to quadratic slope curvature. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open LeanInformationAudit MeasureTheory Filter Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev budgetSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization budgetSignature :=
  realize budgetSignature (fun _ _ B => B / 2) (fun e => nomatch e)

private def rejected : Realization budgetSignature :=
  realize budgetSignature (fun _ _ B => B / 2 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := budgetSignature
  Law O := ∀ {f : ℝ → ℝ}
    (_ : ContinuousOn f (Icc (-1 : ℝ) 1)) (_ : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < f x)
    {C : FiniteMeasure ℝ}
    (_ : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {B b L R : ℝ} (_ : -1 < L) (_ : L < R) (_ : R < 1) (_ : L + R = -b)
    (_ : (C : Measure ℝ).real (Ico (-1) L ∪ Ioc R 1) = B),
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      (∀ᶠ z in 𝓝 b, -1 < left z ∧ left z < right z ∧ right z < 1 ∧
        left z + right z = -z ∧ (C : Measure ℝ).real (Ico (-1) (left z) ∪ Ioc (right z) 1) = B) ∧
      HasDerivAt (deriv (envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B))
        (O.readout () () B + (R - L) * f L * f R / (f L + f R)) b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let C := uniformCap 1
  let f : ℝ → ℝ := fun _ => 1
  let K := Icc (-1 : ℝ) 1
  let S := Ico (-1 : ℝ) (-1/2) ∪ Ioc (1/2 : ℝ) 1
  have hc : ContinuousOn f K := continuous_const.continuousOn
  have hp (x : ℝ) (_ : x ∈ K) : 0 < f x := by norm_num [f]
  have hC : (C : Measure ℝ) = (volume.restrict K).withDensity (fun x => ENNReal.ofReal (f x)) := by
    simp [C, f, K, uniformCap, withDensity_const]
  have hd : Disjoint (Ico (-1 : ℝ) (-1/2)) (Ioc (1/2 : ℝ) 1) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    linarith [hx.2, hx'.1]
  have hS : MeasurableSet S := measurableSet_Ico.union measurableSet_Ioc
  have hSK : S ⊆ K := by
    rintro x (hx | hx)
    · exact ⟨hx.1, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], hx.2⟩
  have hm : (C : Measure ℝ).real S = 1 := by
    rw [hC, show (fun x : ℝ => ENNReal.ofReal (f x)) = fun _ => 1 from by simp [f],
      withDensity_const, one_smul, Measure.real_def, Measure.restrict_apply hS,
      inter_eq_left.mpr hSK]
    change volume.real (Ico (-1 : ℝ) (-1/2) ∪ Ioc (1/2 : ℝ) 1) = 1
    have hL : volume (Ico (-1 : ℝ) (-1/2)) ≠ ⊤ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    have hR : volume (Ioc (1/2 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [measureReal_union hd measurableSet_Ioc hL hR,
      Real.volume_real_Ico_of_le (by norm_num), Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have h := law hc hp hC (b := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hm
  have htrue := quadratic_two_tail_curvature hc hp hC (b := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hm
  obtain ⟨_, _, _, _, _, hfalseDeriv⟩ := h
  obtain ⟨_, _, _, _, _, htrueDeriv⟩ := htrue
  have heq := hfalseDeriv.unique htrueDeriv
  norm_num [f, rejected, realize] at heq

private theorem dependence : ObservationalDependence budgetSignature actual := by
  intro _
  refine ⟨(), 0, 2, ?_⟩
  change (0 : ℝ) / 2 ≠ 2 / 2
  norm_num

def family : Registration arena (type_of% @quadratic_two_tail_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_two_tail_curvature, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_two_tail_curvature) (Realization budgetSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_two_tail_curvature.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ B => B / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace NonnegativeInterior

private abbrev arena : Arena where
  signature := budgetSignature
  Law O := ∀ {f : ℝ → ℝ} (hf : Continuous f)
    (_ : ∀ x, 0 ≤ f x) {B b L R : ℝ}
    (_ : -1 < L) (_ : L < R) (_ : R < 1) (_ : 0 < f R) (_ : L + R = -b)
    (_ : ((densityCap hf : FiniteMeasure ℝ) : Measure ℝ).real (Ico (-1) L ∪ Ioc R 1) = B),
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      ContinuousAt left b ∧ ContinuousAt right b ∧
      (∀ᶠ z in 𝓝 b, -1 < left z ∧ left z < right z ∧ right z < 1 ∧
        left z + right z = -z ∧
        ((densityCap hf : FiniteMeasure ℝ) : Measure ℝ).real
          (Ico (-1) (left z) ∪ Ioc (right z) 1) = B) ∧
      HasDerivAt (deriv (envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B))
        (O.readout () () B + (R - L) * f L * f R / (f L + f R)) b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let f : ℝ → ℝ := fun _ => 1
  have hf : Continuous f := continuous_const
  let C := densityCap hf
  let B := (C : Measure ℝ).real (Ico (-1 : ℝ) (-1/2) ∪ Ioc (1/2 : ℝ) 1)
  have hn (x : ℝ) : 0 ≤ f x := by norm_num [f]
  have hL : (-1 : ℝ) < -1/2 := by norm_num
  have hLR : (-1/2 : ℝ) < 1/2 := by norm_num
  have hR : (1/2 : ℝ) < 1 := by norm_num
  have hposR : 0 < f (1/2) := by norm_num [f]
  have hc : (-1/2 : ℝ) + 1/2 = -(0 : ℝ) := by norm_num
  obtain ⟨_, _, _, _, _, _, _, hfalse⟩ :=
    law hf hn (B := B) hL hLR hR hposR hc rfl
  obtain ⟨_, _, _, _, _, _, _, htrue⟩ :=
    interiorCurvatureNonneg hf hn (B := B) hL hLR hR hposR hc rfl
  have he := hfalse.unique htrue
  simp [rejected, realize] at he

def family : Registration arena (type_of% @interiorCurvatureNonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@interiorCurvatureNonneg, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@interiorCurvatureNonneg) (Realization budgetSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.interiorCurvatureNonneg.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature.NonnegativeInterior.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ B => B / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end NonnegativeInterior

namespace NonnegativeMoment

private abbrev arena : Arena where
  signature := budgetSignature
  Law O := ∀ {f : ℝ → ℝ} (_ : Continuous f) {L R b B : ℝ}
    (_ : 0 ≤ f L) (_ : 0 < f R) (_ : b = -(L + R)),
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      ContinuousAt left b ∧ ContinuousAt right b ∧
      (∀ᶠ z in 𝓝 b, left z + right z = -z ∧
        (∫ t in (0 : ℝ)..right z, f t) - (∫ t in (0 : ℝ)..left z, f t) =
        (∫ t in (0 : ℝ)..R, f t) - (∫ t in (0 : ℝ)..L, f t)) ∧
      HasDerivAt
        (fun z => B * z / 2 + (∫ t in (-1 : ℝ)..left z, t * f t) +
          (∫ t in right z..(1 : ℝ), t * f t))
        (O.readout () () B + (R - L) * f L * f R / (f L + f R)) b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let f : ℝ → ℝ := fun _ => 1
  have hf : Continuous f := continuous_const
  obtain ⟨l, u, _, _, _, _, he, hd⟩ := law (f := f) hf (L := 0) (R := 0) (b := 0) (B := 2)
    (by norm_num [f]) (by norm_num [f]) (by norm_num)
  have hEq : ∀ᶠ z in 𝓝 (0 : ℝ), l z = u z := by
    filter_upwards [he] with z hz
    have hmass := hz.2
    simp [f, intervalIntegral.integral_const] at hmass
    linarith only [hmass]
  let J : ℝ := ∫ t : ℝ in (-1 : ℝ)..1, t * f t
  have hlin : HasDerivAt (fun z : ℝ => z + J) 1 0 := (hasDerivAt_id 0).add_const J
  have hreal : HasDerivAt (fun z => 2 * z / 2 + (∫ t in (-1 : ℝ)..l z, t * f t) +
      (∫ t in u z..(1 : ℝ), t * f t)) 1 0 := by
    apply hlin.congr_of_eventuallyEq
    filter_upwards [hEq] with z hz
    rw [hz]
    have hi := (continuous_id.mul hf).intervalIntegrable (μ := volume)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hi (-1) (u z)) (hi (u z) 1)
    simp only [Pi.mul_apply, id_eq] at hadd
    dsimp [J]
    linarith only [hadd]
  have heq := hd.unique hreal
  norm_num [f, rejected, realize] at heq

def family : Registration arena (type_of% @movingTailMomentNonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@movingTailMomentNonneg, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@movingTailMomentNonneg) (Realization budgetSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.movingTailMomentNonneg.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature.NonnegativeMoment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ B => B / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end NonnegativeMoment

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature
