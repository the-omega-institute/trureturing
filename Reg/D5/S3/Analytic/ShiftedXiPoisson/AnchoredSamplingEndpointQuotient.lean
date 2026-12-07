import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The endpoint quotient depends on the observed normalized cost profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (endpoint_gap_quotient_unique scale_gap_quotient_unique scale_gap_quotient_minimizer_left
    scale_optimizer_paths_at_one quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (legalRatios normalizedCost normalize_minimizer normalizedCost_strictConvex)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling (threeDesignCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ => normalizedCost 1) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    let profile := R.readout () ()
    let cost (z : ℝ × ℝ) := threeDesignCost 1 z.1 z.2
    ∃ a ∈ Ioo (2/3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a,1)) ∧
      (1491/2116 : ℝ) < a ∧ StrictConvexOn ℝ (Ioo 0 1) (quadraticGapQuotient profile a) ∧
      ∃! b, b ∈ Ioo (0 : ℝ) (1491/2116) ∧ IsMinOn (quadraticGapQuotient profile a) (Ioo 0 1) b ∧
        quadraticGapQuotient profile a b ∈ Ico (64 : ℝ) 69

private theorem zeroProfile_quotient_not_strict (a : ℝ) :
    ¬ StrictConvexOn ℝ (Ioo 0 1) (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) a) := by
  intro hstrict
  have hzero (r : ℝ) : quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) a r = 0 := by
    simp [quadraticGapQuotient, iteratedDeriv_const]
  have hthird : (1/3 : ℝ) ∈ Ioo 0 1 := by norm_num
  have htwoThird : (2/3 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hbad := hstrict.2 hthird htwoThird (by norm_num) (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  simp only [hzero, smul_zero, add_zero, lt_self_iff_false] at hbad

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  rintro ⟨a, _, _, _, hstrict, _⟩
  exact zeroProfile_quotient_not_strict a hstrict

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  obtain ⟨a, ha, hdesign, _, _, _⟩ := endpoint_gap_quotient_unique
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have ha0 : a ∈ Ioo 0 1 := ⟨by linarith [ha.1], ha.2⟩
  have hr : (1/3 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hmin := normalize_minimizer ht ha0 ((hdesign (a,1)).2 rfl).2
  refine ⟨(), a, 1/3, ?_⟩
  intro he
  change normalizedCost 1 a = normalizedCost 1 (1/3) at he
  have hother : IsMinOn (normalizedCost 1) (Ioo 0 1) (1/3) := by
    intro x hx
    rw [← he]
    exact hmin hx
  have heq := (normalizedCost_strictConvex ht).eq_of_isMinOn hmin hother ha0 hr
  linarith [ha.1]

def endpointQuotientFamily : Registration arena (type_of% @endpoint_gap_quotient_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨endpoint_gap_quotient_unique, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def endpointQuotientAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_gap_quotient_unique) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.endpoint_gap_quotient_unique.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.endpointQuotientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨endpointQuotientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev scaleSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def scaleActual : Realization scaleSignature :=
  realize scaleSignature (fun _ t => normalizedCost t) (fun e => nomatch e)

private def scaleZero : Realization scaleSignature :=
  realize scaleSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def scaleArena : Arena where
  signature := scaleSignature
  Law R := ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
    let profile := R.readout () t
    let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
    ∃ a ∈ Ioo (2 / 3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      let Q := quadraticGapQuotient profile a
      StrictConvexOn ℝ (Ioo 0 1) Q ∧ (∃! b, b ∈ Ioo (0 : ℝ) 1 ∧ IsMinOn Q (Ioo 0 1) b)

private theorem scaleZero_rejected : ¬ scaleArena.Law scaleZero := by
  intro h
  obtain ⟨a, _, _, hstrict, _⟩ := h (t := 1) (by norm_num)
  exact zeroProfile_quotient_not_strict a hstrict

private theorem scaleDependence : ObservationalDependence scaleSignature scaleActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  obtain ⟨_, x, y, hxy⟩ := dependence ()
  refine ⟨1, x, y, ?_⟩
  exact hxy

def scaleQuotientFamily : Registration scaleArena (type_of% @scale_gap_quotient_unique) where
  actual := scaleActual
  bridge := Iff.rfl
  variation := ⟨@scale_gap_quotient_unique, scaleZero, scaleZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleArena.Law
    scaleActual scaleZero scaleZero_rejected
  dependence := scaleDependence

set_option linter.style.longLine false in
def scaleQuotientAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scale_gap_quotient_unique) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.scale_gap_quotient_unique.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.scaleQuotientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaleArena⟩
  objectArena := .source ⟨scaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleArena ⟨scaleQuotientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature scaleActual.readout scaleActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def scaleLocationArena : Arena where
  signature := scaleSignature
  Law R := ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
    let profile := R.readout () t
    let cost (z : ℝ × ℝ) := threeDesignCost t z.1 z.2
    ∃ a ∈ Ioo (2/3 : ℝ) 1,
      (∀ z : ℝ × ℝ, z ∈ legalRatios ∧ IsMinOn cost legalRatios z ↔ z = (a, 1)) ∧
      let Q := quadraticGapQuotient profile a
      StrictMonoOn Q (Ico (2/3 : ℝ) 1) ∧ (∃ b ∈ Ioo (0 : ℝ) 1, IsMinOn Q (Ioo 0 1) b) ∧
      ∀ b ∈ Ioo (0 : ℝ) 1, IsMinOn Q (Ioo 0 1) b → b < a

private theorem scaleLocationZero_rejected : ¬ scaleLocationArena.Law scaleZero := by
  intro h
  obtain ⟨a, _, _, hstrict, _, _⟩ := h (t := 1) (by norm_num)
  have hbad := hstrict (show (2/3 : ℝ) ∈ Ico (2/3) 1 by norm_num)
    (show (3/4 : ℝ) ∈ Ico (2/3) 1 by norm_num) (by norm_num)
  change quadraticGapQuotient (fun _ : ℝ => 0) a (2/3) <
    quadraticGapQuotient (fun _ : ℝ => 0) a (3/4) at hbad
  simp [quadraticGapQuotient, iteratedDeriv_const] at hbad

def scaleLocationFamily : Registration scaleLocationArena (type_of% @scale_gap_quotient_minimizer_left) where
  actual := scaleActual
  bridge := Iff.rfl
  variation := ⟨@scale_gap_quotient_minimizer_left, scaleZero, scaleLocationZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleLocationArena.Law
    scaleActual scaleZero scaleLocationZero_rejected
  dependence := scaleDependence

set_option linter.style.longLine false in
def scaleLocationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scale_gap_quotient_minimizer_left) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.scale_gap_quotient_minimizer_left.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.scaleLocationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaleLocationArena⟩
  objectArena := .source ⟨scaleLocationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleLocationArena ⟨scaleLocationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature scaleActual.readout scaleActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open Filter
open scoped Topology

private abbrev pathSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def pathActual : Realization pathSignature :=
  realize pathSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def pathZero : Realization pathSignature :=
  realize pathSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def pathArena : Arena where
  signature := pathSignature
  Law R :=
    let profile := R.readout () ()
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∃ A B : ℝ → ℝ,
        A 1 = a 1 ∧ B 1 = b 1 ∧ ContDiffAt ℝ 1 A 1 ∧ ContDiffAt ℝ 1 B 1 ∧
        A =ᶠ[𝓝[Iic 1] 1] a ∧ B =ᶠ[𝓝[Iic 1] 1] b ∧
        HasDerivAt A
          (-deriv (fun t => deriv (profile t) (a 1)) 1 /
            iteratedDeriv 2 (profile 1) (a 1)) 1

private theorem pathZero_rejected : ¬ pathArena.Law pathZero := by
  let a (t : ℝ) : ℝ := if t = 1 then 1 / 2 else 1 / 3
  let b (_ : ℝ) : ℝ := 1 / 4
  intro h
  have ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) (a t) := by
    intro t _
    constructor
    · unfold a
      split <;> norm_num
    · intro x _
      change (0 : ℝ) ≤ 0
      exact le_rfl
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t))
        (Ioo 0 1) (b t) := by
    intro t _
    refine ⟨by norm_num [b], ?_⟩
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) x
    simp [quadraticGapQuotient]
  obtain ⟨A, _, hA, _, hs, _, he, _, _⟩ := h a b ha hb
  have hre : A =ᶠ[𝓝[Iio 1] 1] (fun _ => 1 / 3) := by
    have hsub : 𝓝[Iio 1] (1 : ℝ) ≤ 𝓝[Iic 1] 1 :=
      nhdsWithin_mono _ Iio_subset_Iic_self
    have hm : ∀ᶠ t in 𝓝[Iio 1] (1 : ℝ), t < 1 := self_mem_nhdsWithin
    filter_upwards [he.filter_mono hsub, hm] with t ht ht'
    simpa [a, ht'.ne] using ht
  have hlim : Tendsto A (𝓝[Iio 1] 1) (𝓝 (1 / 3)) :=
    tendsto_const_nhds.congr' hre.symm
  have heq := tendsto_nhds_unique hs.continuousAt.continuousWithinAt hlim
  rw [hA] at heq
  norm_num [a] at heq

private theorem pathDependence : ObservationalDependence pathSignature pathActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def pathFamily : Registration pathArena (type_of% @scale_optimizer_paths_at_one) where
  actual := pathActual
  bridge := Iff.rfl
  variation := ⟨scale_optimizer_paths_at_one, pathZero, pathZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity pathArena.Law
    pathActual pathZero pathZero_rejected
  dependence := pathDependence

set_option linter.style.longLine false in
def pathAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scale_optimizer_paths_at_one) (Realization pathSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.scale_optimizer_paths_at_one.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient.pathFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena ⟨pathFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pathSignature pathActual.readout pathActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
