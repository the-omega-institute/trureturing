import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The limiting matrix is a depth-dependent readout in the inverse asymptotics. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples (moment moment_pos)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology Matrix.Norms.Operator

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Fin (n + 1) → ℝ) (fun n => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ n z => limitingMatrix (n := n) z) (fun e => nomatch e)

private def zeroMatrixReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem one_depth_injective (z : Fin 1 → ℝ) : Function.Injective z :=
  fun _ _ _ => Subsingleton.elim _ _

private theorem relativeDepthWeight_one_depth (x : ℝ) :
    relativeDepthWeight (n := 0) (fun _ => x) 0 = (x * x)⁻¹ := by
  rw [relativeDepthWeight,
    show Finset.univ.erase (0 : Fin 1).succ = ({0} : Finset (Fin 2)) by decide,
    Finset.prod_singleton]
  change (x * (x - 0))⁻¹ = _
  rw [sub_zero]

private theorem one_depth_norm (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖limitingMatrix (n := 0) (fun _ => x)‖ =
      (2 / moment 2) * (|(x * x)⁻¹| + |(x * x)⁻¹|) := by
  rw [(inverse_norm_tendsto (n := 0) (z := fun _ => x)
    (fun _ => hx) (one_depth_injective _)).2.2]
  norm_num [relativeDepthWeight_one_depth, Fin.sum_univ_succ]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, (fun _ => 1), (fun _ => 1 / 2), ?_⟩
  intro he
  have hn := congrArg norm he
  change ‖limitingMatrix (n := 0) (fun _ => 1)‖ =
    ‖limitingMatrix (n := 0) (fun _ => 1 / 2)‖ at hn
  rw [one_depth_norm 1 (by norm_num), one_depth_norm (1 / 2) (by norm_num)] at hn
  norm_num at hn
  exact (moment_pos (by norm_num : 1 ≤ 2)).ne' hn

namespace Limit

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {z : Fin (n + 1) → ℝ},
    (∀ i, z i ∈ Ioc (0 : ℝ) 1) → Function.Injective z →
    Tendsto (fun t : ℝ => t ^ (n + 2) • (samplingMatrix z t)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (R.readout () n z))

private theorem rejected_law : ¬ arena.Law zeroMatrixReadout := by
  intro h
  have hg := scaled_inverse_tendsto (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)
  have hb := h (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)
  have he : limitingMatrix (n := 0) (fun _ => (1 : ℝ)) = 0 :=
    tendsto_nhds_unique hg hb
  have hp := (inverse_norm_tendsto (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)).1
  simp [he] at hp

def family : Registration arena (type_of% @scaled_inverse_tendsto) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaled_inverse_tendsto, zeroMatrixReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroMatrixReadout rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaled_inverse_tendsto) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.scaled_inverse_tendsto.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.Limit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Limit

namespace Rank

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {z : Fin (n + 1) → ℝ},
    (∀ i, 0 < z i) → Function.Injective z → (R.readout () n z).rank = 1

private theorem rejected_law : ¬ arena.Law zeroMatrixReadout := by
  intro h
  have hb := h (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)
  change (0 : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 at hb
  simp at hb

def family : Registration arena (type_of% @limitingMatrix_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@limitingMatrix_rank, zeroMatrixReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroMatrixReadout rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@limitingMatrix_rank) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.limitingMatrix_rank.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.Rank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rank

namespace Norm

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {z : Fin (n + 1) → ℝ},
    (∀ i, z i ∈ Ioc (0 : ℝ) 1) → Function.Injective z →
    0 < ‖R.readout () n z‖ ∧
      Tendsto (fun t : ℝ => t ^ (n + 2) * ‖(samplingMatrix z t)⁻¹‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖limitingMatrix z‖) ∧
      ‖limitingMatrix z‖ =
        ((n + 2).choose ((n + 2) / 2) : ℝ) / moment (n + 2) *
          (|∑ i, relativeDepthWeight z i| + ∑ i, |relativeDepthWeight z i|)

private theorem rejected_law : ¬ arena.Law zeroMatrixReadout := by
  intro h
  have hb := (h (n := 0) (z := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (one_depth_injective _)).1
  change 0 < ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ at hb
  simp at hb

def family : Registration arena (type_of% @inverse_norm_tendsto) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_norm_tendsto, zeroMatrixReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroMatrixReadout rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_norm_tendsto) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.inverse_norm_tendsto.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.Norm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Norm


namespace UniformPolynomial

open Polynomial

private abbrev coefficientSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ[X]) (fun _ => ℝ)

private def actualCoefficient : Realization coefficientSignature :=
  realize coefficientSignature (fun _ n P => P.coeff (n+2)) (fun e => nomatch e)

private def inflatedCoefficient : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ _ => 4) (fun e => nomatch e)

private def coefficientArena : Arena where
  signature := coefficientSignature
  Law R := ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n+2 → P.coeff 1 = 0 →
    (∀ x ∈ Icc (0:ℝ) 1, |P.eval x| ≤ 1) → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ z : Fin (n+1) → ℝ,
      (∀ j, z j ∈ Ioc (0:ℝ) 1) → Function.Injective z →
      ((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) * |R.readout () n P| - ε ≤
        t^(n+2) * ‖(samplingMatrix z t)⁻¹‖

private theorem inflated_rejected : ¬ coefficientArena.Law inflatedCoefficient := by
  intro h
  let z : Fin 1 → ℝ := fun _ => 1
  have hz : ∀ j, z j ∈ Ioc (0:ℝ) 1 := fun _ => by norm_num [z]
  have hp : 0 < moment 2 := moment_pos (by norm_num)
  have hlimit := (inverse_norm_tendsto hz (one_depth_injective z)).2.1
  have hsize : ‖limitingMatrix z‖ = 4 / moment 2 := by
    rw [show z = (fun _ => 1) by rfl, one_depth_norm 1 (by norm_num)]
    norm_num
    ring
  have hnear := hlimit.eventually (Iio_mem_nhds (show ‖limitingMatrix z‖ < 5 / moment 2 by
    rw [hsize]
    exact div_lt_div_of_pos_right (by norm_num) hp))
  have hlower := h 0 0 (by simp) (by simp) (by simp) (1 / moment 2) (by positivity)
  obtain ⟨t, hl, hr⟩ := (hnear.and hlower).exists
  have hb := hr z hz (one_depth_injective z)
  change 5 / moment 2 > t^2 * ‖(samplingMatrix z t)⁻¹‖ at hl
  change (2 / moment 2) * |(4:ℝ)| - 1 / moment 2 ≤
    t^2 * ‖(samplingMatrix z t)⁻¹‖ at hb
  norm_num at hb
  have hpos : 0 < (moment 2)⁻¹ := inv_pos.mpr hp
  simp only [div_eq_mul_inv] at hl hb
  linarith only [hl, hb, hpos]

private theorem coefficient_dependence : ObservationalDependence coefficientSignature
    actualCoefficient := by
  intro _
  refine ⟨0, 0, (X:ℝ[X])^2, ?_⟩
  change (0:ℝ[X]).coeff 2 ≠ ((X:ℝ[X])^2).coeff 2
  simp

def family : Registration coefficientArena (type_of% @eventually_lower_of_bounded_polynomial) where
  actual := actualCoefficient
  bridge := Iff.rfl
  variation := ⟨@eventually_lower_of_bounded_polynomial, inflatedCoefficient, inflated_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity coefficientArena.Law
    actualCoefficient inflatedCoefficient inflated_rejected
  dependence := coefficient_dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_lower_of_bounded_polynomial) (Realization coefficientSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.eventually_lower_of_bounded_polynomial.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.UniformPolynomial.family
  realizationSource := none
  generated := false
  arena := .source ⟨coefficientArena⟩
  objectArena := .source ⟨coefficientArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coefficientArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature actualCoefficient.readout actualCoefficient.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniformPolynomial


namespace ThreeFiniteNorm

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ p y => Real.pi * (p.1 ^ 3 * ‖(samplingMatrix (![p.2, y] : Fin 2 → ℝ) p.1)⁻¹‖))
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {t x y : ℝ}, t ∈ Ioc (0 : ℝ) 1 → 0 < x → x < y → y ≤ 1 →
    R.readout () ⟨t, x⟩ y =
      (8 - 2 * (t * y)) * (1 + Real.sqrt (1 - t * x)) / (x ^ 2 * (y - x)) +
        (-2 * t + t ^ 2 * (x + y) / 2) / (x * y)

private lemma cost_three_quarters :
    actual.readout () ⟨1, 3 / 4⟩ 1 = 125 / 2 := by
  change Real.pi * (1 ^ 3 * ‖(samplingMatrix (![(3 / 4), 1] : Fin 2 → ℝ) 1)⁻¹‖) = _
  rw [three_anchored_inverse_norm (by norm_num) (by norm_num) (by norm_num) le_rfl]
  norm_num

private lemma cost_thirteen_sixteenths :
    actual.readout () ⟨1, 3 / 4⟩ (13 / 16) = 270 / 1 := by
  change Real.pi * (1 ^ 3 *
    ‖(samplingMatrix (![(3 / 4), (13 / 16)] : Fin 2 → ℝ) 1)⁻¹‖) = _
  rw [three_anchored_inverse_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private lemma zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hz := h (t := 1) (x := 3 / 4) (y := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have ha := three_anchored_inverse_norm (t := 1) (x := 3 / 4) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  change actual.readout () ⟨1, 3 / 4⟩ 1 = _ at ha
  change 0 = _ at hz
  rw [cost_three_quarters, ← hz] at ha
  norm_num at ha

private lemma dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 3 / 4⟩, 1, 13 / 16, ?_⟩
  rw [cost_three_quarters, cost_thirteen_sixteenths]
  norm_num

def family : Registration arena (type_of% @three_anchored_inverse_norm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_anchored_inverse_norm, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_anchored_inverse_norm) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.three_anchored_inverse_norm.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.ThreeFiniteNorm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeFiniteNorm

namespace ThreeRecoveryRows

private abbrev rowSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => Fin 3) (fun _ => Fin 3 → ℝ)

private def rowActual : Realization rowSignature :=
  realize rowSignature (fun _ p i => tripleScaledRecovery p.1 p.2.1 p.2.2 i) (fun e => nomatch e)

private def nonDominatedRows : Realization rowSignature :=
  realize rowSignature (fun _ _ i _ => if i = 0 then 1 else 0) (fun e => nomatch e)

private def shiftedRows : Realization rowSignature :=
  realize rowSignature (fun _ p i j => rowActual.readout () p i j + 1) (fun e => nomatch e)

private def dominanceArena : Arena where
  signature := rowSignature
  Law R := ∀ {t x y : ℝ}, t ∈ Ioc 0 1 → 0 < x → x < y → y ≤ 1 →
    let A := R.readout () ⟨t, x, y⟩
    (∀ i j : Fin 3, ‖A i j‖₊ ≤ ‖A 1 j‖₊) ∧ 0 ≤ A 1 0

private def inverseArena : Arena where
  signature := rowSignature
  Law R := ∀ {t x y : ℝ}, t ∈ Ioc 0 1 → 0 < x → x < y → y ≤ 1 →
    R.readout () ⟨t, x, y⟩ = Real.pi • (t ^ 3 • (samplingMatrix (![x,y] : Fin 2 → ℝ) t)⁻¹)

private theorem dominance_rejects : ¬ dominanceArena.Law nonDominatedRows := by
  intro h
  have hrow := (h (t := 1) (x := 1/2) (y := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 0 0
  change ‖(1 : ℝ)‖₊ ≤ ‖(0 : ℝ)‖₊ at hrow
  norm_num at hrow

private theorem scaling_rejects : ¬ inverseArena.Law shiftedRows := by
  intro h
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hx : (0 : ℝ) < 1/2 := by norm_num
  have hxy : (1/2 : ℝ) < 1 := by norm_num
  have he := congrFun (congrFun (h ht hx hxy le_rfl) 0) 0
  have he' := congrFun (congrFun (tripleScaledRecovery_eq_scaled_inv ht hx hxy le_rfl) 0) 0
  change tripleScaledRecovery 1 (1/2) 1 0 0 + 1 =
    (Real.pi • (1 ^ 3 • (samplingMatrix (![(1/2 : ℝ),1] : Fin 2 → ℝ) 1)⁻¹)) 0 0 at he
  rw [← he'] at he
  linarith

private theorem rowDependence : ObservationalDependence rowSignature rowActual := by
  intro _
  refine ⟨⟨1, 1/2, 1⟩, 0, 1, ?_⟩
  intro h
  have he := congrFun h 1
  let c := triplePositiveFactor 1 (1/2) / (1 - 1/2)
  change (8-4*(1*1))*c = (-(8-2*(1*1)))*c at he
  have hc : 0 < c := by unfold c triplePositiveFactor; positivity
  linarith

def dominanceFamily : Registration dominanceArena (type_of% @tripleScaledRecovery_middle) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@tripleScaledRecovery_middle, nonDominatedRows, dominance_rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity dominanceArena.Law
    rowActual nonDominatedRows dominance_rejects
  dependence := rowDependence

def inverseFamily : Registration inverseArena (type_of% @tripleScaledRecovery_eq_scaled_inv) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@tripleScaledRecovery_eq_scaled_inv, shiftedRows, scaling_rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity inverseArena.Law
    rowActual shiftedRows scaling_rejects
  dependence := rowDependence

set_option linter.style.longLine false in
def dominanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tripleScaledRecovery_middle) (Realization rowSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.tripleScaledRecovery_middle.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.ThreeRecoveryRows.dominanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨dominanceArena⟩
  objectArena := .source ⟨dominanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dominanceArena ⟨dominanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature rowActual.readout rowActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def inverseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tripleScaledRecovery_eq_scaled_inv) (Realization rowSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.tripleScaledRecovery_eq_scaled_inv.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.ThreeRecoveryRows.inverseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseArena ⟨inverseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature rowActual.readout rowActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeRecoveryRows

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
