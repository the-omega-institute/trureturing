import D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples

/-! Intervening on the coefficient readout can change either positive sampling law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples

open _root_.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
  (finiteMultiplicityWeights depth)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile multiplicityProfile_bounds)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
  (signature actual constantReadout zero_coefficient dependence)
open LeanInformationAudit Set MeasureTheory Filter

private theorem coefficient_nonneg {M : ℕ} (w : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℝ}
    (hk : k ∈ Ioo (0 : ℝ) 1) : 0 ≤ multiplicityCoefficient (finiteMultiplicityWeights w) k := by
  let v := finiteMultiplicityWeights w
  let firstMoment := ∑' n : ℕ, (n+1 : ℝ) * v n
  have hv (j : ℕ) : 0 ≤ v j := by
    unfold v finiteMultiplicityWeights
    split
    · exact hw _
    · exact le_rfl
  have hs : Summable (fun j : ℕ => (j+1 : ℝ) * v j) := by
    apply summable_of_ne_finset_zero (s := Finset.range M)
    intro j hj
    have h : ¬ j < M := by simpa using hj
    simp [v, finiteMultiplicityWeights, h]
  have hfirst : 0 ≤ firstMoment := tsum_nonneg fun j => mul_nonneg (by positivity) (hv j)
  have hkpos := hk.1
  have hd : depth k ∈ Icc (0 : ℝ) 1 := by
    unfold depth
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    nlinarith [sq_nonneg (k-1)]
  have hb (u : ℝ) : depth k / (1+u^2) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hd.1 (by positivity), (div_le_one (by positivity)).2 ?_⟩
    nlinarith [hd.2, sq_nonneg u]
  have hprofile (u : ℝ) := multiplicityProfile_bounds hv hs (hb u)
  have hbound : (∫ u : ℝ, multiplicityProfile v (depth k / (1+u^2))) ≤
      (∫ u : ℝ, (depth k * firstMoment) * (1+u^2)⁻¹) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => (hprofile u).1)
      (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun u => ?_)
    convert (hprofile u).2 using 1
    rw [div_eq_mul_inv]
    ring
  rw [integral_const_mul] at hbound
  rw [integral_univ_inv_one_add_sq] at hbound
  have hscale : (1+k) * depth k ≤ 4 := by
    unfold depth
    have hkden : 1+k ≠ 0 := by positivity
    have heq : (1+k) * (4*k/(1+k)^2) = 4*k/(1+k) := by field_simp [hkden]
    rw [heq]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold multiplicityCoefficient
  change 0 ≤ 4 * Real.pi * firstMoment -
    (1+k) * (∫ u : ℝ, multiplicityProfile v (depth k / (1+u^2)))
  apply sub_nonneg.mpr
  calc
    _ ≤ (1+k) * ((depth k * firstMoment) * Real.pi) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((1+k) * depth k) * (Real.pi * firstMoment) := by ring
    _ ≤ 4 * (Real.pi * firstMoment) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by ring

namespace Upper

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, n = 0 ∨ Odd n → ∀ (k : Fin (n+1) → ℝ), StrictMono k →
    (∀ i, k i ∈ Ioc (0 : ℝ) 1) → ∀ {w v : Fin (n+1) → ℝ},
    (∀ i, R.readout () () (finiteMultiplicityWeights w) (k i) =
      multiplicityCoefficient (finiteMultiplicityWeights v) (k i)) → w = v

private theorem rejected_law : ¬ arena.Law (constantReadout 0) := by
  intro h
  have hmono : StrictMono (fun _ : Fin 1 => (1 : ℝ)) := by
    intro a b hab
    exact (hab.ne (Subsingleton.elim _ _)).elim
  have he := h (n := 0) (Or.inl rfl) (fun _ => 1) hmono
    (fun _ => ⟨zero_lt_one, le_rfl⟩) (w := fun _ => 1) (v := fun _ => 0)
    (fun _ => (zero_coefficient 1).symm)
  have hz := congrFun he (0 : Fin 1)
  norm_num at hz

def family : Registration arena (type_of% @positive_samples_identify_of_even_or_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_samples_identify_of_even_or_one, constantReadout 0, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual (constantReadout 0) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_samples_identify_of_even_or_one) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.positive_samples_identify_of_even_or_one.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.Upper.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Upper

namespace Lower

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, Even n → 0 < n →
    ∃ k : Fin (n+1) → ℝ, StrictMono k ∧ (∀ i, k i ∈ Ioo (0 : ℝ) 1) ∧
      ∃ w v : Fin (n+1) → ℝ, w ≠ v ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ v i) ∧
        ∀ i, R.readout () () (finiteMultiplicityWeights w) (k i) =
          multiplicityCoefficient (finiteMultiplicityWeights v) (k i)

private theorem rejected_law : ¬ arena.Law (constantReadout (-1)) := by
  intro h
  obtain ⟨k, _, hk, w, v, _, _, hv, he⟩ := h (n := 2) (by decide) (by decide)
  have hnonneg := coefficient_nonneg v hv (hk 0)
  have hb : -1 = multiplicityCoefficient (finiteMultiplicityWeights v) (k 0) := he 0
  linarith

def family : Registration arena (type_of% @positive_samples_collision_of_odd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_samples_collision_of_odd, constantReadout (-1), rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual (constantReadout (-1)) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_samples_collision_of_odd) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.positive_samples_collision_of_odd.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.Lower.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower

namespace Rank

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 0 < n → ∀ (k : Fin (n + 1) → ℝ), StrictMono k →
    (∀ i, k i ∈ Ioc (0 : ℝ) 1) →
    (Function.Injective (fun (w : Fin (n + 1) → ℝ) i =>
      R.readout () () (finiteMultiplicityWeights w) (k i)) ↔
      (Lagrange.interpolate Finset.univ (depth ∘ k)
        (fun i => (1 + Real.sqrt (1 - depth (k i)))^2 / (depth (k i))^2)).coeff n ≠ 0)

private theorem rejected_law : ¬ arena.Law (constantReadout 0) := by
  intro h
  let k (i : Fin 2) : ℝ := ((i.val : ℝ) + 1) / 2
  have hmono : StrictMono k := by
    intro i j hij
    have hi : i.val < j.val := hij
    have hval : (i.val : ℝ) < j.val := by exact_mod_cast hi
    dsimp [k]
    linarith
  have hk (i : Fin 2) : k i ∈ Ioc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [k]
  have hactual : Function.Injective (fun (w : Fin 2 → ℝ) i =>
      multiplicityCoefficient (finiteMultiplicityWeights w) (k i)) := by
    intro w v he
    exact positive_samples_identify_of_even_or_one (Or.inr (by decide)) k hmono hk
      (congrFun he)
  have htop := (positive_samples_injective_iff (by decide) k hmono hk).mp hactual
  have hinj := (h (n := 1) (by decide) k hmono hk).mpr htop
  have he : (fun _ : Fin 2 => (0 : ℝ)) = (fun _ => 1) := hinj rfl
  have hz := congrFun he (0 : Fin 2)
  norm_num at hz

def family : Registration arena (type_of% @positive_samples_injective_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_samples_injective_iff, constantReadout 0, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual (constantReadout 0) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_samples_injective_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.positive_samples_injective_iff.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.Rank.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rank

namespace OddDerivative

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => iteratedDeriv n kernel) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, Odd n → ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → R.readout () () n r < 0

private theorem rejected_law : ¬ arena.Law zeroReadout := by
  intro h
  have hDepth : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hZero : (0 : ℝ) < 0 := h (n := 1) (by decide) hDepth
  exact lt_irrefl 0 hZero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hEq := congrFun h (1/2 : ℝ)
  change iteratedDeriv 0 kernel (1/2) = iteratedDeriv 1 kernel (1/2) at hEq
  have hDepth : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hNeg := kernel_deriv_odd_neg (n := 1) (by decide) hDepth
  have hNonneg : 0 ≤ kernel (1/2) := by
    rw [kernel_formula ⟨hDepth.1, hDepth.2.le⟩]
    positivity
  rw [iteratedDeriv_zero] at hEq
  exact hNeg.not_ge (hEq ▸ hNonneg)

def family : Registration arena (type_of% @kernel_deriv_odd_neg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_deriv_odd_neg, zeroReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_deriv_odd_neg) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.kernel_deriv_odd_neg.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples.OddDerivative.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OddDerivative

end Reg.D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
