/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Determine the leading noise amplification for shrinking anchored Nyman samples. -/
import D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Anchored samples at fixed relative depths admit a rescaled inverse that extends to zero.
The scaling is determined by the highest coefficient of the multiplicity profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability

open Polynomial Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
  (parameterAtDepth depth_parameterAtDepth)

private def scaledNormalizedPoly {M : ℕ} (t : ℝ) (w : Fin M → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range M, monomial j ((normalizedPoly w).coeff j * t ^ (j + 1))

private lemma scaledNormalizedPoly_coeff {M : ℕ} (t : ℝ) (w : Fin M → ℝ) (j : Fin M) :
    (scaledNormalizedPoly t w).coeff j = (normalizedPoly w).coeff j * t ^ (j.val + 1) := by
  unfold scaledNormalizedPoly
  rw [finsetSum_coeff, Finset.sum_eq_single j.val]
  · simp
  · intro i _ hij
    simp [coeff_monomial, hij]
  · exact fun h => (h (Finset.mem_range.mpr j.isLt)).elim

private lemma scaledNormalizedPoly_natDegree_le {M : ℕ} (t : ℝ) (w : Fin M → ℝ) :
    (scaledNormalizedPoly t w).natDegree ≤ M - 1 := by
  unfold scaledNormalizedPoly
  refine natDegree_sum_le_of_forall_le (Finset.range M) _ ?_
  intro j hj
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hj; omega)

private lemma scaledNormalizedPoly_eval {M : ℕ} (t x : ℝ) (w : Fin M → ℝ) :
    (scaledNormalizedPoly t w).eval x = t * (normalizedPoly w).eval (t * x) := by
  rw [normalizedPoly_eval]
  simp only [scaledNormalizedPoly, eval_finsetSum, eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [normalizedPoly_coeff w (Finset.mem_range.mp hj), pow_succ, mul_pow]
  ring

private def scaledProfile {M : ℕ} (t : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j : Fin M, monomial (j.val + 1) (p.coeff j / moment (j.val + 1) * t ^ (M - (j.val + 1)))

private lemma scaledProfile_coeff_succ {M : ℕ} (t : ℝ) (p : ℝ[X]) (j : Fin M) :
    (scaledProfile (M := M) t p).coeff (j.val + 1) =
      p.coeff j / moment (j.val + 1) * t ^ (M - (j.val + 1)) := by
  unfold scaledProfile
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [coeff_monomial, hn]
  · simp

private lemma scaledProfile_natDegree_le {M : ℕ} (t : ℝ) (p : ℝ[X]) :
    (scaledProfile (M := M) t p).natDegree ≤ M := by
  unfold scaledProfile
  refine natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro j _
  exact (natDegree_monomial_le _).trans j.isLt

private lemma scaledProfile_scaledNormalizedPoly {M : ℕ} (t : ℝ) (w : Fin M → ℝ) :
    scaledProfile (M := M) t (scaledNormalizedPoly t w) = C (t ^ M) * profilePoly w := by
  ext j
  rcases j with _ | j
  · simp [scaledProfile, coeff_monomial, profilePoly_coeff_zero]
  by_cases hj : j < M
  · let i : Fin M := ⟨j, hj⟩
    change (scaledProfile (M := M) t (scaledNormalizedPoly t w)).coeff (i.val + 1) =
      (C (t ^ M) * profilePoly w).coeff (i.val + 1)
    rw [scaledProfile_coeff_succ, scaledNormalizedPoly_coeff, normalizedPoly_coeff w i.isLt,
      coeff_C_mul]
    have him := (moment_pos (Nat.succ_pos i.val)).ne'
    have hexp : i.val + 1 + (M - (i.val + 1)) = M :=
      Nat.add_sub_of_le (Nat.succ_le_of_lt i.isLt)
    calc
      _ = (profilePoly w).coeff (i.val + 1) *
          (t ^ (i.val + 1) * t ^ (M - (i.val + 1))) := by
            field_simp [him]
      _ = _ := by rw [← pow_add, hexp, mul_comm]
  · rw [coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((scaledProfile_natDegree_le t _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((profilePoly_degree w).trans_lt (by omega)), mul_zero]

private lemma parameter_one_add_ne_zero (r : ℝ) : 1 + parameterAtDepth r ≠ 0 := by
  have hs : 1 + Real.sqrt (1 - r) ≠ 0 := by positivity
  unfold parameterAtDepth
  have he : 1 + (1 - Real.sqrt (1 - r)) / (1 + Real.sqrt (1 - r)) =
      2 / (1 + Real.sqrt (1 - r)) := by
    field_simp [hs]
    ring
  rw [he]
  exact div_ne_zero (by norm_num) hs

private lemma parameter_zero : parameterAtDepth 0 = 0 := by simp [parameterAtDepth]

private lemma depth_parameterAtDepth_of_Ioc {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    depth (parameterAtDepth r) = r := by
  rcases hr.2.lt_or_eq with hlt | rfl
  · exact depth_parameterAtDepth ⟨hr.1, hlt⟩
  · norm_num [parameterAtDepth, depth]

private def anchoredDepths {n : ℕ} (z : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases 0 z

private lemma anchoredDepths_injective {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : Function.Injective z) (hpos : ∀ i, 0 < z i) :
    Function.Injective (anchoredDepths z) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ((hpos j).ne' hij.symm).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact ((hpos i).ne' hij).elim
    | succ j => exact congrArg Fin.succ (hz hij)

private def samplingParameter {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) (i : Fin (n + 2)) : ℝ :=
  parameterAtDepth (t * anchoredDepths z i)

private def observedSamples {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) (w : Fin (n + 2) → ℝ) :
    Fin (n + 2) → ℝ :=
  fun i => multiplicityCoefficient (finiteMultiplicityWeights w) (samplingParameter z t i)

private def interpolationData {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ)
    (a : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases (t * a 0 / 4)
    (fun i => (a 0 - a i.succ) / ((1 + samplingParameter z t i.succ) * z i))

private lemma observedSamples_zero {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ)
    (w : Fin (n + 2) → ℝ) :
    observedSamples z t w 0 = 4 * Real.pi * (profilePoly w).coeff 1 := by
  simp [observedSamples, samplingParameter, anchoredDepths, parameter_zero, coefficient_eq_poly,
    depth]

private lemma interpolationData_observed {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    interpolationData z t (observedSamples z t w) i =
      (scaledNormalizedPoly t w).eval (anchoredDepths z i) := by
  cases i using Fin.cases with
  | zero =>
    simp only [interpolationData, Fin.cases_zero, observedSamples_zero, anchoredDepths,
      ← coeff_zero_eq_eval_zero]
    rw [show (scaledNormalizedPoly t w).coeff 0 =
      (normalizedPoly w).coeff 0 * t ^ (0 + 1 : ℕ) from
        scaledNormalizedPoly_coeff t w (0 : Fin (n + 2))]
    rw [normalizedPoly_coeff w (by omega : 0 < n + 2)]
    simp [moment]
    ring
  | succ i =>
    have hr : t * z i ∈ Ioc (0 : ℝ) 1 :=
      ⟨mul_pos ht.1 (hz i).1, (mul_le_mul_of_nonneg_right ht.2 (hz i).1.le).trans
        (by simpa only [one_mul] using (hz i).2)⟩
    have hd : depth (samplingParameter z t i.succ) = t * z i :=
      depth_parameterAtDepth_of_Ioc hr
    have hk : 1 + samplingParameter z t i.succ ≠ 0 := parameter_one_add_ne_zero _
    simp only [interpolationData, Fin.cases_succ, observedSamples_zero, scaledNormalizedPoly_eval,
      anchoredDepths]
    rw [show observedSamples z t w i.succ =
      multiplicityCoefficient (finiteMultiplicityWeights w) (samplingParameter z t i.succ) from rfl,
      coefficient_eq_poly, hd]
    apply (div_eq_iff (mul_ne_zero hk (hz i).1.ne')).2
    ring

private def recoveredWeight {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ)
    (a : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : ℝ :=
  -((scaledProfile (M := n + 2) t (Lagrange.interpolate Finset.univ
      (anchoredDepths z) (interpolationData z t a))).comp (1 - X)).coeff (i.val + 1)

private lemma recoveredWeight_observed {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) (hinj : Function.Injective z)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    recoveredWeight z t (observedSamples z t w) i = t ^ (n + 2) * w i := by
  have hv : Set.InjOn (anchoredDepths z) ↑(Finset.univ : Finset (Fin (n + 2))) :=
    (anchoredDepths_injective hinj fun j => (hz j).1).injOn
  have hdeg : (scaledNormalizedPoly t w).degree < (Finset.univ : Finset (Fin (n + 2))).card := by
    apply (degree_le_natDegree (p := scaledNormalizedPoly t w)).trans_lt
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr ((scaledNormalizedPoly_natDegree_le t w).trans_lt (by omega))
  have hp : scaledNormalizedPoly t w = Lagrange.interpolate Finset.univ (anchoredDepths z)
      (interpolationData z t (observedSamples z t w)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hv hdeg
      (fun j _ => (interpolationData_observed hz ht w j).symm)
  rw [recoveredWeight, ← hp, scaledProfile_scaledNormalizedPoly, mul_comp, C_comp, coeff_C_mul,
    profilePoly_comp_coeff]
  ring

private def observationMap {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun := observedSamples z t
  map_add' w v := funext fun i => coefficient_add w v (samplingParameter z t i)
  map_smul' a w := funext fun i => coefficient_smul a w (samplingParameter z t i)

private def interpolationDataMap {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun := interpolationData z t
  map_add' a b := by
    funext i
    cases i using Fin.cases <;> simp [interpolationData, add_div, sub_div] <;> ring
  map_smul' c a := by
    funext i
    cases i using Fin.cases <;> simp [interpolationData, smul_eq_mul, sub_div] <;> ring

private def scaledProfileMap (M : ℕ) (t : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := scaledProfile (M := M) t
  map_add' p q := by
    simp only [scaledProfile, coeff_add, add_div, add_mul, map_add, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [scaledProfile, coeff_smul, RingHom.id_apply, Finset.smul_sum, smul_monomial,
      smul_eq_mul, mul_div_assoc, mul_assoc]

private def recoveryMap {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) := by
  let reconstruction := (scaledProfileMap (n + 2) t).comp
    ((Lagrange.interpolate Finset.univ (anchoredDepths z)).comp (interpolationDataMap z t))
  exact {
    toFun := fun a i => -((reconstruction a).comp (1 - X)).coeff (i.val + 1)
    map_add' a b := by
      funext i
      simp only [map_add, add_comp, coeff_add, Pi.add_apply, neg_add]
    map_smul' c a := by
      funext i
      simp only [map_smul, smul_comp, coeff_smul, RingHom.id_apply, Pi.smul_apply, smul_neg]
  }

/-- The finite forward operator on the original multiplicity weights and anchored readings. -/
def samplingMatrix {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  LinearMap.toMatrix' (observationMap z t)

private def recoveryMatrix {n : ℕ} (z : Fin (n + 1) → ℝ) (t : ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  LinearMap.toMatrix' (recoveryMap z t)

private lemma recoveryMatrix_mul_samplingMatrix {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) (hinj : Function.Injective z)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    recoveryMatrix z t * samplingMatrix z t = t ^ (n + 2) • 1 := by
  have h : (recoveryMap z t).comp (observationMap z t) =
      (t ^ (n + 2)) • LinearMap.id := by
    apply LinearMap.ext
    intro w
    funext i
    exact recoveredWeight_observed hz hinj ht w i
  rw [recoveryMatrix, samplingMatrix, ← LinearMap.toMatrix'_comp, h, map_smul,
    LinearMap.toMatrix'_id]

private lemma recoveryMatrix_eq_scaled_inv {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) (hinj : Function.Injective z)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    recoveryMatrix z t = t ^ (n + 2) • (samplingMatrix z t)⁻¹ := by
  have hprod := recoveryMatrix_mul_samplingMatrix hz hinj ht
  have hdet : IsUnit (samplingMatrix z t).det := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
    exact isUnit_iff_ne_zero.mpr fun hc => by
      rw [hc, mul_zero] at h
      exact (pow_ne_zero _ (pow_ne_zero _ ht.1.ne')) h.symm
  rw [← Matrix.mul_nonsing_inv_cancel_right (samplingMatrix z t) (recoveryMatrix z t) hdet,
    hprod, Matrix.smul_mul, Matrix.one_mul]

private lemma continuous_samplingParameter {n : ℕ} (z : Fin (n + 1) → ℝ) (i : Fin (n + 2)) :
    Continuous fun t => samplingParameter z t i := by
  unfold samplingParameter parameterAtDepth
  exact Continuous.div (by fun_prop) (by fun_prop) (by intro t; positivity)

private lemma continuous_interpolationData {n : ℕ} (z : Fin (n + 1) → ℝ)
    (a : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    Continuous fun t => interpolationData z t a i := by
  cases i using Fin.cases with
  | zero =>
    simp only [interpolationData, Fin.cases_zero]
    fun_prop
  | succ i =>
    simp only [interpolationData, Fin.cases_succ]
    by_cases hi : z i = 0
    · simp [hi, continuous_const]
    exact continuous_const.div
      ((continuous_const.add (continuous_samplingParameter z i.succ)).mul continuous_const)
      (fun t => mul_ne_zero (parameter_one_add_ne_zero _) hi)

private lemma continuous_interpolatedCoeff {n : ℕ} (z : Fin (n + 1) → ℝ)
    (a : Fin (n + 2) → ℝ) (j : ℕ) :
    Continuous fun t => (Lagrange.interpolate Finset.univ (anchoredDepths z)
      (interpolationData z t a)).coeff j := by
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_interpolationData z a i).mul continuous_const

private lemma continuous_recoveredWeight {n : ℕ} (z : Fin (n + 1) → ℝ)
    (a : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    Continuous fun t => recoveredWeight z t a i := by
  simp only [recoveredWeight, scaledProfile, ← C_mul_X_pow_eq_monomial, sum_comp, mul_comp,
    C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
  exact (continuous_finsetSum _ fun j _ =>
    (((continuous_interpolatedCoeff z a j.val).div_const _).mul
      (continuous_id.pow _)).mul continuous_const).neg

private lemma continuous_recoveryMatrix {n : ℕ} (z : Fin (n + 1) → ℝ) :
    Continuous (recoveryMatrix z) := by
  apply continuous_matrix
  intro i j
  simp only [recoveryMatrix, LinearMap.toMatrix'_apply]
  change Continuous fun t => recoveredWeight z t (Pi.single j 1) i
  exact continuous_recoveredWeight z (Pi.single j 1) i

private lemma scaledProfile_zero {n : ℕ} (p : ℝ[X]) :
    scaledProfile (M := n + 2) 0 p = monomial (n + 2) (p.coeff (n + 1) / moment (n + 2)) := by
  unfold scaledProfile
  rw [Finset.sum_eq_single (Fin.last (n + 1))]
  · simp
  · intro j _ hj
    have hij : j.val ≠ n + 1 := fun eq => hj (Fin.ext eq)
    have hp : n + 1 - j.val ≠ 0 := by have := j.isLt; omega
    simp [hp]
  · simp

private def limitDirection {n : ℕ} (i : Fin (n + 2)) : ℝ :=
  -((1 - X : ℝ[X]) ^ (n + 2)).coeff (i.val + 1) / moment (n + 2)

private def limitReadout {n : ℕ} (z : Fin (n + 1) → ℝ) (a : Fin (n + 2) → ℝ) : ℝ :=
  ∑ j : Fin (n + 2), interpolationData z 0 a j /
    ∏ l ∈ Finset.univ.erase j, (anchoredDepths z j - anchoredDepths z l)

/-- The positive reading's barycentric weight includes the depth factor from the anchor. -/
def relativeDepthWeight {n : ℕ} (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (z i * ∏ l ∈ Finset.univ.erase i.succ,
      (anchoredDepths z i.succ - anchoredDepths z l))⁻¹

/-- The limiting inverse is the outer product of the highest-degree weight direction and
the highest-coefficient interpolation functional for the anchored depths. -/
def limitingMatrix {n : ℕ} (z : Fin (n + 1) → ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.vecMulVec limitDirection (fun j => limitReadout z (Pi.single j 1))

private lemma recoveredWeight_at_zero {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, 0 < z i) (hinj : Function.Injective z)
    (a : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    recoveredWeight z 0 a i = limitDirection i * limitReadout z a := by
  let p := Lagrange.interpolate Finset.univ (anchoredDepths z) (interpolationData z 0 a)
  have hv : Set.InjOn (anchoredDepths z) ↑(Finset.univ : Finset (Fin (n + 2))) :=
    (anchoredDepths_injective hinj hz).injOn
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 2))).card :=
    Lagrange.degree_interpolate_lt _ hv
  have heval (j : Fin (n + 2)) : p.eval (anchoredDepths z j) = interpolationData z 0 a j :=
    Lagrange.eval_interpolate_at_node _ hv (Finset.mem_univ j)
  have htop : p.coeff (n + 1) = limitReadout z a := by
    simpa [limitReadout, heval] using
      (Lagrange.coeff_eq_sum hv hdeg)
  change -((scaledProfile (M := n + 2) 0 p).comp (1 - X)).coeff (i.val + 1) = _
  rw [scaledProfile_zero, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
    coeff_C_mul, limitDirection, htop]
  ring

private lemma recoveryMatrix_zero {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, 0 < z i) (hinj : Function.Injective z) :
    recoveryMatrix z 0 = limitingMatrix z := by
  ext i j
  rw [recoveryMatrix, LinearMap.toMatrix'_apply]
  exact recoveredWeight_at_zero hz hinj _ _

/-- The inverse of the original anchored sampling matrix, multiplied by the highest power
of the depth scale, converges from above to the explicit limiting matrix. -/
theorem scaled_inverse_tendsto {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) (hinj : Function.Injective z) :
    Tendsto (fun t : ℝ => t ^ (n + 2) • (samplingMatrix z t)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (limitingMatrix z)) := by
  have h := (continuous_recoveryMatrix z).continuousWithinAt (s := Ioi (0 : ℝ))
    (x := (0 : ℝ))
  rw [ContinuousWithinAt, recoveryMatrix_zero (fun i => (hz i).1) hinj] at h
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact recoveryMatrix_eq_scaled_inv hz hinj ht

private lemma limitDirection_last_ne_zero {n : ℕ} :
    limitDirection (n := n) (Fin.last (n + 1)) ≠ 0 := by
  have heq : (1 - X : ℝ[X]) = C (-1) * (X + C (-1)) := by
    simp only [map_neg, map_one]
    ring
  have hc : ((1 - X : ℝ[X]) ^ (n + 2)).coeff (n + 2) = (-1 : ℝ) ^ (n + 2) := by
    rw [heq, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]
    simp
  change -((1 - X : ℝ[X]) ^ (n + 2)).coeff (n + 2) / moment (n + 2) ≠ 0
  rw [hc]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    (moment_pos (by omega)).ne'

private lemma limitReadout_single_succ {n : ℕ} (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    limitReadout z (Pi.single i.succ 1) = -relativeDepthWeight z i := by
  unfold limitReadout
  rw [Finset.sum_eq_single i.succ]
  · simp [interpolationData, samplingParameter, parameter_zero, Pi.single_apply,
      (Fin.succ_ne_zero i).symm, relativeDepthWeight, div_eq_mul_inv, mul_comm]
  · intro j _ hji
    cases j using Fin.cases with
    | zero => simp [interpolationData]
    | succ j =>
      have hji' : j ≠ i := fun he => hji (congrArg Fin.succ he)
      simp [interpolationData, Pi.single_apply, (Fin.succ_ne_zero i).symm, hji']
  · simp

private lemma limitReadout_single_zero {n : ℕ} (z : Fin (n + 1) → ℝ) :
    limitReadout z (Pi.single 0 1) = ∑ i, relativeDepthWeight z i := by
  simp [limitReadout, Fin.sum_univ_succ, interpolationData, samplingParameter, parameter_zero,
    Fin.succ_ne_zero, relativeDepthWeight, div_eq_mul_inv, mul_comm]

private lemma relativeDepthWeight_ne_zero {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, 0 < z i) (hinj : Function.Injective z) (i : Fin (n + 1)) :
    relativeDepthWeight z i ≠ 0 := by
  have hnodes := anchoredDepths_injective hinj hz
  exact inv_ne_zero (mul_ne_zero (hz i).ne' (Finset.prod_ne_zero_iff.mpr fun l hl =>
    sub_ne_zero.mpr fun he => (Finset.mem_erase.mp hl).1 (hnodes he.symm)))

private lemma limitingMatrix_ne_zero {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, 0 < z i) (hinj : Function.Injective z) : limitingMatrix z ≠ 0 := by
  intro h
  have he := congrFun (congrFun h (Fin.last (n + 1))) (0 : Fin (n + 1)).succ
  change limitDirection (Fin.last (n + 1)) * limitReadout z (Pi.single (0 : Fin (n + 1)).succ 1)
      = 0 at he
  rw [limitReadout_single_succ] at he
  exact (mul_ne_zero (limitDirection_last_ne_zero (n := n))
    (neg_ne_zero.mpr (relativeDepthWeight_ne_zero hz hinj 0))) he

/-- The limiting operator has one-dimensional image. -/
theorem limitingMatrix_rank {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, 0 < z i) (hinj : Function.Injective z) :
    (limitingMatrix z).rank = 1 := by
  have hle : (limitingMatrix z).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hne : (limitingMatrix z).rank ≠ 0 := by
    intro h
    have hr := Submodule.finrank_eq_zero.mp h
    have hl : (limitingMatrix z).mulVecLin = 0 := LinearMap.range_eq_bot.mp hr
    apply limitingMatrix_ne_zero hz hinj
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_apply'] using hl
  omega

open scoped Matrix.Norms.Operator

private lemma norm_limitDirection {n : ℕ} (i : Fin (n + 2)) :
    ‖limitDirection i‖ = ((n + 2).choose (i.val + 1) : ℝ) / moment (n + 2) := by
  have heq : (1 - X : ℝ[X]) = C (-1) * (X + C (-1)) := by
    simp only [map_neg, map_one]
    ring
  have hm : 0 < moment (n + 2) := moment_pos (by omega)
  simp only [limitDirection, heq, mul_pow, ← map_pow, coeff_C_mul, coeff_X_add_C_pow]
  simp [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg hm.le]

private lemma limitingMatrix_norm {n : ℕ} (z : Fin (n + 1) → ℝ) :
    ‖limitingMatrix z‖ =
      ((n + 2).choose ((n + 2) / 2) : ℝ) / moment (n + 2) *
        (|∑ i, relativeDepthWeight z i| + ∑ i, |relativeDepthWeight z i|) := by
  let i₀ : Fin (n + 2) := ⟨(n + 2) / 2 - 1, by omega⟩
  have hmid : i₀.val + 1 = (n + 2) / 2 := by dsimp [i₀]; omega
  have hsup : (Finset.univ : Finset (Fin (n + 2))).sup
      (fun i => ‖limitDirection i‖₊) = ‖limitDirection i₀‖₊ := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => ‖limitDirection i‖₊) (Finset.mem_univ i₀))
    change ‖limitDirection i‖ ≤ ‖limitDirection i₀‖
    rw [norm_limitDirection, norm_limitDirection, hmid]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_middle (i.val + 1) (n + 2))
      (moment_pos (by omega)).le
  rw [Matrix.linfty_opNorm_def]
  simp only [limitingMatrix, Matrix.vecMulVec_apply, nnnorm_mul, ← Finset.mul_sum,
    ← Finset.sup_mul₀, hsup, NNReal.coe_mul, NNReal.coe_sum, coe_nnnorm]
  rw [norm_limitDirection, hmid, Fin.sum_univ_succ, limitReadout_single_zero]
  simp [limitReadout_single_succ, Real.norm_eq_abs]

/-- The maximum-norm error amplification has a finite positive leading constant. -/
theorem inverse_norm_tendsto {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : ∀ i, z i ∈ Ioc (0 : ℝ) 1) (hinj : Function.Injective z) :
    0 < ‖limitingMatrix z‖ ∧
      Tendsto (fun t : ℝ => t ^ (n + 2) * ‖(samplingMatrix z t)⁻¹‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖limitingMatrix z‖) ∧
      ‖limitingMatrix z‖ =
        ((n + 2).choose ((n + 2) / 2) : ℝ) / moment (n + 2) *
          (|∑ i, relativeDepthWeight z i| + ∑ i, |relativeDepthWeight z i|) := by
  refine ⟨norm_pos_iff.mpr (limitingMatrix_ne_zero (fun i => (hz i).1) hinj), ?_,
    limitingMatrix_norm z⟩
  have h := (scaled_inverse_tendsto hz hinj).norm
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]


private def commonInterpolation (P : ℝ[X]) (t : ℝ) : ℝ[X] :=
  C (t * P.eval 0 / 4) - P.divX

private def witnessReadings {n : ℕ} (z : Fin (n+1) → ℝ) (P : ℝ[X]) (t : ℝ) :
    Fin (n+2) → ℝ :=
  Fin.cases (P.eval 0) (fun i =>
    P.eval 0 - (1 + samplingParameter z t i.succ) *
      (P.eval 0 - P.eval (z i) + t * z i * P.eval 0 / 4))

private theorem parameterAtDepth_nonneg_le {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 ≤ parameterAtDepth r ∧ parameterAtDepth r ≤ r := by
  have hs : 0 ≤ Real.sqrt (1 - r) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr.2)
  have hs1 : Real.sqrt (1 - r) ≤ 1 := by
    nlinarith [hr.1]
  have hk₀ : 0 ≤ parameterAtDepth r := by
    unfold parameterAtDepth
    exact div_nonneg (sub_nonneg.mpr hs1) (by positivity)
  have hk₁ : parameterAtDepth r ≤ 1 := by
    unfold parameterAtDepth
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  refine ⟨hk₀, ?_⟩
  calc
    parameterAtDepth r ≤ depth (parameterAtDepth r) := ?_
    _ = r := depth_parameterAtDepth_of_Ioc hr
  unfold depth
  apply (le_div_iff₀ (by positivity)).2
  have hpow : (1 + parameterAtDepth r)^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk₁) (show 0 ≤ 3 + parameterAtDepth r by linarith)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow hk₀

private theorem commonInterpolation_degree (n : ℕ) {P : ℝ[X]} (t : ℝ)
    (hP : P.natDegree ≤ n+2) : (commonInterpolation P t).natDegree ≤ n+1 := by
  unfold commonInterpolation
  apply (natDegree_sub_le _ _).trans
  rw [max_le_iff, natDegree_C, natDegree_divX_eq_natDegree_tsub_one]
  omega

private theorem commonInterpolation_at_node {n : ℕ} (z : Fin (n+1) → ℝ)
    (P : ℝ[X]) (t : ℝ) (hP : P.coeff 1 = 0) (hz : ∀ i, 0 < z i) (i : Fin (n+2)) :
    (commonInterpolation P t).eval (anchoredDepths z i) =
      interpolationData z t (witnessReadings z P t) i := by
  cases i using Fin.cases with
  | zero =>
    simp [commonInterpolation, anchoredDepths, interpolationData, witnessReadings,
      ← coeff_zero_eq_eval_zero, hP]
  | succ i =>
    have hPval := congrArg (eval (z i)) (X_mul_divX_add P)
    simp only [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at hPval
    simp only [commonInterpolation, anchoredDepths, interpolationData, witnessReadings,
      Fin.cases_succ, Fin.cases_zero, eval_sub, eval_C]
    apply (eq_div_iff (mul_ne_zero (parameter_one_add_ne_zero _) (hz i).ne')).2
    change (t * P.eval 0 / 4 - P.divX.eval (z i)) *
      ((1 + samplingParameter z t i.succ) * z i) = _
    linear_combination
      -(1 + samplingParameter z t i.succ) * hPval

private theorem witnessReadings_norm {n : ℕ} {z : Fin (n+1) → ℝ} {P : ℝ[X]} {t : ℝ}
    (hP : ∀ x ∈ Icc (0:ℝ) 1, |P.eval x| ≤ 1) (hz : ∀ i, z i ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖witnessReadings z P t‖ ≤ 1 + 3*t := by
  have ht₀ := ht.1.le
  have ha := hP 0 (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs]
  cases i using Fin.cases with
  | zero =>
    simp only [witnessReadings, Fin.cases_zero]
    linarith
  | succ i =>
    set k := samplingParameter z t i.succ
    have htz : t*z i ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos ht.1 (hz i).1, (mul_le_mul_of_nonneg_right ht.2 (hz i).1.le).trans
        (by simpa using (hz i).2)⟩
    have hk : 0 ≤ k ∧ k ≤ t*z i := by
      change _ at htz
      simpa [k, samplingParameter, anchoredDepths] using parameterAtDepth_nonneg_le htz
    have hki : k ≤ t := hk.2.trans (by simpa using mul_le_mul_of_nonneg_left (hz i).2 ht₀)
    have hki1 : k ≤ 1 := hki.trans ht.2
    have hx := hP (z i) ⟨(hz i).1.le, (hz i).2⟩
    have hdiff : |P.eval 0 - P.eval (z i)| ≤ 2 := by
      calc
        |P.eval 0 - P.eval (z i)| ≤ |P.eval 0| + |P.eval (z i)| := abs_sub _ _
        _ ≤ 2 := by linarith
    have hterm₁ : |k * (P.eval 0 - P.eval (z i))| ≤ 2*t := by
      rw [abs_mul, abs_of_nonneg hk.1]
      nlinarith [mul_le_mul_of_nonneg_left hdiff hk.1]
    have hterm₂ : |(1 + k) * (t * z i * P.eval 0 / 4)| ≤ t / 2 := by
      have hk' : 0 ≤ 1+k := by linarith [hk.1]
      have htk : 0 ≤ (1+k)*t := mul_nonneg hk' ht₀
      have hb₁ : 0 ≤ (1+k) * t * z i := mul_nonneg htk (hz i).1.le
      have hb₂ : (1+k) * t * z i ≤ 2*t := by
        calc
          (1+k)*t*z i ≤ (1+k)*t*1 := mul_le_mul_of_nonneg_left (hz i).2 htk
          _ ≤ 2*t := by nlinarith [mul_le_mul_of_nonneg_right hki1 ht₀]
      rw [abs_mul, abs_of_nonneg hk', abs_div,
        abs_mul, abs_of_nonneg (mul_nonneg ht₀ (hz i).1.le), abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
      nlinarith [mul_le_mul_of_nonneg_left ha hb₁]
    simp only [witnessReadings, Fin.cases_succ]
    change |P.eval 0 - (1+k) * (P.eval 0 - P.eval (z i) + t*z i*P.eval 0/4)| ≤ _
    rw [show P.eval 0 - (1+k)*(P.eval 0 - P.eval (z i) + t*z i*P.eval 0/4) =
      (P.eval (z i) - k*(P.eval 0 - P.eval (z i))) - (1+k)*(t*z i*P.eval 0/4) by ring]
    have hbound := (abs_sub (P.eval (z i) - k * (P.eval 0 - P.eval (z i)))
      ((1 + k) * (t * z i * P.eval 0 / 4))).trans
      (add_le_add (abs_sub _ _) le_rfl)
    linarith

private def commonCoordinate {n : ℕ} (P : ℝ[X]) (i : Fin (n+2)) (t : ℝ) : ℝ :=
  -((scaledProfile (M := n+2) t (commonInterpolation P t)).comp (1-X)).coeff (i.val+1)

private theorem commonCoordinate_continuous {n : ℕ} (P : ℝ[X]) (i : Fin (n+2)) :
    Continuous (commonCoordinate P i) := by
  change Continuous (fun t => commonCoordinate P i t)
  simp only [commonCoordinate, scaledProfile, ← C_mul_X_pow_eq_monomial, sum_comp, mul_comp,
    C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul, commonInterpolation, coeff_sub, coeff_C]
  apply Continuous.neg
  apply continuous_finsetSum
  intro j _
  refine Continuous.mul (Continuous.mul (Continuous.div_const ?_ _) (continuous_id.pow _))
      continuous_const
  split_ifs <;> fun_prop

private theorem commonCoordinate_at_zero {n : ℕ} (P : ℝ[X]) (i : Fin (n+2)) :
    commonCoordinate P i 0 = limitDirection i * (-P.coeff (n+2)) := by
  have hp : (commonInterpolation P 0).coeff (n+1) = -P.coeff (n+2) := by
    simp [commonInterpolation, Nat.add_assoc]
  rw [commonCoordinate, scaledProfile_zero, ← C_mul_X_pow_eq_monomial,
    mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, hp, limitDirection]
  ring

private theorem commonCoordinate_bound {n : ℕ} (P : ℝ[X]) (i : Fin (n+2)) {t : ℝ}
    (hdeg : P.natDegree ≤ n+2) (hlinear : P.coeff 1 = 0)
    (hbounded : ∀ x ∈ Icc (0:ℝ) 1, |P.eval x| ≤ 1)
    (ht : t ∈ Ioc (0:ℝ) 1) {z : Fin (n+1) → ℝ}
    (hz : ∀ j, z j ∈ Ioc (0:ℝ) 1) (hinj : Function.Injective z) :
    ‖commonCoordinate P i t‖ ≤ (t ^ (n+2) * ‖(samplingMatrix z t)⁻¹‖) * (1 + 3*t) := by
  have hpos j := (hz j).1
  have hv : Set.InjOn (anchoredDepths z) ↑(Finset.univ : Finset (Fin (n+2))) :=
    (anchoredDepths_injective hinj hpos).injOn
  have hp : (commonInterpolation P t).degree <
      (Finset.univ : Finset (Fin (n+2))).card := by
    apply degree_le_natDegree.trans_lt
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot,
      WithBot.coe_lt_coe] using Nat.lt_succ_of_le (commonInterpolation_degree n t hdeg)
  have hi : commonInterpolation P t =
      Lagrange.interpolate Finset.univ (anchoredDepths z)
        (interpolationData z t (witnessReadings z P t)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hv hp
      (fun j _ => commonInterpolation_at_node z P t hlinear hpos j)
  have hco : commonCoordinate P i t =
      (Matrix.mulVec (recoveryMatrix z t) (witnessReadings z P t)) i := by
    rw [recoveryMatrix, LinearMap.toMatrix'_mulVec, commonCoordinate, hi]
    rfl
  have hn := (norm_le_pi_norm (Matrix.mulVec (recoveryMatrix z t) (witnessReadings z P t)) i).trans
    (Matrix.linfty_opNorm_mulVec (recoveryMatrix z t) (witnessReadings z P t))
  rw [hco, recoveryMatrix_eq_scaled_inv hz hinj ht, norm_smul,
    Real.norm_of_nonneg (pow_nonneg ht.1.le _)] at *
  exact hn.trans (mul_le_mul_of_nonneg_left (witnessReadings_norm hbounded hz ht)
    (mul_nonneg (pow_nonneg ht.1.le _) (norm_nonneg _)))

/-- A degree-constrained polynomial gives a leading lower bound uniform in the sampling nodes. -/
theorem eventually_lower_of_bounded_polynomial (n : ℕ) (P : ℝ[X])
    (hdeg : P.natDegree ≤ n+2) (hlinear : P.coeff 1 = 0)
    (hbounded : ∀ x ∈ Icc (0:ℝ) 1, |P.eval x| ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ z : Fin (n+1) → ℝ,
      (∀ j, z j ∈ Ioc (0:ℝ) 1) → Function.Injective z →
      ((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) * |P.coeff (n+2)| - ε ≤
        t ^ (n+2) * ‖(samplingMatrix z t)⁻¹‖ := by
  let i : Fin (n+2) := ⟨(n+2)/2 - 1, by omega⟩
  have hi : i.val+1 = (n+2)/2 := by dsimp [i]; omega
  have hdenom : Continuous fun t : ℝ => 1 + 3*t := by fun_prop
  have hd : ContinuousAt (fun t : ℝ => ‖commonCoordinate P i t‖ / (1 + 3*t)) 0 :=
    (commonCoordinate_continuous P i).norm.continuousAt.div hdenom.continuousAt (by norm_num)
  have hzero : ‖commonCoordinate P i 0‖ / (1 + 3*0) =
      ((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) * |P.coeff (n+2)| := by
    rw [commonCoordinate_at_zero, norm_mul, norm_limitDirection, hi, norm_neg, Real.norm_eq_abs]
    simp
  have hlim : Tendsto (fun t : ℝ => ‖commonCoordinate P i t‖ / (1 + 3*t))
      (𝓝[>] (0:ℝ))
      (𝓝 (((n+2).choose ((n+2)/2) : ℝ) / moment (n+2) * |P.coeff (n+2)|)) := by
    rw [← hzero]
    exact hd.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    hlim.eventually (Ioi_mem_nhds (sub_lt_self _ hε))] with t ht hclose z hz hinj
  have hdt : 0 < 1 + 3*t := by linarith [ht.1]
  exact hclose.le.trans ((div_le_iff₀ hdt).mpr
    (commonCoordinate_bound P i hdeg hlinear hbounded ht hz hinj))


def triplePositiveFactor (t z : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - t * z)) / (2 * z ^ 2)
def tripleAnchorFactor (t z : ℝ) : ℝ :=
  triplePositiveFactor t z - t / (4 * z)

private lemma tripleAnchorFactor_eq {t z : ℝ} (hz : 0 < z) (h : t * z ≤ 1) :
    tripleAnchorFactor t z = (1 + Real.sqrt (1 - t * z)) ^ 2 / (4 * z ^ 2) := by
  unfold tripleAnchorFactor triplePositiveFactor
  have hs := Real.sq_sqrt (sub_nonneg.mpr h)
  field_simp [hz.ne']
  nlinarith only [hs]

private lemma tripleInterpolationDatum {t z : ℝ} (hz : 0 < z) (a b : ℝ) :
    (a - b) / ((1 + parameterAtDepth (t * z)) * z) =
      t * a / 4 + z * (tripleAnchorFactor t z * a - triplePositiveFactor t z * b) := by
  have hs : 1 + Real.sqrt (1 - t * z) ≠ 0 := by positivity
  have hp : 1 + parameterAtDepth (t * z) = 2 / (1 + Real.sqrt (1 - t * z)) := by
    rw [parameterAtDepth]
    field_simp [hs]
    ring
  rw [hp]
  unfold tripleAnchorFactor triplePositiveFactor
  field_simp [hs, hz.ne']
  ring

private lemma triple_recoveredWeight {t x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (a : Fin 3 → ℝ) :
    let u := tripleAnchorFactor t x * a 0 - triplePositiveFactor t x * a 1
    let v := tripleAnchorFactor t y * a 0 - triplePositiveFactor t y * a 2
    let p₁ := (y * u - x * v) / (y - x)
    let p₂ := (v - u) / (y - x)
    recoveryMap (![x, y] : Fin 2 → ℝ) t a =
      ![t ^ 3 * a 0 / (4 * moment 1) + 2 * t * p₁ / moment 2 + 3 * p₂ / moment 3,
        -t * p₁ / moment 2 - 3 * p₂ / moment 3,
        p₂ / moment 3] := by
  dsimp only
  let z : Fin 2 → ℝ := ![x, y]
  let u := tripleAnchorFactor t x * a 0 - triplePositiveFactor t x * a 1
  let v := tripleAnchorFactor t y * a 0 - triplePositiveFactor t y * a 2
  let p₁ := (y * u - x * v) / (y - x)
  let p₂ := (v - u) / (y - x)
  let p : ℝ[X] := C (t * a 0 / 4) + C p₁ * X + C p₂ * X ^ 2
  have hy : 0 < y := hx.trans hxy
  have hzpos (i : Fin 2) : 0 < z i := by
    fin_cases i
    · exact hx
    · exact hy
  have hz : Function.Injective z := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy.ne h).elim
    · exact (hxy.ne h.symm).elim
    · rfl
  have hdeg : p.degree < (Finset.univ : Finset (Fin 3)).card := by
    have hnat : p.natDegree ≤ 2 := by
      dsimp [p]
      compute_degree
    have hlt : p.natDegree < 3 := by omega
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  have hp : p = Lagrange.interpolate Finset.univ (anchoredDepths z) (interpolationData z t a) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (anchoredDepths_injective hz hzpos).injOn hdeg
    intro i _
    fin_cases i
    · simp [p, anchoredDepths, interpolationData]
    · change p.eval x = (a 0 - a 1) / ((1 + parameterAtDepth (t * x)) * x)
      rw [tripleInterpolationDatum hx]
      simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      change _ = t * a 0 / 4 + x * u
      dsimp [p₁, p₂]
      field_simp [(sub_pos.mpr hxy).ne']
      ring
    · change p.eval y = (a 0 - a 2) / ((1 + parameterAtDepth (t * y)) * y)
      rw [tripleInterpolationDatum hy]
      simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      change _ = t * a 0 / 4 + y * v
      dsimp [p₁, p₂]
      field_simp [(sub_pos.mpr hxy).ne']
      ring
  have hc₀ : p.coeff 0 = t * a 0 / 4 := by
    simp [p, coeff_add, coeff_C_mul]
  have hc₁ : p.coeff 1 = p₁ := by
    simp [p, coeff_add, coeff_C_mul, coeff_X_pow]
  have hc₂ : p.coeff 2 = p₂ := by
    simp [p, coeff_add, coeff_C_mul, coeff_X_pow]
  have hs :
      scaledProfile (M := 3) t p =
        C (t * a 0 / 4 / moment 1 * t^2) * X +
        C (p₁ / moment 2 * t) * X^2 +
        C (p₂ / moment 3) * X^3 := by
    simp [scaledProfile, Fin.sum_univ_three, hc₀, hc₁, hc₂, ← C_mul_X_pow_eq_monomial]
  change recoveryMap z t a = _
  funext i
  change -(((scaledProfile (M := 3) t
    (Lagrange.interpolate Finset.univ (anchoredDepths z) (interpolationData z t a))).comp
    (1 - X)).coeff (i.val + 1)) = _
  rw [← hp, hs]
  fin_cases i <;>
    simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp, coeff_add, coeff_C_mul] <;>
    norm_num [show (1 - X : ℝ[X]) ^ 2 = 1 - C 2 * X + X ^ 2 by rw [C_ofNat]; ring,
      show (1 - X : ℝ[X]) ^ 3 = 1 - C 3 * X + C 3 * X ^ 2 - X ^ 3 by
        rw [C_ofNat]; ring,
      coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X, p₁, p₂, u, v] <;>
    ring

def tripleScaledRecovery (t x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := (tripleAnchorFactor t x - tripleAnchorFactor t y) / (y - x)
  let b := tripleAnchorFactor t y
  let c := triplePositiveFactor t x / (y - x)
  let d := triplePositiveFactor t y / (y - x)
  !![t ^ 3 / 4 - (8 - 4 * (t * y)) * a + 4 * t * b,
      (8 - 4 * (t * y)) * c, -(8 - 4 * (t * x)) * d;
    (8 - 2 * (t * y)) * a - 2 * t * b,
      -(8 - 2 * (t * y)) * c, (8 - 2 * (t * x)) * d;
    -(8 / 3) * a, (8 / 3) * c, -(8 / 3) * d]
private lemma tripleScaledRecovery_eq {t x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.pi • recoveryMatrix (![x, y] : Fin 2 → ℝ) t = tripleScaledRecovery t x y := by
  have hm₁ : moment 1 = Real.pi := by simp [moment]
  have hm₂ : moment 2 = Real.pi / 2 := by
    have h := moment_succ_recurrence 0
    norm_num at h
    linarith
  have hm₃ : moment 3 = 3 * Real.pi / 8 := by
    have h := moment_succ_recurrence 1
    norm_num at h
    linarith
  apply Matrix.ext
  intro i j
  have hij := congrFun (triple_recoveredWeight (t := t) hx hxy (Pi.single j 1)) i
  simp only [Matrix.smul_apply, smul_eq_mul, recoveryMatrix, LinearMap.toMatrix'_apply]
  rw [hij]
  fin_cases i <;> fin_cases j <;>
    norm_num [tripleScaledRecovery, Pi.single_apply, hm₁, hm₂, hm₃] <;>
    field_simp [Real.pi_ne_zero, (sub_pos.mpr hxy).ne'] <;> ring

private lemma tripleAnchorFactor_bounds {t x y : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    1 / 4 ≤ tripleAnchorFactor t y ∧
      2 * tripleAnchorFactor t y ≤ (tripleAnchorFactor t x - tripleAnchorFactor t y) / (y - x) := by
  have hy₀ : 0 < y := hx.trans hxy
  have htxy : t * x ≤ t * y := mul_le_mul_of_nonneg_left hxy.le ht.1.le
  have hty : t * y ≤ 1 :=
    (mul_le_mul_of_nonneg_right ht.2 hy₀.le).trans (by simpa using hy)
  have htx := htxy.trans hty
  have hroot : Real.sqrt (1 - t * y) ≤ Real.sqrt (1 - t * x) :=
    Real.sqrt_le_sqrt (by linarith)
  have hb : 1 / 4 ≤ tripleAnchorFactor t y := by
    rw [tripleAnchorFactor_eq hy₀ hty]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [Real.sqrt_nonneg (1 - t * y), sq_nonneg (Real.sqrt (1 - t * y)),
      sq_le_sq₀ hy₀.le zero_le_one |>.2 hy]
  refine ⟨hb, (le_div_iff₀ (sub_pos.mpr hxy)).2 ?_⟩
  let a := tripleAnchorFactor t x
  let b := tripleAnchorFactor t y
  have hab : b * y ^ 2 ≤ a * x ^ 2 := by
    dsimp [a, b]
    rw [tripleAnchorFactor_eq hx htx, tripleAnchorFactor_eq hy₀ hty]
    field_simp [hx.ne', hy₀.ne']
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 1 + Real.sqrt (1 - t * y))
      (by positivity : 0 ≤ 1 + Real.sqrt (1 - t * x)) |>.2 (by linarith)]
  have hxy₂ : 2 * x ^ 2 ≤ y + x := by
    nlinarith only [hxy, mul_nonneg hx.le (sub_nonneg.mpr (hxy.le.trans hy))]
  have hpos : 0 ≤ b * (y - x) := mul_nonneg (by linarith only [hb]) (sub_nonneg.mpr hxy.le)
  have hmul := mul_le_mul_of_nonneg_left hxy₂ hpos
  apply le_of_mul_le_mul_right _ (show 0 < x ^ 2 by positivity)
  change (2 * b * (y - x)) * x ^ 2 ≤ (a - b) * x ^ 2
  nlinarith only [hab, hmul]

lemma tripleScaledRecovery_middle {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    let A := fun i : Fin 3 => tripleScaledRecovery t x y i
    (∀ i j : Fin 3, ‖A i j‖₊ ≤ ‖A 1 j‖₊) ∧ 0 ≤ A 1 0 := by
  let a := (tripleAnchorFactor t x - tripleAnchorFactor t y) / (y - x)
  let b := tripleAnchorFactor t y
  let c := triplePositiveFactor t x / (y - x)
  let d := triplePositiveFactor t y / (y - x)
  let A := tripleScaledRecovery t x y
  have hy₀ : 0 < y := hx.trans hxy
  have hty₀ : 0 ≤ t * y := mul_nonneg ht.1.le hy₀.le
  have htx₀ : 0 ≤ t * x := mul_nonneg ht.1.le hx.le
  have hty₁ : t * y ≤ 1 :=
    (mul_le_mul_of_nonneg_right ht.2 hy₀.le).trans (by simpa using hy)
  have htx₁ : t * x ≤ 1 := (mul_le_mul_of_nonneg_left hxy.le ht.1.le).trans hty₁
  obtain ⟨hb, hab⟩ := tripleAnchorFactor_bounds ht hx hxy hy
  change 1 / 4 ≤ b at hb
  change 2 * b ≤ a at hab
  have hb₀ : 0 ≤ b := by linarith
  have ha : 1 / 2 ≤ a := by linarith
  have ha₀ : 0 ≤ a := by linarith
  have htwo : 2 * t * b ≤ a := by
    linarith only [hab, mul_nonneg (sub_nonneg.mpr ht.2) hb₀]
  have hgap : 0 < y - x := sub_pos.mpr hxy
  have hc : 0 ≤ c := by
    dsimp [c, triplePositiveFactor]
    positivity
  have hd : 0 ≤ d := by
    dsimp [d, triplePositiveFactor]
    positivity
  have ht₃ : t ^ 3 ≤ 1 := by
    simpa using (pow_le_pow_left₀ ht.1.le ht.2 3)
  let mid := (8 - 2 * (t * y)) * a - 2 * t * b
  have hmid : 5 * a ≤ mid := by
    dsimp [mid]
    nlinarith only [htwo, mul_nonneg (sub_nonneg.mpr hty₁) ha₀]
  have hmid₀ : 0 ≤ mid := by linarith only [hmid, ha₀]
  have hrow₀ : |t ^ 3 / 4 - (8 - 4 * (t * y)) * a + 4 * t * b| ≤ mid := by
    apply abs_le.mpr
    constructor
    · dsimp [mid]
      nlinarith only [mul_nonneg hty₀ ha₀, mul_nonneg ht.1.le hb₀,
        pow_nonneg ht.1.le 3]
    · dsimp [mid]
      nlinarith only [ha, htwo, ht₃, mul_nonneg (sub_nonneg.mpr hty₁) ha₀]
  have hrow₂ : |-(8 / 3) * a| ≤ mid := by
    rw [abs_of_nonpos (by linarith only [ha₀])]
    linarith only [hmid, ha₀]
  have hcol {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) :
      |(8 - 4 * p) * q| ≤ |(8 - 2 * p) * q| ∧
        |(8 / 3) * q| ≤ |(8 - 2 * p) * q| := by
    have h₁ : 0 ≤ (8 - 4 * p) * q := mul_nonneg (by linarith) hq
    have h₂ : 0 ≤ (8 - 2 * p) * q := mul_nonneg (by linarith) hq
    have h₃ : 0 ≤ (8 / 3) * q := by positivity
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg h₃]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hq,
      mul_le_mul_of_nonneg_right (by linarith) hq⟩
  have hcy := hcol hty₀ hty₁ hc
  have hdx := hcol htx₀ htx₁ hd
  have hdom (i j : Fin 3) : ‖A i j‖₊ ≤ ‖A 1 j‖₊ := by
    change ‖A i j‖ ≤ ‖A 1 j‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    fin_cases i <;> fin_cases j
    · change |t ^ 3 / 4 - (8 - 4 * (t * y)) * a + 4 * t * b| ≤ |mid|
      simpa only [abs_of_nonneg hmid₀] using hrow₀
    · change |(8 - 4 * (t * y)) * c| ≤ |(-(8 - 2 * (t * y))) * c|
      simpa only [neg_mul, abs_neg] using hcy.1
    · change |(-(8 - 4 * (t * x))) * d| ≤ |(8 - 2 * (t * x)) * d|
      simpa only [neg_mul, abs_neg] using hdx.1
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · change |-(8 / 3) * a| ≤ |mid|
      simpa only [abs_of_nonneg hmid₀] using hrow₂
    · change |(8 / 3) * c| ≤ |(-(8 - 2 * (t * y))) * c|
      simpa only [neg_mul, abs_neg] using hcy.2
    · change |-(8 / 3) * d| ≤ |(8 - 2 * (t * x)) * d|
      simpa only [neg_mul, abs_neg] using hdx.2
  exact ⟨hdom, hmid₀⟩
private lemma tripleScaledRecovery_norm {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    ‖tripleScaledRecovery t x y‖ =
      (8 - 2 * (t * y)) * (1 + Real.sqrt (1 - t * x)) / (x ^ 2 * (y - x)) +
        (-2 * t + t ^ 2 * (x + y) / 2) / (x * y) := by
  let A := tripleScaledRecovery t x y
  obtain ⟨hdom, hmid₀⟩ := tripleScaledRecovery_middle ht hx hxy hy
  have hsup : Finset.univ.sup (fun i : Fin 3 => ∑ j : Fin 3, ‖A i j‖₊) =
      ∑ j : Fin 3, ‖A 1 j‖₊ :=
    le_antisymm (Finset.sup_le fun i _ => Finset.sum_le_sum fun j _ => hdom i j)
      (Finset.le_sup (f := fun i : Fin 3 => ∑ j : Fin 3, ‖A i j‖₊) (Finset.mem_univ 1))
  change ‖A‖ = _
  rw [Matrix.linfty_opNorm_def, hsup]
  simp only [Fin.sum_univ_three]
  have hty : t * y ≤ 1 := (mul_le_mul_of_nonneg_right ht.2 (hx.trans hxy).le).trans (by simpa using hy)
  have htx := (mul_le_mul_of_nonneg_left hxy.le ht.1.le).trans hty
  have hpos (r : ℝ) : 0 ≤ triplePositiveFactor t r / (y - x) := by unfold triplePositiveFactor; positivity
  change ‖A 1 0‖ + ‖(-(8 - 2 * (t * y))) * (triplePositiveFactor t x / (y - x))‖ +
    ‖(8 - 2 * (t * x)) * (triplePositiveFactor t y / (y - x))‖ = _
  rw [Real.norm_of_nonneg hmid₀, neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg (by linarith) (hpos x)),
    Real.norm_of_nonneg (mul_nonneg (by linarith) (hpos y))]
  dsimp [A, tripleScaledRecovery, tripleAnchorFactor, triplePositiveFactor]
  field_simp [hx.ne', (hx.trans hxy).ne', (sub_pos.mpr hxy).ne']
  ring

lemma tripleScaledRecovery_eq_scaled_inv {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    (fun i : Fin 3 => tripleScaledRecovery t x y i) =
      Real.pi • (t ^ 3 • (samplingMatrix (![x, y] : Fin 2 → ℝ) t)⁻¹) := by
  change tripleScaledRecovery t x y = _
  let z : Fin 2 → ℝ := ![x, y]
  have hz (i : Fin 2) : z i ∈ Ioc (0 : ℝ) 1 := by
    fin_cases i
    · exact ⟨hx, hxy.le.trans hy⟩
    · exact ⟨hx.trans hxy, hy⟩
  have hzinj : Function.Injective z := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy.ne h).elim
    · exact (hxy.ne h.symm).elim
    · rfl
  have he := recoveryMatrix_eq_scaled_inv hz hzinj ht
  rw [← tripleScaledRecovery_eq hx hxy, show (![x, y] : Fin 2 → ℝ) = z from rfl, he]

/-- At three supported multiplicities the scaled inverse norm has an explicit row sum. -/
theorem three_anchored_inverse_norm {t x y : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    Real.pi * (t ^ 3 * ‖(samplingMatrix (![x, y] : Fin 2 → ℝ) t)⁻¹‖) =
      (8 - 2 * (t * y)) * (1 + Real.sqrt (1 - t * x)) / (x ^ 2 * (y - x)) +
        (-2 * t + t ^ 2 * (x + y) / 2) / (x * y) := by
  have he : tripleScaledRecovery t x y = Real.pi • (t ^ 3 • (samplingMatrix ![x, y] t)⁻¹) :=
    tripleScaledRecovery_eq_scaled_inv ht hx hxy hy
  have h := congrArg norm he
  simpa only [tripleScaledRecovery_norm ht hx hxy hy, norm_smul, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (pow_nonneg ht.1.le 3)] using h.symm
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability
