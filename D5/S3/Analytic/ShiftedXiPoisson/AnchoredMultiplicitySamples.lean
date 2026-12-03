/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Roots]
   utility: none
   digest: Determine the exact anchored sample count for bounded Nyman multiplicities. -/

import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Exact identifiability with a known multiplicity support bound follows from the
polynomial form of the integrated deficit. The coefficient at zero fixes the
first moment. Fewer scalar observations leave a nonzero kernel direction
whose positive and negative parts are indistinguishable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples

open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile)
open D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)

/-- Extend weights on multiplicities 1 through M by zero at higher multiplicities. -/
def finiteMultiplicityWeights {M : ℕ} (w : Fin M → ℝ) (n : ℕ) : ℝ :=
  if h : n < M then w ⟨n,h⟩ else 0

private lemma tsum_extend {M : ℕ} (w : Fin M → ℝ) (f : ℕ → ℝ) :
    (∑' n, finiteMultiplicityWeights w n * f n) = ∑ n : Fin M, w n * f n := by
  have h : (∑' n, finiteMultiplicityWeights w n * f n) =
      ∑ n ∈ Finset.range M, finiteMultiplicityWeights w n * f n := by
    apply tsum_eq_sum
    intro n hn
    simp [finiteMultiplicityWeights, show ¬ n < M by simpa using hn]
  rw [h, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  simp [finiteMultiplicityWeights, n.isLt]

def profilePoly {M : ℕ} (w : Fin M → ℝ) : ℝ[X] :=
  ∑ n : Fin M, C (w n) * (1 - (1 - X) ^ (n.val + 1))

private lemma profilePoly_eval {M : ℕ} (w : Fin M → ℝ) (y : ℝ) :
    (profilePoly w).eval y = multiplicityProfile (finiteMultiplicityWeights w) y := by
  simp [profilePoly, multiplicityProfile, tsum_extend, eval_finsetSum]

lemma profilePoly_degree {M : ℕ} (w : Fin M → ℝ) :
    (profilePoly w).natDegree ≤ M := by
  unfold profilePoly
  refine natDegree_sum_le_of_forall_le Finset.univ _ ?_
  intro n _
  have h : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le (1 : ℝ[X]) X).trans (by simp)
  have hpow : ((1 - X : ℝ[X]) ^ (n.val + 1)).natDegree ≤ n.val + 1 := by
    simpa using natDegree_pow_le_of_le (n.val + 1) h
  have hsub : (1 - (1 - X) ^ (n.val + 1) : ℝ[X]).natDegree ≤ n.val + 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) hpow)
  exact (natDegree_mul_le.trans (by simpa using hsub)).trans n.isLt

lemma profilePoly_coeff_zero {M : ℕ} (w : Fin M → ℝ) :
    (profilePoly w).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, profilePoly_eval]
  simp [multiplicityProfile]

private lemma profilePoly_coeff_one {M : ℕ} (w : Fin M → ℝ) :
    (profilePoly w).coeff 1 = ∑ n : Fin M, (↑n.val + 1 : ℝ) * w n := by
  have h := coeff_derivative (profilePoly w) 0
  norm_num at h
  rw [← h, coeff_zero_eq_eval_zero]
  unfold profilePoly
  simp [derivative_mul, derivative_pow, eval_finsetSum, mul_comm]

def moment (j : ℕ) := ∫ u : ℝ, ((1 + u^2)⁻¹)^j

private lemma moment_integrable {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun u : ℝ => ((1 + u^2)⁻¹)^j) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) ?_
  filter_upwards [] with u
  have h₀ : 0 ≤ (1 + u^2 : ℝ)⁻¹ := by positivity
  have h₁ : (1 + u^2 : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    nlinarith [sq_nonneg u]
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ _)]
  simpa only [pow_one] using pow_le_pow_of_le_one h₀ h₁ hj

lemma moment_pos {j : ℕ} (hj : 1 ≤ j) : 0 < moment j := by
  refine (integral_pos_iff_support_of_nonneg (fun u => by positivity) (moment_integrable hj)).2 ?_
  have h : Function.support (fun u : ℝ => ((1 + u^2)⁻¹)^j) = univ := by
    ext u
    simp only [Function.mem_support, mem_univ, iff_true]
    positivity
  rw [h]
  simp

def normalizedPoly {M : ℕ} (w : Fin M → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range M, monomial j ((profilePoly w).coeff (j+1) * moment (j+1))

lemma normalizedPoly_eval {M : ℕ} (w : Fin M → ℝ) (r : ℝ) :
    (normalizedPoly w).eval r =
      ∑ j ∈ Finset.range M, (profilePoly w).coeff (j+1) * moment (j+1) * r^j := by
  simp [normalizedPoly, eval_finsetSum, eval_monomial]

private lemma profilePoly_eval_shift {M : ℕ} (w : Fin M → ℝ) (y : ℝ) :
    (profilePoly w).eval y =
      ∑ j ∈ Finset.range M, (profilePoly w).coeff (j+1) * y^(j+1) := by
  have hraw := congrArg (Polynomial.eval y) ((profilePoly w).as_sum_range' (M+1)
    (Nat.lt_succ_of_le (profilePoly_degree w)))
  simp [eval_finsetSum, eval_monomial] at hraw
  rw [hraw, Finset.sum_range_succ']
  simp [profilePoly_coeff_zero]

private lemma deficit_integral_eq_poly {M : ℕ} (w : Fin M → ℝ) (r : ℝ) :
    (∫ u : ℝ, multiplicityProfile (finiteMultiplicityWeights w) (r / (1+u^2))) =
      r * (normalizedPoly w).eval r := by
  have he (u : ℝ) :
      multiplicityProfile (finiteMultiplicityWeights w) (r / (1+u^2)) =
        ∑ j ∈ Finset.range M,
          ((profilePoly w).coeff (j+1) * r^(j+1)) * ((1+u^2)⁻¹)^(j+1) := by
    rw [← profilePoly_eval, profilePoly_eval_shift]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_eq_mul_inv, mul_pow, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, normalizedPoly_eval, moment, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  · intro j _
    exact (moment_integrable (Nat.succ_pos _)).const_mul _

lemma normalizedPoly_degree {M : ℕ} (w : Fin M → ℝ) :
    (normalizedPoly w).natDegree ≤ M - 1 := by
  unfold normalizedPoly
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j hj
  exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hj; omega)

lemma normalizedPoly_coeff {M : ℕ} (w : Fin M → ℝ) {j : ℕ} (hj : j < M) :
    (normalizedPoly w).coeff j = (profilePoly w).coeff (j+1) * moment (j+1) := by
  unfold normalizedPoly
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [coeff_monomial, hb]
  · intro hn
    exact (hn (Finset.mem_range.mpr hj)).elim

lemma profilePoly_comp_coeff {M : ℕ} (w : Fin M → ℝ) (i : Fin M) :
    ((profilePoly w).comp (1-X)).coeff (i.val+1) = -w i := by
  unfold profilePoly
  simp only [sum_comp, mul_comp, C_comp, sub_comp, one_comp, pow_comp, X_comp, sub_sub_cancel,
    finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_one, Nat.succ_ne_zero, ite_false, zero_sub,
    coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hn : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [hn]
  · simp

lemma eq_weights_of_normalizedPoly_eq {M : ℕ} {w v : Fin M → ℝ}
    (he : normalizedPoly w = normalizedPoly v) : w = v := by
  have hpoly : profilePoly w = profilePoly v := by
    ext j
    rcases j with _ | j
    · simp [profilePoly_coeff_zero]
    · by_cases hj : j < M
      · have h := congrArg (fun p : ℝ[X] => p.coeff j) he
        rw [normalizedPoly_coeff _ hj, normalizedPoly_coeff _ hj] at h
        exact mul_right_cancel₀ (moment_pos (Nat.succ_pos _)).ne' h
      · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
        · exact (profilePoly_degree v).trans_lt (by omega)
        · exact (profilePoly_degree w).trans_lt (by omega)
  funext i
  have hc := congrArg (fun p : ℝ[X] => (p.comp (1-X)).coeff (i.val+1)) hpoly
  simp only [profilePoly_comp_coeff, neg_inj] at hc
  exact hc

def depth (k : ℝ) := 4 * k / (1 + k)^2

lemma depth_strict : StrictMonoOn depth (Icc 0 1) := by
  intro k hk l hl hkl
  have hk₀ : 0 ≤ k := hk.1
  have hl₀ : 0 ≤ l := hl.1
  have form (x : ℝ) (hx : 0 ≤ x) :
      depth x = 1 - ((1-x)/(1+x))^2 := by
    unfold depth
    have hd : (1+x : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hratio : (1-l)/(1+l) < (1-k)/(1+k) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hpos : 0 ≤ (1-l)/(1+l) := div_nonneg (sub_nonneg.mpr hl.2) (by positivity)
  rw [form k hk₀, form l hl₀]
  exact sub_lt_sub_left (pow_lt_pow_left₀ hratio hpos (by decide)) _

lemma coefficient_eq_poly {M : ℕ} (w : Fin M → ℝ) (k : ℝ) :
    multiplicityCoefficient (finiteMultiplicityWeights w) k =
      4 * Real.pi * (profilePoly w).coeff 1 -
        (1+k) * (depth k * (normalizedPoly w).eval (depth k)) := by
  unfold multiplicityCoefficient
  have hm : (∑' n : ℕ, (n+1 : ℝ) * finiteMultiplicityWeights w n) =
      (profilePoly w).coeff 1 := by
    rw [profilePoly_coeff_one]
    calc
      _ = ∑' n : ℕ, finiteMultiplicityWeights w n * (n + 1 : ℝ) :=
        tsum_congr fun _ => mul_comm _ _
      _ = ∑ i : Fin M, w i * (i.val + 1 : ℝ) := tsum_extend w (fun n => (n : ℝ) + 1)
      _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hm]
  change _ - (1 + k) * (∫ u : ℝ,
    multiplicityProfile (finiteMultiplicityWeights w) (depth k / (1 + u^2))) = _
  rw [deficit_integral_eq_poly]

/-- The coefficient at zero and M − 1 distinct positive samples determine all M weights. -/
theorem anchored_samples_identify {M : ℕ} (hM : 0 < M) {w v : Fin M → ℝ}
    {S : Finset ℝ} (hS : ↑S ⊆ Ioc (0 : ℝ) 1) (hcard : S.card = M - 1)
    (h0 : multiplicityCoefficient (finiteMultiplicityWeights w) 0 =
      multiplicityCoefficient (finiteMultiplicityWeights v) 0)
    (heq : ∀ k ∈ S, multiplicityCoefficient (finiteMultiplicityWeights w) k =
      multiplicityCoefficient (finiteMultiplicityWeights v) k) : w = v := by
  classical
  have hm : (profilePoly w).coeff 1 = (profilePoly v).coeff 1 := by
    rw [coefficient_eq_poly, coefficient_eq_poly] at h0
    have hd : depth 0 = 0 := by norm_num [depth]
    simp only [hd, zero_mul, mul_zero, sub_zero] at h0
    exact mul_left_cancel₀ (by positivity) h0
  have hS' (k : ℝ) (hk : k ∈ S) : k ∈ Icc (0 : ℝ) 1 :=
    ⟨(hS hk).1.le,(hS hk).2⟩
  have hdepth (k : ℝ) (hk : k ∈ S) : 0 < depth k := by
    have hk₀ : 0 < k := (hS hk).1
    unfold depth
    positivity
  apply eq_weights_of_normalizedPoly_eq
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 (S.image depth)) ?_ ?_
  · intro r hr
    rcases Finset.mem_insert.mp hr with hr | hr
    · subst r
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
        normalizedPoly_coeff w hM, normalizedPoly_coeff v hM, hm]
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
      have hk₀ : 0 < k := (hS hk).1
      have h := heq k hk
      rw [coefficient_eq_poly, coefficient_eq_poly, hm] at h
      exact mul_left_cancel₀ (hdepth k hk).ne'
        (mul_left_cancel₀ (by positivity) (sub_right_inj.mp h))
  · have hn : (0 : ℝ) ∉ S.image depth := by
      intro hz
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hz
      exact (hdepth k hk).ne' he
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injOn,
      hcard]
    · exact Nat.lt_succ_of_le (max_le (normalizedPoly_degree w) (normalizedPoly_degree v))
    · intro k hk l hl h
      exact depth_strict.injOn (hS' k hk) (hS' l hl) h

lemma profilePoly_add {M : ℕ} (w v : Fin M → ℝ) :
    profilePoly (w+v) = profilePoly w + profilePoly v := by
  unfold profilePoly
  simp_rw [Pi.add_apply, map_add, add_mul]
  rw [Finset.sum_add_distrib]

lemma profilePoly_smul {M : ℕ} (a : ℝ) (w : Fin M → ℝ) :
    profilePoly (a • w) = C a * profilePoly w := by
  unfold profilePoly
  rw [Finset.mul_sum]
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma coefficient_add {M : ℕ} (w v : Fin M → ℝ) (k : ℝ) :
    multiplicityCoefficient (finiteMultiplicityWeights (w+v)) k =
      multiplicityCoefficient (finiteMultiplicityWeights w) k + multiplicityCoefficient (finiteMultiplicityWeights v) k := by
  simp_rw [coefficient_eq_poly, normalizedPoly_eval, profilePoly_add, coeff_add, add_mul,
    Finset.sum_add_distrib, mul_add]
  ring

lemma coefficient_smul {M : ℕ} (a : ℝ) (w : Fin M → ℝ) (k : ℝ) :
    multiplicityCoefficient (finiteMultiplicityWeights (a • w)) k =
      a * multiplicityCoefficient (finiteMultiplicityWeights w) k := by
  simp_rw [coefficient_eq_poly, normalizedPoly_eval, profilePoly_smul, coeff_C_mul, mul_assoc,
    ← Finset.mul_sum]
  ring

private def sampleMap {M : ℕ} (S : Finset ℝ) : (Fin M → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun w k := multiplicityCoefficient (finiteMultiplicityWeights w) k.val
  map_add' w v := by
    funext k
    exact coefficient_add w v k.val
  map_smul' a w := by
    funext k
    exact coefficient_smul a w k.val

/-- Fewer than M coefficient samples leave two distinct nonnegative weight sequences
on the first M multiplicities indistinguishable. -/
theorem fewer_samples_collision {M : ℕ} {S : Finset ℝ} (hS : S.card < M) :
    ∃ w v : Fin M → ℝ, w ≠ v ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ v i) ∧
      ∀ k ∈ S, multiplicityCoefficient (finiteMultiplicityWeights w) k =
        multiplicityCoefficient (finiteMultiplicityWeights v) k := by
  let A := sampleMap (M := M) S
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := A) (by simpa using hS)
  have hex : ∃ d, d ∈ LinearMap.ker A ∧ d ≠ 0 := by
    by_contra! hn
    apply hker
    ext d
    simp only [Submodule.mem_bot]
    constructor
    · exact hn d
    · rintro rfl
      exact Submodule.zero_mem _
  obtain ⟨d, hd, hne⟩ := hex
  let w (i : Fin M) : ℝ := max (d i) 0
  let v (i : Fin M) : ℝ := max (-d i) 0
  have hdiff : w - v = d := by
    funext i
    change max (d i) 0 - max (-d i) 0 = d i
    rcases le_total 0 (d i) with hp | hn
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
    · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
  have hmaps : A w = A v := by
    have h := LinearMap.mem_ker.mp hd
    rw [← hdiff, map_sub] at h
    exact sub_eq_zero.mp h
  refine ⟨w, v, ?_, fun i => le_max_right _ _, fun i => le_max_right _ _, ?_⟩
  · intro he
    rw [he, sub_self] at hdiff
    exact hne hdiff.symm
  · intro k hk
    exact congrFun hmaps ⟨k,hk⟩


open Filter
open scoped Topology

/-- The Cauchy moments satisfy the integration-by-parts recurrence. -/
theorem moment_succ_recurrence (n : ℕ) :
    (2 * (n + 1 : ℝ)) * moment (n + 2) =
      (2 * (n + 1 : ℝ) - 1) * moment (n + 1) := by
  let q (x : ℝ) := (1 + x ^ 2)⁻¹
  have hq (x : ℝ) : 0 ≤ q x ∧ q x ≤ 1 := by
    constructor
    · dsimp [q]
      positivity
    · apply inv_le_one_of_one_le₀
      nlinarith [sq_nonneg x]
  have hlimit {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => |x|) l atTop) :
      Tendsto (fun x : ℝ => x * q x ^ (n + 1)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) (tendsto_inv_atTop_zero.comp hl)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hq x).1 _)]
    by_cases hx : x = 0
    · simp [hx]
    have hpos : 0 < |x| := abs_pos.mpr hx
    have hpow : q x ^ (n + 1) ≤ q x := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (hq x).1 (hq x).2 (Nat.succ_pos n)
    refine (mul_le_mul_of_nonneg_left hpow (abs_nonneg x)).trans ?_
    change |x| * q x ≤ |x|⁻¹
    rw [← one_div]
    apply (le_div_iff₀ hpos).2
    calc
      |x| * q x * |x| = x ^ 2 * q x := by rw [← sq_abs]; ring
      _ ≤ 1 := by
        change x ^ 2 * (1 + x ^ 2)⁻¹ ≤ 1
        rw [← div_eq_mul_inv]
        exact (div_le_one (by positivity : 0 < 1 + x ^ 2)).2 (by linarith)
  let g (x : ℝ) :=
    (2 * (n + 1 : ℝ)) * q x ^ (n + 2) -
      (2 * (n + 1 : ℝ) - 1) * q x ^ (n + 1)
  have hderiv (x : ℝ) : HasDerivAt (fun u : ℝ => u * q u ^ (n + 1)) (g x) x := by
    have hden : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2) using 1
      · rfl
      · simp [id, mul_comm]
    have hd := (hasDerivAt_id x).mul ((hden.inv (by positivity)).pow (n + 1))
    convert hd using 1 <;> try rfl
    dsimp [g, q, id]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show n + 2 = n + 1 + 1 by omega, pow_succ _ (n + 1), pow_succ _ n]
    field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  have hg : Integrable g :=
    ((moment_integrable (j := n + 2) (by omega)).const_mul
      (2 * (n + 1 : ℝ))).sub
    ((moment_integrable (j := n + 1) (by omega)).const_mul
      (2 * (n + 1 : ℝ) - 1))
  have hi := integral_of_hasDerivAt_of_tendsto hderiv hg
    (hlimit tendsto_abs_atBot_atTop) (hlimit tendsto_abs_atTop_atTop)
  dsimp only [g] at hi
  rw [sub_self, integral_sub, integral_const_mul, integral_const_mul] at hi
  · exact sub_eq_zero.mp hi
  · exact (moment_integrable (j := n + 2) (by omega)).const_mul _
  · exact (moment_integrable (j := n + 1) (by omega)).const_mul _

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
