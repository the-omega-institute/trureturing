/- GID: D5/S3/Analysis/HayouDensityRefutation
   generality: I
   mirror-B: D5/B/S3/Analysis/HayouDensityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analysis/HayouDensityRefutation.densityClaim; result=D5/S3/Analysis/HayouDensityRefutation.density_refuted; claim=D5/S3/Analysis/HayouDensityRefutation.densityClaim
   digest: Hayou's additive networks stay at exact distance 1/12 from a centered product in real L2 in every dimension at least two. -/

import D5.S3.Zeros.GRH
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The centered product witness for Hayou's networks

Soufiane Hayou, *On the Connection Between Riemann Hypothesis and a Special
Class of Neural Networks*, arXiv:2309.09171v1. Section 2.1 (printed p. 2)
defines real Lebesgue L², the open cube and the fractional part. Section 3
(printed p. 4) defines the admissible networks, and §3.1 asks whether
classical RH implies density in the whole space when d ≥ 2. Preregistration #44373.

The frozen theorem riemannHypothesis from D5.S3.Zeros.GRH supplies the
antecedent of the implication in the final proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace MeasureTheory

namespace D5.S3.Analysis.HayouDensityRefutation

noncomputable section

/-- The open cube in the ambient coordinate space. -/
def openCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioo 0 1)

private abbrev unitMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

abbrev cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => unitMeasure)

private theorem cubeMeasure_eq_restrict (d : ℕ) :
    cubeMeasure d = volume.restrict (openCube d) :=
  (Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ))
    (fun _ => Set.Ioo 0 1)).symm

abbrev CubeL2 (d : ℕ) := Lp ℝ 2 (cubeMeasure d)

/-- Parameters of a network in §3, indexed in the order of its two sums. -/
structure Network (d : ℕ) where
  width : ℕ
  width_pos : 1 ≤ width
  coeff : Fin width → Fin d → ℝ
  beta : Fin width → Fin d → ℝ
  beta_mem : ∀ i j, beta i j ∈ Set.Ioo 0 1
  balance : ∑ j, ∑ i, coeff i j * beta i j = 0

variable {d : ℕ}

private def neuron (c β t : ℝ) : ℝ := c * Int.fract (β / t)

private theorem neuron_measurable (c β : ℝ) : Measurable (neuron c β) := by
  unfold neuron
  exact measurable_const.mul ((measurable_const.div measurable_id).fract)

private theorem neuron_norm_le (c β t : ℝ) : ‖neuron c β t‖ ≤ ‖c‖ := by
  have h : ‖Int.fract (β / t)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, Int.abs_fract]
    exact (Int.fract_lt_one _).le
  rw [neuron, norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg c)

private def Network.coordinate (N : Network d) (j : Fin d) (t : ℝ) : ℝ :=
  ∑ i, neuron (N.coeff i j) (N.beta i j) t

/-- The paper's network formula on the cube, extended by the same formula to the ambient space. -/
def Network.eval (N : Network d) (x : Fin d → ℝ) : ℝ :=
  ∑ j, N.coordinate j (x j)

private theorem Network.measurable_eval (N : Network d) : Measurable N.eval := by
  unfold Network.eval Network.coordinate
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (neuron_measurable (N.coeff i j) (N.beta i j)).comp (measurable_pi_apply j)

private theorem Network.coordinate_memLp (N : Network d) (j : Fin d) :
    MemLp (fun x => N.coordinate j (x j)) 2 (cubeMeasure d) := by
  unfold Network.coordinate
  refine memLp_finsetSum Finset.univ fun i _ => ?_
  exact MemLp.of_bound
    ((neuron_measurable (N.coeff i j) (N.beta i j)).comp
      (measurable_pi_apply j)).aestronglyMeasurable
    ‖N.coeff i j‖ (Filter.Eventually.of_forall fun x => neuron_norm_le _ _ (x j))

private theorem Network.memLp (N : Network d) : MemLp N.eval 2 (cubeMeasure d) := by
  refine MemLp.of_bound N.measurable_eval.aestronglyMeasurable
    (∑ j, ∑ i, ‖N.coeff i j‖) (Filter.Eventually.of_forall fun x => ?_)
  unfold Network.eval
  calc
    ‖∑ j, N.coordinate j (x j)‖ ≤ ∑ j, ‖N.coordinate j (x j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, ∑ i, ‖N.coeff i j‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold Network.coordinate
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => neuron_norm_le _ _ (x j))

def Network.toLp (N : Network d) : CubeL2 d := N.memLp.toLp N.eval

def networkClass (d : ℕ) : Set (CubeL2 d) := Set.range (Network.toLp (d := d))

/-- Membership in the paper's class, interpreted as equality of L² classes. -/
private theorem mem_networkClass_iff (f : CubeL2 d) :
    f ∈ networkClass d ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (c β : Fin m → Fin d → ℝ),
        (∀ i j, β i j ∈ Set.Ioo 0 1) ∧
        (∑ j, ∑ i, c i j * β i j) = 0 ∧
        ∀ᵐ x ∂cubeMeasure d, f x = ∑ j, ∑ i, c i j * Int.fract (β i j / x j) := by
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨N.width, N.width_pos, N.coeff, N.beta, N.beta_mem, N.balance, N.memLp.coeFn_toLp⟩
  · rintro ⟨m, hm, c, β, hβ, hbalance, hf⟩
    let N : Network d := ⟨m, hm, c, β, hβ, hbalance⟩
    change (f : (Fin d → ℝ) → ℝ) =ᵐ[cubeMeasure d] N.eval at hf
    refine ⟨N, Lp.ext ?_⟩
    exact N.memLp.coeFn_toLp.trans (Filter.EventuallyEq.symm hf)

private def center (t : ℝ) : ℝ := t - 1 / 2

private theorem center_continuous : Continuous center :=
  continuous_id.sub continuous_const

private theorem integral_unitMeasure (f : ℝ → ℝ) :
    (∫ t, f t ∂unitMeasure) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h : Set.Ioo (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Set.Ioc 0 1 :=
    Ioo_ae_eq_Ioc
  exact congrArg (fun μ : Measure ℝ => ∫ t, f t ∂μ) (Measure.restrict_congr_set h)

private theorem integral_center : (∫ t, center t ∂unitMeasure) = 0 := by
  rw [integral_unitMeasure]
  have h (t : ℝ) : HasDerivAt (fun u => center u ^ 2 / 2) (center t) t := by
    have ht : HasDerivAt center 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    convert HasDerivAt.div_const (ht.fun_pow 2) (2 : ℝ) using 1 <;> norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (center_continuous.intervalIntegrable 0 1)]
  norm_num [center]

private def centeredProduct (a b : Fin d) (x : Fin d → ℝ) : ℝ :=
  center (x a) * center (x b)

private theorem centeredProduct_memLp (a b : Fin d) :
    MemLp (centeredProduct a b) 2 (cubeMeasure d) := by
  have hm : Measurable (centeredProduct a b) :=
    (center_continuous.measurable.comp (measurable_pi_apply a)).mul
      (center_continuous.measurable.comp (measurable_pi_apply b))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  rw [cubeMeasure_eq_restrict]
  have hc : MeasurableSet (openCube d) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ := volume) hc] with x hx
  have hbound (j : Fin d) : ‖center (x j)‖ ≤ 1 := by
    have hj : x j ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_univ_pi.mp hx j
    rw [Real.norm_eq_abs, abs_le]
    unfold center
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  rw [centeredProduct, norm_mul]
  simpa only [mul_one] using
    mul_le_mul (hbound a) (hbound b) (norm_nonneg _) zero_le_one

private def centeredProductLp (a b : Fin d) : CubeL2 d :=
  (centeredProduct_memLp a b).toLp (centeredProduct a b)

/-- A product of these factors evaluates `f` in coordinate `j` alone. -/
private def coordinateFactor (j : Fin d) (f : ℝ → ℝ) (i : Fin d) (t : ℝ) : ℝ :=
  if i = j then f t else 1

private theorem prod_coordinateFactor (j : Fin d) (f : ℝ → ℝ) (x : Fin d → ℝ) :
    (∏ i, coordinateFactor j f i (x i)) = f (x j) :=
  Fintype.prod_ite_eq' j (fun i => f (x i))

private theorem integral_centeredProduct_mul_eval (a b : Fin d) (hab : a ≠ b)
    (j : Fin d) (g : ℝ → ℝ) :
    (∫ x, centeredProduct a b x * g (x j) ∂cubeMeasure d) = 0 := by
  let factors (i : Fin d) (t : ℝ) :=
    coordinateFactor a center i t * coordinateFactor b center i t * coordinateFactor j g i t
  have hfactor (x : Fin d → ℝ) :
      centeredProduct a b x * g (x j) = ∏ i, factors i (x i) := by
    simp only [factors, Finset.prod_mul_distrib, prod_coordinateFactor, centeredProduct]
  simp_rw [hfactor, integral_fintype_prod_eq_prod]
  by_cases hj : j = a
  · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    simp [factors, coordinateFactor, hj, hab.symm, integral_center]
  · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [factors, coordinateFactor, Ne.symm hj, hab, integral_center]

private theorem inner_toLp_eq_integral_mul {f g : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (cubeMeasure d)) (hg : MemLp g 2 (cubeMeasure d)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂cubeMeasure d := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

private theorem centeredProduct_orthogonal (a b : Fin d) (hab : a ≠ b) (N : Network d) :
    ⟪centeredProductLp a b, N.toLp⟫_ℝ = 0 := by
  rw [centeredProductLp, Network.toLp, inner_toLp_eq_integral_mul]
  simp only [Network.eval, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ]
  · exact Finset.sum_eq_zero fun j _ => integral_centeredProduct_mul_eval a b hab j (N.coordinate j)
  · intro j _
    exact (centeredProduct_memLp a b).integrable_mul (N.coordinate_memLp j)

/-- The witness uses the first two coordinates, corresponding to coordinates 1 and 2 in §3. -/
private def witness (hd : 2 ≤ d) : CubeL2 d :=
  centeredProductLp ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd⟩
    ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd⟩

private theorem hayou_network_orthogonal (hd : 2 ≤ d) (N : Network d) :
    ⟪witness hd, N.toLp⟫_ℝ = 0 := by
  unfold witness
  apply centeredProduct_orthogonal
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

private theorem integral_center_sq : (∫ t, center t ^ 2 ∂unitMeasure) = 1 / 12 := by
  rw [integral_unitMeasure]
  have h (t : ℝ) : HasDerivAt (fun u => center u ^ 3 / 3) (center t ^ 2) t := by
    have ht : HasDerivAt center 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    convert HasDerivAt.div_const (ht.fun_pow 3) (3 : ℝ) using 1 <;> norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((center_continuous.pow 2).intervalIntegrable 0 1)]
  norm_num [center]

private theorem integral_unit_one : (∫ _ : ℝ, (1 : ℝ) ∂unitMeasure) = 1 := by
  rw [integral_unitMeasure]
  norm_num [intervalIntegral.integral_const]

private theorem centeredProductLp_norm_sq (a b : Fin d) (hab : a ≠ b) :
    ‖centeredProductLp a b‖ ^ 2 = 1 / 144 := by
  rw [← real_inner_self_eq_norm_sq, centeredProductLp, inner_toLp_eq_integral_mul]
  let square (t : ℝ) := center t ^ 2
  have hfactor (x : Fin d → ℝ) :
      centeredProduct a b x * centeredProduct a b x =
        ∏ i, coordinateFactor a square i (x i) * coordinateFactor b square i (x i) := by
    simp only [Finset.prod_mul_distrib, prod_coordinateFactor, centeredProduct, square]
    ring
  rw [integral_congr_ae (μ := cubeMeasure d) (Eventually.of_forall hfactor),
    integral_fintype_prod_eq_prod
      (fun i t => coordinateFactor a square i t * coordinateFactor b square i t)
      (μ := fun _ => unitMeasure)]
  have hone (i : Fin d) :
      (∫ t, coordinateFactor a square i t * coordinateFactor b square i t ∂unitMeasure) =
        coordinateFactor a (fun _ => 1 / 12) i 0 *
          coordinateFactor b (fun _ => 1 / 12) i 0 := by
    by_cases ha : i = a
    · subst i
      simp [coordinateFactor, hab, square, integral_center_sq]
    · by_cases hb : i = b
      · subst i
        simp [coordinateFactor, hab.symm, square, integral_center_sq]
      · simp only [coordinateFactor, if_neg ha, if_neg hb, mul_one, integral_unit_one]
  have hconst (j : Fin d) : (∏ i, coordinateFactor j (fun _ => 1 / 12) i 0) = 1 / 12 :=
    prod_coordinateFactor j (fun _ => 1 / 12) (fun _ => 0)
  rw [Finset.prod_congr rfl (fun i _ => hone i), Finset.prod_mul_distrib, hconst, hconst]
  norm_num

private theorem witness_norm_sq (hd : 2 ≤ d) : ‖witness hd‖ ^ 2 = 1 / 144 := by
  unfold witness
  apply centeredProductLp_norm_sq
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

private theorem witness_sub_network_norm_sq (hd : 2 ≤ d) (N : Network d) :
    ‖witness hd - N.toLp‖ ^ 2 = 1 / 144 + ‖N.toLp‖ ^ 2 := by
  rw [norm_sub_sq_real, hayou_network_orthogonal, witness_norm_sq]
  ring

/-- Every admissible network stays at least 1/12 away from the witness. -/
private theorem witness_dist_ge (hd : 2 ≤ d) (N : Network d) :
    1 / 12 ≤ dist (witness hd) N.toLp := by
  rw [dist_eq_norm]
  by_contra h
  have hsq := pow_lt_pow_left₀ (lt_of_not_ge h) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [witness_sub_network_norm_sq] at hsq
  norm_num at hsq
  linarith [sq_nonneg ‖N.toLp‖]

private theorem zero_mem_networkClass (d : ℕ) : (0 : CubeL2 d) ∈ networkClass d := by
  refine (mem_networkClass_iff 0).2 ⟨1, le_rfl, fun _ _ => 0, fun _ _ => 1 / 2, ?_, ?_, ?_⟩
  · intro i j
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  · simp
  · filter_upwards [Lp.coeFn_zero ℝ 2 (cubeMeasure d)] with x hx
    simpa only [zero_mul, Finset.sum_const_zero, Pi.zero_apply] using hx

private theorem witness_dist_zero (hd : 2 ≤ d) : dist (witness hd) 0 = 1 / 12 := by
  rw [dist_zero_right]
  have h : ‖witness hd‖ ^ 2 = (1 / 12 : ℝ) ^ 2 := by
    rw [witness_norm_sq]
    norm_num
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
  simpa only [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)]
    using habs

/-- The lower bound is exact, attained by the zero network. -/
private theorem witness_distance_isLeast (hd : 2 ≤ d) :
    IsLeast (dist (witness hd) '' networkClass d) (1 / 12) := by
  refine ⟨⟨0, zero_mem_networkClass d, witness_dist_zero hd⟩, ?_⟩
  rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
  exact witness_dist_ge hd N

private theorem not_dense_networkClass (d : ℕ) (hd : 2 ≤ d) :
    ¬ Dense (networkClass d) := by
  intro hdense
  obtain ⟨f, hf, hdist⟩ :=
    Metric.mem_closure_iff.mp (hdense (witness hd)) (1 / 12) (by norm_num)
  have hsep : 1 / 12 ≤ dist (witness hd) f :=
    (witness_distance_isLeast hd).2 ⟨f, hf, rfl⟩
  exact (not_lt_of_ge hsep) hdist

/-- Hayou's proposed necessary condition in §3.1, for the full real L² space. -/
def densityClaim : Prop :=
  ∀ d : ℕ, 2 ≤ d → RiemannHypothesis → Dense (networkClass d)

/-- The full-space density implication fails, with the frozen RH theorem
supplying its antecedent. The separation holds in every dimension d ≥ 2. -/
theorem density_refuted : ¬ densityClaim := by
  intro hall
  exact not_dense_networkClass 2 le_rfl (hall 2 le_rfl _root_.riemannHypothesis)

end

end D5.S3.Analysis.HayouDensityRefutation
