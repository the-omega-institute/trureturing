/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/CubicQuarticJung/RealL3Exact
   generality: G
   mirror-B: none(waiver:covered-by-cubic-and-quartic-schatten-exact-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Active cubic moments and ordered-pair sites give the exact real ell-three Jung constant. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Exact real cubic Jung constants -/

namespace SimpleGraph.CubicQuarticJung

open LpHullGap (CoordinateSpace)
open Filter
open scoped BigOperators Topology

noncomputable section

local instance : Fact (1 ≤ ENNReal.ofReal ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩

private theorem cubic_side_of_le {a b : ℝ} (hab : a ≤ b) :
    |a| ^ 3 + |b| ^ 3 - 3 * (a * |a| * b + b * |b| * a) ≤ |a - b| ^ 3 := by
  rw [abs_of_nonpos (sub_nonpos.mpr hab)]
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
    have hgap := mul_nonneg (sq_nonneg a) (show 0 ≤ 3 * b - a by linarith)
    nlinarith only [hgap]
  · rw [abs_of_nonpos (le_of_not_ge ha)]
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb]
      ring_nf
      exact le_rfl
    · rw [abs_of_nonpos (le_of_not_ge hb)]
      have hgap := mul_nonneg (sq_nonneg b) (show 0 ≤ b - 3 * a by linarith)
      nlinarith only [hgap]

private theorem cubic_side (a b : ℝ) :
    |a| ^ 3 + |b| ^ 3 - 3 * (a * |a| * b + b * |b| * a) ≤ |a - b| ^ 3 := by
  rcases le_total a b with hab | hba
  · exact cubic_side_of_le hab
  · simpa only [add_comm, abs_sub_comm] using cubic_side_of_le hba

private def cubicDistance {d : ℕ} (x z : Fin d → ℝ) : ℝ := ∑ t, |x t - z t| ^ 3

private theorem convex_cubic (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : |a * x + b * y| ^ 3 ≤ a * |x| ^ 3 + b * |y| ^ 3 := by
  have h := abs_add_le (a * x) (b * y)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans (by
    simpa only [smul_eq_mul] using (convexOn_pow 3).2
      (show |x| ∈ Set.Ici 0 from abs_nonneg x) (show |y| ∈ Set.Ici 0 from abs_nonneg y)
      ha hb hab)

private theorem cubic_hasDerivAt (a : ℝ) :
    HasDerivAt (fun x : ℝ => |x| ^ 3) (3 * (a * |a|)) a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · convert (hasDerivAt_abs_neg ha).pow 3 using 1
    rw [abs_of_neg ha]
    ring
  · subst a
    simp only [abs_zero, mul_zero]
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have hc : ContinuousAt (fun t : ℝ => t * |t|) 0 :=
      continuousAt_id.mul continuous_abs.continuousAt
    have hcont : Tendsto (fun t : ℝ => t * |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := by simpa using ht
    simp only [zero_add, abs_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), sub_zero, smul_eq_mul]
    rw [inv_mul_eq_div, eq_div_iff ht']
    calc
      t * |t| * t = t ^ 2 * |t| := by ring
      _ = |t| ^ 3 := by rw [← sq_abs t]; ring
  · convert (hasDerivAt_abs_pos ha).pow 3 using 1
    rw [abs_of_pos ha]
    ring

private theorem cubic_weighted_stationary {k d : ℕ} (X : Fin k → Fin d → ℝ)
    (z : Fin d → ℝ) (μ : Fin k → ℝ)
    (hmin : ∀ y, (∑ i, μ i * cubicDistance (X i) z) ≤ ∑ i, μ i * cubicDistance (X i) y)
    (t : Fin d) : ∑ i, μ i * ((X i t - z t) * |X i t - z t|) = 0 := by
  classical
  let tail (i : Fin k) := ∑ u ∈ Finset.univ.erase t, |X i u - z u| ^ 3
  have hsplit (i : Fin k) (s : ℝ) :
      cubicDistance (X i) (Function.update z t s) = tail i + |X i t - s| ^ 3 := by
    unfold cubicDistance tail
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun u hu =>
      by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  let f (s : ℝ) := ∑ i, μ i * (tail i + |X i t - s| ^ 3)
  have hmin' : IsMinOn f Set.univ (z t) := by
    intro s _
    change f (z t) ≤ f s
    simpa only [f, ← hsplit, Function.update_eq_self] using hmin (Function.update z t s)
  have hd (i : Fin k) :
      HasDerivAt (fun s => μ i * (tail i + |X i t - s| ^ 3))
        (-3 * (μ i * ((X i t - z t) * |X i t - z t|))) (z t) := by
    have hId : HasDerivAt (fun s : ℝ => s) 1 (z t) := hasDerivAt_id (z t)
    convert (((cubic_hasDerivAt (X i t - z t)).comp (z t) (hId.const_sub (X i t))).const_add
      (tail i)).const_mul (μ i) using 1
    norm_num
    ring
  have hs : HasDerivAt f (∑ i, -3 * (μ i * ((X i t - z t) * |X i t - z t|))) (z t) :=
    HasDerivAt.fun_sum (fun i _ => hd i)
  have hz := (hmin'.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hs
  rw [← Finset.mul_sum] at hz
  linarith

private theorem exists_cubic_center_weights {k d : ℕ} [NeZero k] (X : Fin k → Fin d → ℝ) :
    ∃ (z : Fin d → ℝ) (F : ℝ) (μ : Fin k → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ i, cubicDistance (X i) z ≤ F) ∧
      (∀ i, 0 < μ i → cubicDistance (X i) z = F) ∧
      (∀ t, ∑ i, μ i * ((X i t - z t) * |X i t - z t|) = 0) := by
  apply Exists.imp ?_ (QuarticJung.exists_active_minimax_weights
    (fun i y => cubicDistance (X i) y) (X 0) ?_ ?_ ?_)
  · rintro z ⟨F, μ, hμ0, hμ, hsite, hactive, hmin⟩
    exact ⟨F, μ, hμ0, hμ, hsite, hactive, cubic_weighted_stationary X z μ hmin⟩
  · intro i
    exact continuous_finsetSum _ fun t _ => ((continuous_const.sub (continuous_apply t)).abs).pow _
  · intro i
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    change cubicDistance (X i) (a • u + b • v) ≤
      a * cubicDistance (X i) u + b * cubicDistance (X i) v
    unfold cubicDistance
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    rw [show X i t - (a • u + b • v) t = a * (X i t - u t) + b * (X i t - v t) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-X i t) * hab]
    exact convex_cubic _ _ ha hb hab
  · intro y t ht
    exact (le_self_pow₀ ht (by decide : (3 : ℕ) ≠ 0)).trans
      (Finset.single_le_sum (f := fun u => |X 0 u - y u| ^ 3)
        (fun _ _ => by positivity) (Finset.mem_univ t))

private theorem sum_products {k : ℕ} (f g : Fin k → ℝ) :
    (∑ i, ∑ j, f i * g j) = (∑ i, f i) * ∑ j, g j := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem cubic_scalar_sum {k : ℕ} (μ a : Fin k → ℝ)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hbal : ∑ i, μ i * (a i * |a i|) = 0) :
    2 * (∑ i, μ i * |a i| ^ 3) + 4 * (∑ i, μ i ^ 2 * |a i| ^ 3) ≤
      ∑ i, ∑ j, μ i * μ j * |a i - a j| ^ 3 := by
  let f (i : Fin k) := μ i * |a i| ^ 3
  let g (i : Fin k) := μ i * (a i * |a i|)
  let h (i : Fin k) := μ i * a i
  let diag (i j : Fin k) := if i = j then 4 * (μ i ^ 2 * |a i| ^ 3) else 0
  have hterm (i j : Fin k) :
      f i * μ j + μ i * f j - ((3 * g i) * h j + h i * (3 * g j)) + diag i j ≤
        μ i * μ j * |a i - a j| ^ 3 := by
    by_cases hij : i = j
    · -- The diagonal contributes zero distance and cancels the correction term.
      subst j
      have hself : a i * |a i| * a i = |a i| ^ 3 := by
        calc
          _ = a i ^ 2 * |a i| := by ring
          _ = _ := by rw [← sq_abs (a i)]; ring
      simp only [f, g, h, diag, ite_true, sub_self, abs_zero, zero_pow (by decide : (3 : ℕ) ≠ 0),
        mul_zero]
      have heq : μ i * |a i| ^ 3 * μ i + μ i * (μ i * |a i| ^ 3) -
          (3 * (μ i * (a i * |a i|)) * (μ i * a i) +
            μ i * a i * (3 * (μ i * (a i * |a i|)))) +
          4 * (μ i ^ 2 * |a i| ^ 3) = 0 := by
        linear_combination (-6 * μ i ^ 2) * hself
      exact heq.le
    · have hs := mul_le_mul_of_nonneg_left (cubic_side (a i) (a j))
        (mul_nonneg (hμ₀ i) (hμ₀ j))
      simp only [f, g, h, diag, hij, ite_false, add_zero]
      nlinarith only [hs]
  have hdiag : (∑ i, ∑ j, diag i j) = 4 * ∑ i, μ i ^ 2 * |a i| ^ 3 := by
    simp only [diag, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  have hg : (∑ i, 3 * g i) = 0 := by rw [← Finset.mul_sum]; simp [g, hbal]
  calc
    _ = ∑ i, ∑ j, (f i * μ j + μ i * f j - ((3 * g i) * h j + h i * (3 * g j)) +
        diag i j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_products, hμ, mul_one,
        one_mul, hg, mul_zero, zero_mul, add_zero, sub_zero, hdiag]
      unfold f
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

private theorem cubic_pair_sum_lower {k d : ℕ} (X : Fin k → Fin d → ℝ)
    (z : Fin d → ℝ) (F : ℝ) (μ : Fin k → ℝ)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hactive : ∀ i, 0 < μ i → cubicDistance (X i) z = F)
    (hbal : ∀ t, ∑ i, μ i * ((X i t - z t) * |X i t - z t|) = 0) :
    (2 + 4 * ∑ i, μ i ^ 2) * F ≤
      ∑ i, ∑ j, μ i * μ j * cubicDistance (X i) (X j) := by
  let A (i : Fin k) (t : Fin d) := X i t - z t
  have hsum (w : Fin k → ℝ) :
      (∑ t, ∑ i, w i * |A i t| ^ 3) = ∑ i, w i * cubicDistance (X i) z := by
    rw [Finset.sum_comm]
    simp only [cubicDistance, A, Finset.mul_sum]
  have hdist : (∑ t, ∑ i, ∑ j, μ i * μ j * |A i t - A j t| ^ 3) =
      ∑ i, ∑ j, μ i * μ j * cubicDistance (X i) (X j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cubicDistance, A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [show
      X i t - z t - (X j t - z t) = X i t - X j t by ring]
  have ha (i : Fin k) : μ i * cubicDistance (X i) z = μ i * F := by
    rcases (hμ₀ i).eq_or_lt with hz | hp
    · simp [← hz]
    · rw [hactive i hp]
  have ha₂ (i : Fin k) : μ i ^ 2 * cubicDistance (X i) z = μ i ^ 2 * F := by
    linear_combination μ i * ha i
  have hcoord := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    cubic_scalar_sum μ (fun i => A i t) hμ₀ hμ (hbal t)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum μ, hsum (fun i => μ i ^ 2), hdist] at hcoord
  simp only [ha, ha₂, ← Finset.sum_mul, hμ, one_mul] at hcoord
  linarith only [hcoord]

private theorem cubic_pair_sum_upper {k d : ℕ} (X : Fin k → Fin d → ℝ) (μ : Fin k → ℝ)
    {D : ℝ} (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (hdist : ∀ i j, cubicDistance (X i) (X j) ≤ D) :
    (∑ i, ∑ j, μ i * μ j * cubicDistance (X i) (X j)) ≤
      (1 - ∑ i, μ i ^ 2) * D := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, (μ i * (μ j * D) - if i = j then μ i ^ 2 * D else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp [cubicDistance, pow_two, mul_assoc]
      · simpa only [hij, ite_false, sub_zero, mul_assoc] using
          mul_le_mul_of_nonneg_left (hdist i j) (mul_nonneg (hμ₀ i) (hμ₀ j))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        sum_products, ← Finset.sum_mul, hμ, one_mul]
      ring

/-- Every list of `k ≥ 2` sites in real finite-dimensional ell-three admits a center
with cubed radius at most `(k-1)/(2(k+2))` times its cubed diameter. -/
theorem real_l3_upper {k d : ℕ} (hk : 2 ≤ k) (X : Fin k → CoordinateSpace 3 d) :
    ∃ z, ∀ i, ‖X i - z‖ ^ 3 ≤
      ((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) *
        finiteDiameter (fun x y : CoordinateSpace 3 d => ‖x - y‖ ^ 3) X := by
  let : NeZero k := ⟨by omega⟩
  let Y (i : Fin k) (t : Fin d) := X i t
  let D := finiteDiameter (fun x y : CoordinateSpace 3 d => ‖x - y‖ ^ 3) X
  have hd (i j : Fin k) : cubicDistance (Y i) (Y j) ≤ D :=
    (coordinateDistPow_eq_norm_pow (p := 3) (by decide) (X i) (X j)).trans_le
      (pair_le_finiteDiameter (fun x y : CoordinateSpace 3 d => ‖x - y‖ ^ 3) X i j)
  obtain ⟨z, F, μ, hμ₀, hμ, hsite, hactive, hbal⟩ := exists_cubic_center_weights Y
  let P := ∑ i, μ i ^ 2
  have hmoment : (2 + 4 * P) * F ≤ (1 - P) * D :=
    (cubic_pair_sum_lower Y z F μ hμ₀ hμ hactive hbal).trans
      (cubic_pair_sum_upper Y μ hμ₀ hμ hd)
  have hmass : 1 ≤ (k : ℝ) * P := by
    simpa [P, hμ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := μ)
  have hF : 0 ≤ F := (by unfold cubicDistance; positivity : 0 ≤ cubicDistance (Y 0) z).trans
    (hsite 0)
  have hD : 0 ≤ D := (by unfold cubicDistance; positivity : 0 ≤ cubicDistance (Y 0) (Y 0)).trans
    (hd 0 0)
  have hk₀ : 0 ≤ (k : ℝ) := by positivity
  have hfinal : F ≤ ((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) * D := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (k : ℝ) * ((2 + 4 * P) * F) := by
        have h := mul_le_mul_of_nonneg_right hmass hF
        nlinarith only [h]
      _ ≤ (k : ℝ) * ((1 - P) * D) := mul_le_mul_of_nonneg_left hmoment hk₀
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hmass hD
        nlinarith only [h]
  refine ⟨WithLp.toLp _ z, fun i => ?_⟩
  rw [← coordinateDistPow_eq_norm_pow (p := 3) (by decide)]
  exact (hsite i).trans hfinal

/-- The ordered-pair sites attain the sharp cubic constant in dimension `k(k-1)`. -/
theorem real_l3_attainment {k : ℕ} (hk : 2 ≤ k) :
    ∃ X : Fin k → CoordinateSpace 3 (k * (k - 1)),
      (∀ i, ‖X i‖ ^ 3 = 2 * ((k : ℝ) - 1)) ∧
      (∀ i j, i ≠ j → ‖X i - X j‖ ^ 3 = 4 * ((k : ℝ) + 2)) ∧
      (∀ t, ∑ i, X i t * |X i t| = 0) ∧
      ∀ z, ((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) *
          finiteDiameter (fun x y => ‖x - y‖ ^ 3) X ≤
        finiteRadius (fun x y => ‖x - y‖ ^ 3) X z := by
  let X := orderedPairWitness 3 k
  let cost (x y : CoordinateSpace 3 (k * (k - 1))) := ‖x - y‖ ^ 3
  have hpair (i j : Fin k) (hij : i ≠ j) : cost (X i) (X j) = 4 * ((k : ℝ) + 2) := by
    change ‖orderedPairWitness 3 k i - orderedPairWitness 3 k j‖ ^ 3 = _
    rw [orderedPairWitness_pair_pow (by decide : 0 < (3 : ℕ)) hij]
    ring
  have hdiam : finiteDiameter cost X = 4 * ((k : ℝ) + 2) :=
    finiteDiameter_eq_of_equidistant hk (by positivity) (fun x => by simp [cost]) hpair
  refine ⟨X, orderedPairWitness_norm_pow (by decide : 0 < (3 : ℕ)), hpair, ?_, ?_⟩
  · intro t
    simpa using orderedPairWitness_sum_apply 3 k t (fun s => s * |s|) (by simp)
  · intro z
    let R := finiteRadius cost X z
    have htotal : (∑ i, cost (X i) z) ≤ (k : ℝ) * R := by
      simpa [R, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => site_le_finiteRadius cost X z i)
    have hprod := (orderedPairWitness_total_lower (by decide : 0 < (3 : ℕ)) hk z).trans htotal
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hR : 2 * ((k : ℝ) - 1) ≤ R := by
      apply (mul_le_mul_iff_right₀ hk').mp
      linarith only [hprod]
    change ((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) * finiteDiameter cost X ≤ R
    rw [hdiam]
    convert hR using 1
    field_simp
    ring

end

end SimpleGraph.CubicQuarticJung
