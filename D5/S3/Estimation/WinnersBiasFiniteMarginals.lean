/- GID: D5/S3/Estimation/WinnersBiasFiniteMarginals
   generality: G
   mirror-B: D5/B/S3/Estimation/WinnersBiasFiniteMarginals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite replacement preserves the expected maximum and second moments of independent arms. -/

import OmegaBuild.Commands
import D5.S3.Analytic.Convexity.MeasurableFiniteMoments
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

compile_only_with_mathlib

/-! # Finite marginals and strictness under product mixing

Coordinatewise exact moment cubature preserves the expected maximum and
the first two moments of independent real arms. The cubature input is Bayer
and Teichmann, *The proof of Tchakaloff's theorem*, Corollary 2, as formalized
in `MeasurableFiniteMoments`. A centered finite marginal is a mixture of
two-point laws and its possible atom at zero. A positive-weight product
branch with a strict deficit makes the bound strict after mixing.
-/

namespace D5.Probability.Extremal.WinnersBiasDeterministicArm

open scoped BigOperators

noncomputable section

/-- A finite centered law with positive second moment has a positive mixture of centered
two-point laws and a possible zero atom. The same weights reconstruct every test function. -/
theorem finite_centered_two_point_mixture {ι : Type*} [Fintype ι] (w z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∑ i, w i * z i = 0)
    (hV : 0 < ∑ i, w i * (z i)^2) :
    ∃ (r : ℝ) (s : Finset ι) (t : Finset ι) (a : ι → ι → ℝ),
      0 ≤ r ∧ (∀ i ∈ s, z i < 0) ∧ (∀ j ∈ t, 0 < z j) ∧
      (∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j) ∧
      0 < (∑ i ∈ s, ∑ j ∈ t, a i j) ∧ r + (∑ i ∈ s, ∑ j ∈ t, a i j) = 1 ∧
      ∀ f : ℝ → ℝ, (∑ i, w i * f (z i)) =
        r * f 0 + ∑ i ∈ s, ∑ j ∈ t,
          a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i)) := by
  classical
  let s := Finset.univ.filter fun i => z i < 0
  let t := Finset.univ.filter fun i => 0 < z i
  let e := Finset.univ.filter fun i => z i = 0
  let b := ∑ j ∈ t, w j * z j
  let r := ∑ i ∈ e, w i
  have hs (i) (hi : i ∈ s) : z i < 0 := (Finset.mem_filter.mp hi).2
  have ht (j) (hj : j ∈ t) : 0 < z j := (Finset.mem_filter.mp hj).2
  have he (i) (hi : i ∈ e) : z i = 0 := (Finset.mem_filter.mp hi).2
  have hsplit (g : ι → ℝ) :
      (∑ i, g i) = (∑ i ∈ s, g i) + (∑ i ∈ e, g i) + ∑ i ∈ t, g i := by
    simp only [s, e, t, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (z i) 0 with hi | hi | hi
    · simp [hi, hi.ne, not_lt.mpr hi.le]
    · simp [hi]
    · simp [hi, hi.ne', not_lt.mpr hi.le]
  have hs_moment : (∑ i ∈ s, w i * z i) = -b := by
    have h0 : (∑ i ∈ e, w i * z i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [he i hi, mul_zero]
    rw [hsplit (fun i => w i * z i), h0, add_zero] at hz
    change (∑ i ∈ s, w i * z i) + b = 0 at hz
    linarith
  have hsp (i) (hi : i ∈ s) : 0 ≤ -(w i * z i) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i) (hs i hi).le)
  have htp (j) (hj : j ∈ t) : 0 ≤ w j * z j := mul_nonneg (hw j) (ht j hj).le
  have hsm : (∑ i ∈ s, -(w i * z i)) = b := by rw [Finset.sum_neg_distrib, hs_moment, neg_neg]
  have hb : 0 < b := by
    have hwitness : ∃ i, 0 < w i * (z i)^2 := by
      by_contra! h
      exact hV.not_ge (Finset.sum_nonpos fun i _ => h i)
    obtain ⟨i, hi⟩ := hwitness
    have hwi : 0 < w i := by
      by_contra! h
      exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
    have hzi : z i ≠ 0 := by
      intro h
      simp [h] at hi
    rcases hzi.lt_or_gt with h | h
    · rw [← hsm]
      exact (neg_pos.mpr (mul_neg_of_pos_of_neg hwi h)).trans_le
        (Finset.single_le_sum hsp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    · exact (mul_pos hwi h).trans_le
        (Finset.single_le_sum htp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  let a := fun i j => (z j - z i) * w i * w j / b
  have ha (i) (hi : i ∈ s) (j) (hj : j ∈ t) : 0 ≤ a i j :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ((hs i hi).le.trans (ht j hj).le))
      (hw i)) (hw j)) hb.le
  have hrep (f : ℝ → ℝ) : (∑ i, w i * f (z i)) =
      r * f 0 + ∑ i ∈ s, ∑ j ∈ t, a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i)) := by
    have hzero : (∑ i ∈ e, w i * f (z i)) = r * f 0 := by
      unfold r
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
    have hcell (i) (hi : i ∈ s) (j) (hj : j ∈ t) :
        a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i)) =
        (w i * f (z i) / b) * (w j * z j) + (-(w i * z i) / b) * (w j * f (z j)) := by
      have hgap := sub_pos.mpr ((hs i hi).trans (ht j hj))
      dsimp [a]
      field_simp [hb.ne', hgap.ne']
      ring
    have hpair : (∑ i ∈ s, ∑ j ∈ t,
        a i j * ((z j * f (z i) - z i * f (z j)) / (z j - z i))) =
        (∑ i ∈ s, w i * f (z i)) + ∑ j ∈ t, w j * f (z j) := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ t,
            ((w i * f (z i) / b) * (w j * z j) + (-(w i * z i) / b) * (w j * f (z j))) := by
          exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (hcell i hi)
        _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          change (∑ i ∈ s, w i * f (z i) / b * b) +
            (∑ i ∈ s, (-(w i * z i) / b) * (∑ j ∈ t, w j * f (z j))) = _
          have hsum : (∑ i ∈ s, -(w i * z i) / b) = 1 := by
            rw [← Finset.sum_div, hsm, div_self hb.ne']
          rw [← Finset.sum_mul s (fun i => -(w i * z i) / b) (∑ j ∈ t, w j * f (z j)),
            hsum, one_mul]
          simp_rw [div_mul_cancel₀ _ hb.ne']
    rw [hsplit (fun i => w i * f (z i)), hzero, hpair]
    ring
  have hnorm : r + (∑ i ∈ s, ∑ j ∈ t, a i j) = 1 := by
    have h := hrep (fun _ => 1)
    simp only [mul_one] at h
    rw [hw1] at h
    have hcell (i) (hi : i ∈ s) (j) (hj : j ∈ t) :
        a i j * ((z j - z i) / (z j - z i)) = a i j := by
      rw [div_self (sub_pos.mpr ((hs i hi).trans (ht j hj))).ne', mul_one]
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (hcell i hi))] at h
    exact h.symm
  have hpos : 0 < ∑ i ∈ s, ∑ j ∈ t, a i j := by
    have h := hrep (fun x => x^2)
    by_contra! hn
    have hzcell (i) (hi : i ∈ s) (j) (hj : j ∈ t) : a i j = 0 := by
      have hrow := Finset.single_le_sum (ha i hi) hj
      have hall := Finset.single_le_sum (fun i hi => Finset.sum_nonneg (ha i hi)) hi
      exact le_antisymm (hrow.trans (hall.trans hn)) (ha i hi j hj)
    have hsum : (∑ i ∈ s, ∑ j ∈ t, a i j *
        ((z j * (z i)^2 - z i * (z j)^2) / (z j - z i))) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [hzcell i hi j hj, zero_mul]
    simp only [hsum, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    exact hV.ne' h
  exact ⟨r, s, t, a, Finset.sum_nonneg fun i _ => hw i, hs, ht, ha, hpos, hnorm, hrep⟩

open MeasureTheory in
/-- Replace one marginal by finitely many evaluations, preserving its first and second
moments and its expected maximum against an integrable independent competitor. -/
theorem finite_max_marginal_moments {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (hX : MemLp X 2 P) (hY : Integrable Y Q) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (a : Fin k → Ω), (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, w i * X (a i)) = ∫ ω, X ω ∂P ∧
      (∑ i, w i * (X (a i))^2) = ∫ ω, (X ω)^2 ∂P ∧
      (∑ i, w i * (∫ y, max (X (a i)) (Y y) ∂Q)) =
        ∫ ω, (∫ y, max (X ω) (Y y) ∂Q) ∂P := by
  let g : ℝ → ℝ := fun x => ∫ y, max x (Y y) ∂Q
  have hmax (x : ℝ) : Integrable (fun y => max x (Y y)) Q :=
    (integrable_const x).sup hY
  have hlip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    change ‖(∫ y, max x (Y y) ∂Q) - (∫ y, max x' (Y y) ∂Q)‖ ≤ ‖x - x'‖
    rw [← integral_sub (hmax x) (hmax x')]
    have h := norm_integral_le_of_norm_le_const (μ := Q)
      (f := fun y => max x (Y y) - max x' (Y y)) (C := ‖x - x'‖)
      (Filter.Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using abs_max_sub_max_le_abs x x' (Y y))
    simpa using h
  have h1 : Integrable X P := hX.integrable (by norm_num)
  have h2 : Integrable (fun ω => (X ω)^2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (MemLp.integrable_norm_pow' (p := 2) hX)
  have h3 : Integrable (fun ω => g (X ω)) P := by
    refine (h1.norm.add (integrable_const ‖g 0‖)).mono'
      (hlip.continuous.measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have h := hlip.dist_le_mul (X ω) 0
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, sub_zero] at h
    calc
      ‖g (X ω)‖ = ‖(g (X ω) - g 0) + g 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖g (X ω) - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ ‖X ω‖ + ‖g 0‖ := add_le_add_left h _
  obtain ⟨k, w, a, hw, hw1, _, he⟩ :=
    D5.S3.Analytic.Convexity.MeasurableFiniteMoments.finite_moments_probability
      P (h1.prodMk (h2.prodMk h3)) (s := Set.univ) (by simp)
  rw [integral_pair h1 (h2.prodMk h3), integral_pair h2 h3] at he
  refine ⟨k, w, a, hw, hw1, ?_, ?_, ?_⟩
  · have h := congrArg Prod.fst he
    change (∑ i, w i • (X (a i), (X (a i))^2, g (X (a i)))).1 = _ at h
    rw [Prod.fst_sum] at h
    exact h
  · have h := congrArg (fun b : ℝ × ℝ × ℝ => b.2.1) he
    change (∑ i, w i • (X (a i), (X (a i))^2, g (X (a i)))).2.1 = _ at h
    rw [Prod.snd_sum, Prod.fst_sum] at h
    exact h
  · have h := congrArg (fun b : ℝ × ℝ × ℝ => b.2.2) he
    change (∑ i, w i • (X (a i), (X (a i))^2, g (X (a i)))).2.2 = _ at h
    rw [Prod.snd_sum, Prod.snd_sum] at h
    exact h

/-- A finite product mixture preserves the strict bound when each marginal gives positive
mass to nondegenerate components, every branch has the nonstrict bound, and the bound
is strict on branches whose components are all nondegenerate. -/
theorem strictness_transfer_centered_product_mixture
    {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (w : ∀ i, κ i → ℝ) (binary : ∀ i, Finset (κ i))
    (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (hbinary : ∀ i, 0 < ∑ j ∈ binary i, w i j)
    (F V : (∀ i, κ i) → ℝ) (hV : ∀ a, 0 ≤ V a) (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ a, F a ≤ c * Real.sqrt (V a))
    (hstrict : ∀ a, (∀ i, a i ∈ binary i) → F a < c * Real.sqrt (V a)) :
    (∑ a : ∀ i, κ i, (∏ i, w i (a i)) * F a) <
      c * Real.sqrt (∑ a : ∀ i, κ i, (∏ i, w i (a i)) * V a) := by
  classical
  let W := fun a : ∀ i, κ i => ∏ i, w i (a i)
  have hW (a : ∀ i, κ i) : 0 ≤ W a := Finset.prod_nonneg fun i _ => hw i (a i)
  have hW1 : ∑ a, W a = 1 := by
    change (∑ a : ∀ i, κ i, ∏ i, w i (a i)) = 1
    rw [← Fintype.prod_sum w]
    simp [hw1]
  have hex (i : ι) : ∃ j ∈ binary i, 0 < w i j := by
    by_contra! h
    exact (hbinary i).not_ge (Finset.sum_nonpos (h))
  choose a ha hwa using hex
  have hWa : 0 < W a := Finset.prod_pos fun i _ => hwa i
  change (∑ a, W a * F a) < c * Real.sqrt (∑ a, W a * V a)
  calc
    _ < ∑ a, W a * (c * Real.sqrt (V a)) := by
      apply Finset.sum_lt_sum
      · exact fun b _ => mul_le_mul_of_nonneg_left (hbound b) (hW b)
      · exact ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hstrict a ha) hWa⟩
    _ = c * (∑ a, W a * Real.sqrt (V a)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hW
        (fun a => mul_nonneg (hW a) (hV a))
      simp_rw [Real.sqrt_mul (hW _), ← mul_assoc, Real.mul_self_sqrt (hW _)] at hcs
      simpa only [hW1, Real.sqrt_one, one_mul] using hcs

private theorem sum_product_marginal_eq_sum_branches
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α κ : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (κ i)]
    (m : ∀ i, α i → ℝ) (w : ∀ i, κ i → ℝ) (K : ∀ i, κ i → α i → ℝ)
    (hm : ∀ i x, m i x = ∑ a, w i a * K i a x) (f : (∀ i, α i) → ℝ) :
    (∑ x : ∀ i, α i, (∏ i, m i (x i)) * f x) =
      ∑ a : ∀ i, κ i, (∏ i, w i (a i)) *
        (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * f x) := by
  calc
    _ = ∑ x : ∀ i, α i, (∑ a : ∀ i, κ i, ∏ i, w i (a i) * K i (a i) (x i)) * f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Fintype.prod_sum (fun i (a : κ i) => w i a * K i a (x i))]
      simp only [hm]
    _ = _ := by
      simp_rw [Finset.sum_mul, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum]

/-- When finite marginal laws are given by mixtures, the original product inherits
the strict bound from its branch expectations and second moments. -/
theorem finite_product_mean_lt_of_centered_mixture
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α κ : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (κ i)]
    (m : ∀ i, α i → ℝ) (w : ∀ i, κ i → ℝ) (K : ∀ i, κ i → α i → ℝ)
    (hm : ∀ i x, m i x = ∑ a, w i a * K i a x)
    (binary : ∀ i, Finset (κ i))
    (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (hbinary : ∀ i, 0 < ∑ j ∈ binary i, w i j)
    (f v : (∀ i, α i) → ℝ) (hK : ∀ i a x, 0 ≤ K i a x) (hv : ∀ x, 0 ≤ v x)
    (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ a : ∀ i, κ i,
      (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * f x) ≤
        c * Real.sqrt (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * v x))
    (hstrict : ∀ a : ∀ i, κ i, (∀ i, a i ∈ binary i) →
      (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * f x) <
        c * Real.sqrt (∑ x : ∀ i, α i, (∏ i, K i (a i) (x i)) * v x)) :
    (∑ x : ∀ i, α i, (∏ i, m i (x i)) * f x) <
      c * Real.sqrt (∑ x : ∀ i, α i, (∏ i, m i (x i)) * v x) := by
  rw [sum_product_marginal_eq_sum_branches m w K hm f,
      sum_product_marginal_eq_sum_branches m w K hm v]
  refine strictness_transfer_centered_product_mixture w binary hw hw1 hbinary
    _ _ (fun a => ?_) c hc hbound hstrict
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hK i (a i) (x i)) (hv x)

open MeasureTheory ProbabilityTheory

private theorem measurable_coordinateMaximum {M : ℕ} :
    Measurable (fun x : Fin M → ℝ => sSup (Set.range x)) :=
  Measurable.iSup fun i => measurable_pi_apply i

private theorem integrable_coordinateMaximum {M : ℕ} [NeZero M]
    (μ : Fin M → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, Integrable id (μ i)) :
    Integrable (fun x : Fin M → ℝ => sSup (Set.range x)) (Measure.pi μ) := by
  classical
  have hcoord (i : Fin M) : Integrable (fun x : Fin M → ℝ => x i) (Measure.pi μ) :=
    (measurePreserving_eval (μ := μ) i).integrable_comp_of_integrable (hμ i)
  have hsum : Integrable (fun x : Fin M → ℝ => ∑ i, ‖x i‖) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ => (hcoord i).norm
  refine hsum.mono' measurable_coordinateMaximum.aestronglyMeasurable (.of_forall fun x => ?_)
  have hle (i : Fin M) : ‖x i‖ ≤ ∑ j, ‖x j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ciSup_le fun i => (le_abs_self _).trans (hle i)⟩
  exact (neg_le_of_abs_le (hle (0 : Fin M))).trans
    (le_ciSup (Set.finite_range x).bddAbove 0)

private theorem coordinateMaximum_insertNth {n : ℕ} (i : Fin (n + 2))
    (x : ℝ) (y : Fin (n + 1) → ℝ) :
    sSup (Set.range (i.insertNth x y)) = max x (sSup (Set.range y)) := by
  change (⨆ j, i.insertNth x y j) = max x (⨆ j, y j)
  have hb := (Set.finite_range (i.insertNth x y)).bddAbove
  apply le_antisymm
  · refine ciSup_le (i.forall_iff_succAbove.2 ⟨?_, fun j => ?_⟩)
    · simpa only [Fin.insertNth_apply_same] using le_max_left x (⨆ j, y j)
    · rw [Fin.insertNth_apply_succAbove]
      exact (le_ciSup (Set.finite_range y).bddAbove j).trans (le_max_right _ _)
  · refine max_le ?_ (ciSup_le fun j => ?_)
    · simpa only [Fin.insertNth_apply_same] using le_ciSup hb i
    · simpa only [Fin.insertNth_apply_succAbove] using le_ciSup hb (i.succAbove j)

private theorem integral_coordinateMaximum_split {n : ℕ}
    (μ : Fin (n + 2) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, Integrable id (μ i)) (i : Fin (n + 2)) :
    (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ) =
      ∫ x, (∫ y : Fin (n + 1) → ℝ, max x (sSup (Set.range y))
        ∂Measure.pi (fun j => μ (i.succAbove j))) ∂μ i := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i).symm
  have he := (measurePreserving_piFinSuccAbove μ i).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i)
  have hcomp : (fun z => sSup (Set.range (e z))) =
      fun z => max z.1 (sSup (Set.range z.2)) := by
    funext z
    exact coordinateMaximum_insertNth i z.1 z.2
  have hF := he.integrable_comp_of_integrable (integrable_coordinateMaximum μ hμ)
  calc
    _ = ∫ z, sSup (Set.range (e z)) ∂(μ i).prod (Measure.pi (fun j => μ (i.succAbove j))) :=
      (he.integral_comp e.measurableEmbedding _).symm
    _ = _ := by
      rw [hcomp, integral_prod]
      exact hcomp ▸ hF

private theorem integral_coordinateMaximum_map {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (P : Measure Ω) (Z : Fin M → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) P)
    (hind : iIndepFun Z P) :
    (∫ ω, sSup (Set.range (fun i => Z i ω)) ∂P) =
      ∫ x : Fin M → ℝ, sSup (Set.range x) ∂Measure.pi (fun i => P.map (Z i)) := by
  rw [← hind.map_fun_eq_pi_map hZ,
    integral_map (.of_eval hZ) measurable_coordinateMaximum.aestronglyMeasurable]

private def weightMeasure {k : ℕ} (w : Fin k → ℝ) : Measure (Fin k) :=
  Measure.sum fun j => ENNReal.ofReal (w j) • Measure.dirac j

private theorem weightMeasure_singleton {k : ℕ} (w : Fin k → ℝ) (j : Fin k) :
    weightMeasure w {j} = ENNReal.ofReal (w j) := by
  rw [weightMeasure, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
  refine Finset.sum_eq_single j (fun a _ h => ?_) (by simp) |>.trans ?_
  · simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), h]
  · simp [Measure.smul_apply]

private theorem weightMeasure_probability {k : ℕ} (w : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    IsProbabilityMeasure (weightMeasure w) := by
  constructor
  rw [weightMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), hw1, ENNReal.ofReal_one]

private theorem memLp_of_finite_label {k : ℕ} (ν : Measure (Fin k)) [IsFiniteMeasure ν]
    (f : Fin k → ℝ) : MemLp f 2 ν := by
  have hf := (measurable_of_finite f).aestronglyMeasurable (μ := ν)
  refine (memLp_top_of_bound hf (∑ j, ‖f j‖) (.of_forall fun i => ?_)).mono_exponent (by norm_num)
  exact Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)

private theorem integral_weightMeasure_map {k : ℕ} (w z : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂(weightMeasure w).map z) = ∑ j, w j * f (z j) := by
  let := weightMeasure_probability w hw hw1
  rw [integral_map (measurable_of_finite z).aemeasurable hf.aestronglyMeasurable,
    integral_fintype ((memLp_of_finite_label _ _).integrable (by norm_num))]
  simp [measureReal_def, weightMeasure_singleton, ENNReal.toReal_ofReal, hw]


private theorem replace_maximum_marginal {n : ℕ}
    (μ : Fin (n + 2) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) (i : Fin (n + 2)) :
    ∃ (k : ℕ) (w z : Fin k → ℝ), (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∑ j, w j * z j) = (∫ x, x ∂μ i) ∧
      (∑ j, w j * (z j)^2) = (∫ x : ℝ, x^2 ∂μ i) ∧
      (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x)
        ∂Measure.pi (Function.update μ i ((weightMeasure w).map z))) =
        ∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ := by
  let Q := Measure.pi (fun j => μ (i.succAbove j))
  let Y := fun y : Fin (n + 1) → ℝ => sSup (Set.range y)
  have hμ₁ (j) : Integrable id (μ j) := (hμ j).integrable (by norm_num)
  have hY : Integrable Y Q := integrable_coordinateMaximum _ (fun j => hμ₁ (i.succAbove j))
  obtain ⟨k, w, z, hw, hw1, hfirst, hsecond, hmax⟩ :=
    finite_max_marginal_moments (μ i) Q id Y (hμ i) hY
  let := weightMeasure_probability w hw hw1
  have hz : Measurable z := measurable_of_finite _
  let ν := Function.update μ i ((weightMeasure w).map z)
  have hνeq : ν i = (weightMeasure w).map z := Function.update_self i _ μ
  have hνrest (j : Fin (n + 1)) : ν (i.succAbove j) = μ (i.succAbove j) :=
    Function.update_of_ne (Fin.succAbove_ne i j) _ _
  let (j : Fin (n + 2)) : IsProbabilityMeasure (ν j) := by
    by_cases h : j = i
    · subst j
      rw [hνeq]
      infer_instance
    · rw [show ν j = μ j from Function.update_of_ne h _ _]
      infer_instance
  have hν₁ (j : Fin (n + 2)) : Integrable id (ν j) := by
    by_cases h : j = i
    · subst j
      rw [hνeq]
      exact (integrable_map_measure measurable_id.aestronglyMeasurable hz.aemeasurable).2
        ((memLp_of_finite_label _ z).integrable (by norm_num))
    · rw [show ν j = μ j from Function.update_of_ne h _ _]
      exact hμ₁ j
  have hQ : Measure.pi (fun j => ν (i.succAbove j)) = Q := by
    congr 1
    exact funext hνrest
  have hg : Measurable (fun x : ℝ => ∫ y, max x (Y y) ∂Q) :=
    (show Measurable (fun z : ℝ × (Fin (n + 1) → ℝ) => max z.1 (Y z.2)) from
      measurable_fst.max (measurable_coordinateMaximum.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  refine ⟨k, w, z, hw, hw1, hfirst, hsecond, ?_⟩
  change (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi ν) = _
  rw [integral_coordinateMaximum_split ν hν₁ i,
    integral_coordinateMaximum_split μ hμ₁ i, hνeq, hQ]
  exact (integral_weightMeasure_map w z hw hw1 _ hg).trans hmax

private theorem integral_finite_product {M : ℕ} {k : Fin M → ℕ}
    (w z : (i : Fin M) → Fin (k i) → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, ∑ j, w i j = 1)
    (f : (Fin M → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂Measure.pi (fun i => (weightMeasure (w i)).map (z i))) =
      ∑ b : (i : Fin M) → Fin (k i), (∏ i, w i (b i)) * f (fun i => z i (b i)) := by
  classical
  let ρ (i : Fin M) := weightMeasure (w i)
  let (i : Fin M) : IsProbabilityMeasure (ρ i) := weightMeasure_probability _ (hw i) (hw1 i)
  have hz (i : Fin M) : Measurable (z i) := measurable_of_finite _
  let (i : Fin M) : IsProbabilityMeasure ((ρ i).map (z i)) :=
    inferInstance
  have htuple : Measurable (fun b : (i : Fin M) → Fin (k i) => fun i => z i (b i)) :=
    measurable_pi_iff.mpr fun i => (hz i).comp (measurable_pi_apply i)
  let g := fun b : (i : Fin M) → Fin (k i) => f (fun i => z i (b i))
  have hg : Integrable g (Measure.pi ρ) := by
    have hbound (b) : ‖g b‖ ≤ ∑ a, ‖g a‖ :=
      Finset.single_le_sum (fun a _ => norm_nonneg (g a)) (Finset.mem_univ b)
    exact ((memLp_top_of_bound (hf.comp htuple).aestronglyMeasurable _
      (.of_forall hbound)).mono_exponent (p := 1) le_top).integrable le_rfl
  change (∫ x, f x ∂Measure.pi (fun i => (ρ i).map (z i))) = _
  rw [← Measure.pi_map_pi (μ := ρ) (fun i => (hz i).aemeasurable),
    integral_map htuple.aemeasurable hf.aestronglyMeasurable, integral_fintype hg]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hs : ({b} : Set ((i : Fin M) → Fin (k i))) = Set.univ.pi (fun i => {b i}) := by
    ext a
    simp [funext_iff]
  rw [measureReal_def, hs, Measure.pi_pi, ENNReal.toReal_prod]
  simp [ρ, g, weightMeasure_singleton, ENNReal.toReal_ofReal, hw]

private theorem finite_product_maximum_moments {n : ℕ}
    (μ : Fin (n + 2) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) :
    ∃ (k : Fin (n + 2) → ℕ) (w z : (i : Fin (n + 2)) → Fin (k i) → ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      (∀ i, (∑ j, w i j * z i j) = ∫ x, x ∂μ i) ∧
      (∀ i, (∑ j, w i j * (z i j)^2) = ∫ x : ℝ, x^2 ∂μ i) ∧
      (∑ b : (i : Fin (n + 2)) → Fin (k i),
        (∏ i, w i (b i)) * sSup (Set.range (fun i => z i (b i)))) =
        ∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ := by
  classical
  have hpartial (s : Finset (Fin (n + 2))) :
      ∃ ν : Fin (n + 2) → Measure ℝ, (∀ i, IsProbabilityMeasure (ν i)) ∧
        (∀ i, MemLp id 2 (ν i)) ∧ (∀ i ∉ s, ν i = μ i) ∧
        (∀ i ∈ s, ∃ (k : ℕ) (w z : Fin k → ℝ),
          (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
          (∑ j, w j * z j) = (∫ x, x ∂μ i) ∧
          (∑ j, w j * (z j)^2) = (∫ x : ℝ, x^2 ∂μ i) ∧
          ν i = (weightMeasure w).map z) ∧
        (∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi ν) =
          ∫ x : Fin (n + 2) → ℝ, sSup (Set.range x) ∂Measure.pi μ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨μ, inferInstance, hμ, by simp, by simp, rfl⟩
    | @insert i s hi ih =>
      obtain ⟨ν, hprob, hν, hinactive, hactive, hmax⟩ := ih
      let (j : Fin (n + 2)) : IsProbabilityMeasure (ν j) := hprob j
      obtain ⟨k, w, z, hw, hw1, hfirst, hsecond, hstep⟩ := replace_maximum_marginal ν hν i
      let := weightMeasure_probability w hw hw1
      have hz : Measurable z := measurable_of_finite _
      let ν' := Function.update ν i ((weightMeasure w).map z)
      refine ⟨ν', ?_, ?_, ?_, ?_, hstep.trans hmax⟩
      · intro j
        by_cases h : j = i
        · subst j
          rw [show ν' i = (weightMeasure w).map z from Function.update_self i _ ν]
          infer_instance
        · simpa [ν', Function.update_of_ne h] using hprob j
      · intro j
        by_cases h : j = i
        · subst j
          rw [show ν' i = (weightMeasure w).map z from Function.update_self i _ ν]
          exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hz.aemeasurable).2
            (memLp_of_finite_label _ z)
        · simpa [ν', Function.update_of_ne h] using hν j
      · intro j hj
        have h : j ≠ i ∧ j ∉ s := by simpa using hj
        exact (Function.update_of_ne h.1 _ _).trans (hinactive j h.2)
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | hj
        · subst j
          rw [hinactive i hi] at hfirst hsecond
          exact ⟨k, w, z, hw, hw1, hfirst, hsecond, Function.update_self i _ ν⟩
        · obtain ⟨l, v, a, hv, hv1, ha₁, ha₂, ha⟩ := hactive j hj
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          exact ⟨l, v, a, hv, hv1, ha₁, ha₂, (Function.update_of_ne hne _ _).trans ha⟩
  obtain ⟨ν, _, _, _, hactive, hmax⟩ := hpartial Finset.univ
  choose k w z hw hw1 hfirst hsecond hν using fun i => hactive i (Finset.mem_univ i)
  refine ⟨k, w, z, hw, hw1, hfirst, hsecond, ?_⟩
  rw [show ν = fun i => (weightMeasure (w i)).map (z i) from funext hν] at hmax
  exact (integral_finite_product w z hw hw1 _ measurable_coordinateMaximum).symm.trans hmax

/-- Exact finite replacement of an independent centered square-integrable family.
The weighted product keeps the expected maximum, each mean, and each variance.
A replaced arm has zero second moment precisely when the original arm is almost surely zero. -/
theorem finite_independent_max_moments {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (hM : 2 ≤ M) (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin M → Ω → ℝ)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hcenter : ∀ i, (∫ ω, Z i ω ∂P) = 0)
    (hind : iIndepFun Z P) :
    ∃ (k : Fin M → ℕ) (w z : (i : Fin M) → Fin (k i) → ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      (∀ i, ∑ j, w i j * z i j = 0) ∧
      (∀ i, ∑ j, w i j * (z i j)^2 = ProbabilityTheory.variance (Z i) P) ∧
      (∀ i, (∑ j, w i j * (z i j)^2) = 0 ↔ ∀ᵐ ω ∂P, Z i ω = 0) ∧
      (∑ b : (i : Fin M) → Fin (k i),
        (∏ i, w i (b i)) * sSup (Set.range (fun i => z i (b i)))) =
        ∫ ω, sSup (Set.range (fun i => Z i ω)) ∂P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hM
  let μ (i) := P.map (Z i)
  have hmeas (i) : AEMeasurable (Z i) P := (hZ i).aemeasurable
  let (i : Fin (n + 2)) : IsProbabilityMeasure (μ i) :=
    inferInstance
  have hμ (i) : MemLp id 2 (μ i) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hmeas i)).2 (hZ i)
  obtain ⟨k, w, z, hw, hw1, hfirst, hsecond, hmax⟩ := finite_product_maximum_moments μ hμ
  have hvar (i) : (∑ j, w i j * (z i j)^2) = ProbabilityTheory.variance (Z i) P := by
    rw [hsecond i, ProbabilityTheory.variance_of_integral_eq_zero (hmeas i) (hcenter i)]
    exact integral_map (hmeas i) (measurable_id.pow_const 2).aestronglyMeasurable
  refine ⟨k, w, z, hw, hw1, ?_, hvar, ?_, hmax.trans
    (integral_coordinateMaximum_map P Z hmeas hind).symm⟩
  · intro i
    rw [hfirst i]
    exact (integral_map (hmeas i) measurable_id.aestronglyMeasurable).trans (hcenter i)
  · intro i
    rw [hvar i]
    constructor
    · intro hi
      simpa only [hcenter i] using ProbabilityTheory.ae_eq_integral_of_variance_eq_zero (hZ i) hi
    · intro hi
      rw [ProbabilityTheory.variance_of_integral_eq_zero (hmeas i) (hcenter i)]
      have hzero : (fun ω => (Z i ω)^2) =ᵐ[P] fun _ => (0 : ℝ) :=
        hi.mono fun ω hω => by simp [hω]
      rw [integral_congr_ae hzero, integral_zero]

#print axioms finite_centered_two_point_mixture
#print axioms finite_max_marginal_moments
#print axioms strictness_transfer_centered_product_mixture
#print axioms finite_product_mean_lt_of_centered_mixture
#print axioms finite_independent_max_moments

end
end D5.Probability.Extremal.WinnersBiasDeterministicArm
