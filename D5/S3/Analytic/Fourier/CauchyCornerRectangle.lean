/- GID: D5/S3/Analytic/Fourier/CauchyCornerRectangle
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerRectangle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed logarithmic comparison for a Cauchy corner with a longer input. -/

import D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
import D5.S3.Analytic.Fourier.CauchyCornerTail
import D5.S3.Analytic.Fourier.CauchyCornerFinitePart

/-! # Rectangular Cauchy corners -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open scoped ENNReal Topology
open D5.S3.Analytic.Fourier.CauchyCornerTrace
open D5.S3.Analytic.Fourier.CauchyCornerSquareComparison
open D5.S3.Analytic.Fourier.CauchyCornerTail

namespace D5.S3.Analytic.Fourier.CauchyCornerRectangle

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private theorem right_compression {a m : ℝ} {J : Set ℝ} (hsub : Ioo 0 m ⊆ J)
    (hC : MemLp (tailKernel a m J) 2 volPair)
    (hS : MemLp (cornerKernel a m m) 2 volPair) :
    ∃ P : Line →L[ℂ] Line, ‖P‖ ≤ 1 ∧
      integralKernelOp vol (tailKernel a m J) hC * P =
        integralKernelOp vol (cornerKernel a m m) hS := by
  let g : ℝ → ℂ := (Ioo 0 m).indicator (fun _ => 1)
  have hg₁ (y : ℝ) : ‖g y‖ ≤ 1 := by
    by_cases hy : y ∈ Ioo 0 m <;> simp [g, hy]
  have hg : MemLp g ∞ vol :=
    memLp_top_of_bound ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable)
      1 (.of_forall hg₁)
  refine ⟨mulOp vol g hg, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mulOp_ae vol g hg f] with y hy
    rw [hy, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg₁ y)
  · ext1 f
    apply Lp.ext
    filter_upwards [integralKernelOp_ae vol _ hC (mulOp vol g hg f),
      integralKernelOp_ae vol _ hS f] with x hx hx'
    change integralKernelOp vol _ hC (mulOp vol g hg f) x = _
    rw [hx, hx']
    apply integral_congr_ae
    filter_upwards [mulOp_ae vol g hg f] with y hy
    rw [hy, ← mul_assoc]
    congr 1
    by_cases hxm : x ∈ Ioo 0 m
    · by_cases hym : y ∈ Ioo 0 m
      · simp [g, tailKernel, cornerKernel, hxm, hym, hsub hym]
      · simp [g, cornerKernel, hym]
    · simp [tailKernel, cornerKernel, hxm]

private theorem split_input {a m N : ℝ} {J : Set ℝ} (hleft : J ∩ Iio N = Ioo 0 N)
    (hC : MemLp (tailKernel a m J) 2 volPair)
    (hS : MemLp (cornerKernel a m N) 2 volPair)
    (hD : MemLp (tailKernel a m (J ∩ Ioi N)) 2 volPair) :
    integralKernelOp vol (tailKernel a m J) hC =
      integralKernelOp vol (cornerKernel a m N) hS +
        integralKernelOp vol (tailKernel a m (J ∩ Ioi N)) hD := by
  let K := ![cornerKernel a m N, tailKernel a m (J ∩ Ioi N)]
  have hK (i : Fin 2) : MemLp (K i) 2 volPair := by
    fin_cases i
    · exact hS
    · exact hD
  have hN : ∀ᵐ p : ℝ × ℝ ∂volPair, p.2 ≠ N :=
    (quasiMeasurePreserving_snd (μ := vol) (ν := vol)).ae
      (show ∀ᵐ y : ℝ ∂vol, y ≠ N from by simp [ae_iff])
  have he : tailKernel a m J =ᵐ[volPair] fun p => ∑ i, (1 : ℂ) * K i p := by
    filter_upwards [hN] with p hp
    have hl : p.2 ∈ Ioo 0 N ↔ p.2 ∈ J ∧ p.2 < N := by
      rw [← hleft]
      rfl
    simp only [Fin.sum_univ_two, one_mul, K, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hx : p.1 ∈ Ioo 0 m
    · by_cases hy : p.2 ∈ J
      · rcases lt_or_gt_of_ne hp with hlt | hgt
        · simp [tailKernel, cornerKernel, hx, hy, hl, hlt, not_lt.mpr hlt.le]
        · simp [tailKernel, cornerKernel, hx, hy, hl, hgt, not_lt.mpr hgt.le]
      · simp [tailKernel, cornerKernel, hx, hy, hl]
    · simp [tailKernel, cornerKernel, hx]
  calc
    _ = integralKernelOp vol _ (hC.ae_eq he) :=
      integralKernelOp_congr_ae vol hC (hC.ae_eq he) he
    _ = _ := by
      rw [kernelOp_weighted_sum K hK (fun _ => 1) (hC.ae_eq he)]
      simp [Fin.sum_univ_two, K]

private theorem traceNorm_right_compression {C S P : Line →L[ℂ] Line}
    (hC : IsTraceClass C) (hS : IsTraceClass S) (hP : ‖P‖ ≤ 1) (heq : C * P = S) :
    traceNorm S hS ≤ traceNorm C hC := by
  have he : (1 : Line →L[ℂ] Line) * C * P = S := by simpa only [one_mul] using heq
  have hProd : IsTraceClass ((1 : Line →L[ℂ] Line) * C * P) := he.symm ▸ hS
  have hId : ‖(1 : Line →L[ℂ] Line)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc
    _ = traceNorm _ hProd := traceNorm_transport he.symm hS
    _ ≤ ‖(1 : Line →L[ℂ] Line)‖ * traceNorm C hC * ‖P‖ := traceNorm_mul_mul_le hC hProd
    _ ≤ traceNorm C hC * ‖P‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (traceNorm_nonneg C hC) hId)
        (norm_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (traceNorm_nonneg C hC) hP

private theorem traceNorm_split_le {C S D : Line →L[ℂ] Line}
    (hC : IsTraceClass C) (hS : IsTraceClass S) (hD : IsTraceClass D) (he : C = S + D) :
    traceNorm C hC ≤ traceNorm S hS + traceNorm D hD :=
  (traceNorm_transport he hC).le.trans (traceNorm_add_le hS hD (he ▸ hC))

section Centered

open TraceClass Real
open D5.S3.Analytic.Fourier.CauchyCornerFinitePart (square finitePart cauchy_corner_finite_part)

private theorem unit_square_centered_lower {r : ℝ} (hr : 0 ≤ r)
    (hK : MemLp (cornerKernel 1 r r) 2 volPair)
    (hT : IsTraceClass (integralKernelOp vol (cornerKernel 1 r r) hK)) :
    let deviation := traceNorm _ hT - 1 / 2 * log (1 + 2 * r)
    0 ≤ deviation ∧ (0 < r → 0 < deviation) := by
  have hs : square r = TraceClass.ofOperator _ hT := by
    rw [square, dite_eq_left hr]
  have hzero := cauchy_corner_finite_part.1
  have hstrict (hpos : 0 < r) : 0 < finitePart r := by
    rw [← hzero]
    exact (cauchy_corner_finite_part.2.1 0 r le_rfl hr).2 hpos
  have hnonneg : 0 ≤ finitePart r := by
    rcases hr.eq_or_lt with rfl | hpos
    · rw [hzero]
    · exact (hstrict hpos).le
  constructor
  · rwa [finitePart, hs, norm_eq_traceNorm] at hnonneg
  · intro hpos
    have h := hstrict hpos
    rwa [finitePart, hs, norm_eq_traceNorm] at h

/-- After the regularizer is scaled to one, the short square bounds the
centered trace norm below and its longer-input tail bounds the increment. -/
theorem cauchy_corner_unit_rectangle_centered_bounds {r : ℝ} (hr : 0 ≤ r)
    {J : Set ℝ} (hJ : MeasurableSet J) (hshort : Ioo 0 r ⊆ J) (hpos : J ⊆ Ioi 0)
    (hC : MemLp (tailKernel 1 r J) 2 volPair)
    (hCT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hC)) :
    let n := traceNorm (integralKernelOp vol (tailKernel 1 r J) hC) hCT
    0 ≤ n - 1 / 2 * log (1 + 2 * r) ∧
      (0 < r → 0 < n - 1 / 2 * log (1 + 2 * r)) ∧
      n - 1 / 2 * log (1 + 2 * r) ≤
        sqrt 2 * (1 - exp (-2) / 2) + sqrt π * sqrt (r / (1 + r)) := by
  obtain ⟨hS, _, hST, _, _, hsabs, _⟩ :=
    cauchy_corner_square_comparison_improved 1 r one_pos hr
  obtain ⟨P, hP, hSP⟩ := right_compression hshort hC hS
  let C := integralKernelOp vol (tailKernel 1 r J) hC
  let S := integralKernelOp vol (cornerKernel 1 r r) hS
  have hlo : traceNorm S hST ≤ traceNorm C hCT :=
    traceNorm_right_compression hCT hST hP hSP
  obtain ⟨hSquareLow,hSquareStrict⟩ := unit_square_centered_lower hr hS hST
  have hcompress := sub_le_sub_right hlo (1 / 2 * log (1 + 2 * r))
  refine ⟨hSquareLow.trans hcompress,fun hpos => (hSquareStrict hpos).trans_le hcompress,?_⟩
  obtain ⟨hD, hDT, htail⟩ := cauchy_corner_tail_trace 1 r r (J ∩ Ioi r) one_pos hr hr
    (hJ.inter measurableSet_Ioi) inter_subset_right
  let D := integralKernelOp vol (tailKernel 1 r (J ∩ Ioi r)) hD
  have hleft : J ∩ Iio r = Ioo 0 r :=
    Subset.antisymm (fun _ hx => ⟨hpos hx.1, hx.2⟩) (fun _ hx => ⟨hshort hx, hx.2⟩)
  have he : C = S + D := split_input hleft hC hS hD
  have hi : traceNorm C hCT ≤ traceNorm S hST + traceNorm D hDT :=
    traceNorm_split_le hCT hST hDT he
  have hSquareHigh := (le_abs_self _).trans hsabs
  simp only [div_one] at hSquareHigh
  change traceNorm C hCT - 1 / 2 * log (1 + 2 * r) ≤ _
  linarith only [hi, htail, hSquareHigh]

end Centered

/-- The signed logarithmic comparison for a measurable longer input containing the short side. -/
theorem cauchy_corner_rectangle_comparison (a m : ℝ) (J : Set ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hJ : MeasurableSet J) (hshort : Ioo 0 m ⊆ J) (hpositive : J ⊆ Ioi 0) :
    ∃ (hC : MemLp (tailKernel a m J) 2 volPair)
      (hCT : IsTraceClass (integralKernelOp vol (tailKernel a m J) hC)),
      -Real.sqrt 2 ≤
        traceNorm (integralKernelOp vol (tailKernel a m J) hC) hCT -
          1 / 2 * Real.log (1 + 2 * m / a) ∧
      traceNorm (integralKernelOp vol (tailKernel a m J) hC) hCT -
          1 / 2 * Real.log (1 + 2 * m / a) ≤
        Real.sqrt 2 + Real.sqrt Real.pi * Real.sqrt (m / (a + m)) := by
  obtain ⟨hC, hCT, _⟩ := cauchy_corner_tail_trace a m 0 J ha hm le_rfl hJ hpositive
  obtain ⟨hS, _, hST, _, _, hSquare⟩ := cauchy_corner_square_comparison a m ha hm
  obtain ⟨hD, hDT, htail⟩ := cauchy_corner_tail_trace a m m (J ∩ Ioi m) ha hm hm
    (hJ.inter measurableSet_Ioi) inter_subset_right
  let C := integralKernelOp vol (tailKernel a m J) hC
  let S := integralKernelOp vol (cornerKernel a m m) hS
  let D := integralKernelOp vol (tailKernel a m (J ∩ Ioi m)) hD
  obtain ⟨P, hP, hSP⟩ := right_compression hshort hC hS
  have hlower : traceNorm S hST ≤ traceNorm C hCT :=
    traceNorm_right_compression hCT hST hP hSP
  have hleft : J ∩ Iio m = Ioo 0 m :=
    Subset.antisymm (fun x hx => ⟨hpositive hx.1, hx.2⟩) (fun x hx => ⟨hshort hx, hx.2⟩)
  have he : C = S + D := split_input hleft hC hS hD
  have hupper : traceNorm C hCT ≤ traceNorm S hST + traceNorm D hDT :=
    traceNorm_split_le hCT hST hDT he
  obtain ⟨hslo, hshi⟩ := abs_le.mp hSquare
  refine ⟨hC, hCT, hslo.trans (sub_le_sub_right hlower _), ?_⟩
  calc
    _ ≤ traceNorm S hST + traceNorm D hDT - (1 / 2 * Real.log (1 + 2 * m / a)) :=
      sub_le_sub_right hupper _
    _ = traceNorm S hST - (1 / 2 * Real.log (1 + 2 * m / a)) + traceNorm D hDT :=
      add_sub_right_comm _ _ _
    _ ≤ _ := add_le_add hshi htail

/-- With fixed output interval, the half-line operator minus its input truncation is exactly
the tail operator. The truncations converge in full trace norm. -/
theorem cauchy_corner_half_line_convergence (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    ∃ (hHalf : MemLp (tailKernel a m (Ioi 0)) 2 volPair)
      (hHalfT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi 0)) hHalf))
      (hK : ∀ N : ℝ, MemLp (cornerKernel a m N) 2 volPair)
      (hT : ∀ N, IsTraceClass (integralKernelOp vol (cornerKernel a m N) (hK N))),
      (∀ N : ℝ, 0 ≤ N → ∃ hD : MemLp (tailKernel a m (Ioi N)) 2 volPair,
        integralKernelOp vol (tailKernel a m (Ioi 0)) hHalf -
          integralKernelOp vol (cornerKernel a m N) (hK N) =
            integralKernelOp vol (tailKernel a m (Ioi N)) hD ∧
        ‖TraceClass.ofOperator _ hHalfT - TraceClass.ofOperator _ (hT N)‖ ≤
          Real.sqrt Real.pi * Real.sqrt (m / (a + N))) ∧
      Tendsto (fun N => TraceClass.ofOperator _ (hT N)) atTop
        (𝓝 (TraceClass.ofOperator _ hHalfT)) := by
  obtain ⟨hHalf, hHalfT, _⟩ := cauchy_corner_tail_trace a m 0 (Ioi 0) ha hm le_rfl
    measurableSet_Ioi Subset.rfl
  have hfinite (N : ℝ) :
      ∃ (hK : MemLp (cornerKernel a m N) 2 volPair)
        (hT : IsTraceClass (integralKernelOp vol (cornerKernel a m N) hK)),
        traceNorm _ hT ≤ Real.sqrt Real.pi * Real.sqrt (m / (a + 0)) :=
    cauchy_corner_tail_trace a m 0 (Ioo 0 N) ha hm le_rfl measurableSet_Ioo (fun _ h => h.1)
  choose hK hT hboundFinite using hfinite
  let half := TraceClass.ofOperator _ hHalfT
  let C (N : ℝ) := TraceClass.ofOperator _ (hT N)
  have hdiff (N : ℝ) (hN : 0 ≤ N) :
      ∃ hD : MemLp (tailKernel a m (Ioi N)) 2 volPair,
        half.1 - (C N).1 = integralKernelOp vol (tailKernel a m (Ioi N)) hD ∧
        ‖half - C N‖ ≤ Real.sqrt Real.pi * Real.sqrt (m / (a + N)) := by
    obtain ⟨hD, hDT, hbound⟩ := cauchy_corner_tail_trace a m N (Ioi N) ha hm hN
      measurableSet_Ioi Subset.rfl
    have hright : Ioi 0 ∩ Ioi N = Ioi N :=
      inter_eq_right.mpr (Ioi_subset_Ioi hN)
    have hD' : MemLp (tailKernel a m (Ioi 0 ∩ Ioi N)) 2 volPair :=
      by simpa only [hright] using hD
    have hsplit := split_input Ioi_inter_Iio hHalf (hK N) hD'
    have he : half.1 - (C N).1 = integralKernelOp vol (tailKernel a m (Ioi N)) hD := by
      have hrightOp : integralKernelOp vol (tailKernel a m (Ioi 0 ∩ Ioi N)) hD' =
          integralKernelOp vol (tailKernel a m (Ioi N)) hD :=
        integralKernelOp_congr_ae vol hD' hD (.of_forall fun p => by rw [hright])
      change integralKernelOp vol (tailKernel a m (Ioi 0)) hHalf -
        integralKernelOp vol (cornerKernel a m N) (hK N) = _
      rw [hsplit, hrightOp, add_sub_cancel_left]
    have hnorm : half - C N = TraceClass.ofOperator _ hDT := Subtype.ext he
    refine ⟨hD, he, ?_⟩
    rw [hnorm]
    exact hbound
  refine ⟨hHalf, hHalfT, hK, hT, hdiff, ?_⟩
  have hdenom : Tendsto (fun N : ℝ => a + N) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_id
  have hdiv : Tendsto (fun N : ℝ => m / (a + N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenom
  have hrate : Tendsto (fun N : ℝ => Real.sqrt Real.pi * Real.sqrt (m / (a + N)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hdiv.sqrt.const_mul (Real.sqrt Real.pi)
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hrate
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  rw [dist_comm, dist_eq_norm]
  obtain ⟨_, _, hb⟩ := hdiff N hN
  exact hb

end D5.S3.Analytic.Fourier.CauchyCornerRectangle
