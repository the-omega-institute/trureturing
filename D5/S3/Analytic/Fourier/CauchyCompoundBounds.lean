/- GID: D5/S3/Analytic/Fourier/CauchyCompoundBounds
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompoundBounds
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Uniform majorants, square integrability and positivity of the continued Cauchy compounds. -/

import D5.S3.Analytic.Fourier.CauchyCompoundMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-! # Bounds for the continued Cauchy compounds

The scalar majorant is uniform in the signed parameter, including both singular
endpoints. The product bound uses the actual determinant on the ordered chamber.
The model and spectral application are from
[Books #10057](https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompoundBounds

open MeasureTheory Set Filter
open CauchyCompoundMoment
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open scoped BigOperators

noncomputable section

private theorem scalarIntegral_bound {N t p q : ℝ} (hN : 0 < N) (ht : 0 < t)
    (hp : t ≤ p) (hq : N ≤ q) :
    (∫ w : ℝ in Ioi 0, ((w + p) * (w + q))⁻¹) ≤
      4 * N ^ (-3 / 4 : ℝ) * t ^ (-1 / 4 : ℝ) + N⁻¹ := by
  let f (w : ℝ) := ((w + p) * (w + q))⁻¹
  let g (w : ℝ) := N⁻¹ * t ^ (-1 / 4 : ℝ) * w ^ (-3 / 4 : ℝ)
  let h (w : ℝ) := w ^ (-2 : ℝ)
  have hfmeas : Measurable f := by unfold f; fun_prop
  have hfnonneg {w : ℝ} (hw : 0 < w) : 0 ≤ f w := by
    unfold f
    have hp' := ht.trans_le hp
    have hq' := hN.trans_le hq
    positivity
  have hnear {w : ℝ} (hw : 0 < w) : f w ≤ g w := by
    have hp' : 0 < w + p := by linarith
    have hq' : 0 < w + q := by linarith
    have hgeom : t ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ) ≤ w + p := by
      calc
        _ ≤ (w + p) ^ (1 / 4 : ℝ) * (w + p) ^ (3 / 4 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow ht.le (by linarith) (by norm_num))
            (Real.rpow_le_rpow hw.le (by linarith) (by norm_num)) (by positivity) (by positivity)
        _ = w + p := by rw [← Real.rpow_add hp']; norm_num
    have hmul : N * (t ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ)) ≤ (w + p) * (w + q) := by
      rw [mul_comm N]
      exact mul_le_mul hgeom (by linarith) hN.le hp'.le
    have hpos : 0 < N * (t ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ)) := by positivity
    unfold f g
    calc
      _ ≤ (N * (t ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ)))⁻¹ := inv_anti₀ hpos hmul
      _ = _ := by
        rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, show (-3 / 4 : ℝ) = -(3 / 4) by ring,
          Real.rpow_neg ht.le, Real.rpow_neg hw.le]
        simp only [mul_inv_rev]
        ring
  have hfar {w : ℝ} (hw : 0 < w) : f w ≤ h w := by
    have hmul : w * w ≤ (w + p) * (w + q) :=
      mul_le_mul (by linarith) (by linarith) hw.le (by linarith)
    unfold f h
    rw [Real.rpow_neg hw.le, Real.rpow_two, pow_two]
    exact inv_anti₀ (mul_pos hw hw) hmul
  have hg : IntegrableOn g (Ioc 0 N) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := N)
      (r := -3 / 4) (by norm_num)).1).const_mul _
  have hh : IntegrableOn h (Ioi N) := integrableOn_Ioi_rpow_of_lt (by norm_num) hN
  have hfi : IntegrableOn f (Ioc 0 N) := by
    refine hg.mono' hfmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
    exact ae_of_all _ fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg hw.1)]
      exact hnear hw.1
  have hfj : IntegrableOn f (Ioi N) := by
    refine hh.mono' hfmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
    exact ae_of_all _ fun w hw => by
      have hw' : 0 < w := hN.trans hw
      rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg hw')]
      exact hfar hw'
  change (∫ w in Ioi 0, f w) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hN.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hfi hfj]
  calc
    _ ≤ (∫ w in Ioc 0 N, g w) + ∫ w in Ioi N, h w :=
      add_le_add (setIntegral_mono_on hfi hg measurableSet_Ioc fun _ hw => hnear hw.1)
        (setIntegral_mono_on hfj hh measurableSet_Ioi fun _ hw => hfar (hN.trans hw))
    _ = _ := by
      unfold g h
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hN.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3 / 4)),
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hN]
      norm_num [Real.zero_rpow, Real.rpow_neg_one]
      rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub hN,
        Real.rpow_one, div_eq_mul_inv]
      ring

/-- A single-coordinate envelope for both signs of the continuation parameter. -/
def continuedCauchyMajorant (N t : ℝ) : ℝ :=
  (1 + 4 * N ^ (-3 / 4 : ℝ) + N⁻¹) * (1 + t ^ (-1 / 4 : ℝ))

private theorem continuedCauchyMajorant_one_le {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    1 ≤ continuedCauchyMajorant N t := by
  unfold continuedCauchyMajorant
  apply one_le_mul_of_one_le_of_one_le
  · have h₁ : 0 ≤ N ^ (-3 / 4 : ℝ) := by positivity
    have h₂ : 0 ≤ N⁻¹ := by positivity
    linarith
  · have h₃ : 0 ≤ t ^ (-1 / 4 : ℝ) := by positivity
    linarith

private theorem scalarIntegral_le_majorant {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    4 * N ^ (-3 / 4 : ℝ) * t ^ (-1 / 4 : ℝ) + N⁻¹ ≤ continuedCauchyMajorant N t := by
  unfold continuedCauchyMajorant
  have h₁ : 0 ≤ N ^ (-3 / 4 : ℝ) := by positivity
  have h₂ : 0 ≤ N⁻¹ := by positivity
  have h₃ : 0 ≤ t ^ (-1 / 4 : ℝ) := by positivity
  nlinarith

/-- The exact continued scalar kernel has a separable bound on the closed
signed interval, for every pair of positive outer coordinates. -/
theorem abs_continuedCauchy_le_majorant {N b u x : ℝ} (hN : 0 < N)
    (hb : b ∈ Icc (-N) N) (hu : 0 < u) (hx : 0 < x) :
    |continuedCauchy N b u x| ≤ continuedCauchyMajorant N u * continuedCauchyMajorant N x := by
  have hp : 0 < N - b + u := by linarith [hb.2]
  have hq : 0 < N + b + x := by linarith [hb.1]
  have hkernel : 0 ≤ continuedCauchy N b u x :=
    setIntegral_nonneg measurableSet_Ioi fun w hw => by
      have hw' : 0 < w := hw
      positivity
  rw [abs_of_nonneg hkernel]
  rcases le_total 0 b with h | h
  · calc
      continuedCauchy N b u x ≤ _ :=
        scalarIntegral_bound hN hu (show u ≤ N - b + u by linarith [hb.2])
          (show N ≤ N + b + x by linarith)
      _ ≤ continuedCauchyMajorant N u := scalarIntegral_le_majorant hN hu
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (continuedCauchyMajorant_one_le hN hu))
        (continuedCauchyMajorant_one_le hN hx)
  · have hswap : continuedCauchy N b u x =
        ∫ w : ℝ in Ioi 0, ((w + (N + b + x)) * (w + (N - b + u)))⁻¹ := by
      simp only [continuedCauchy, mul_comm ( _ + (N - b + u)) (_ + (N + b + x))]
    rw [hswap]
    calc
      _ ≤ _ := scalarIntegral_bound hN hx (show x ≤ N + b + x by linarith [hb.1])
        (show N ≤ N - b + u by linarith)
      _ ≤ continuedCauchyMajorant N x := scalarIntegral_le_majorant hN hx
      _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans (continuedCauchyMajorant_one_le hN hx))
        (continuedCauchyMajorant_one_le hN hu)

theorem majorant_sq_integrable {N m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun t => continuedCauchyMajorant N t ^ 2) (Ioo 0 m) := by
  let c : ℝ := 1 + 4 * N ^ (-3 / 4 : ℝ) + N⁻¹
  have hi (r : ℝ) (hr : -1 < r) : IntegrableOn (fun t : ℝ => t ^ r) (Ioo 0 m) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hm).2 hr
  have h : IntegrableOn (fun t : ℝ => c ^ 2 * (1 + 2 * t ^ (-1 / 4 : ℝ) + t ^ (-1 / 2 : ℝ)))
      (Ioo 0 m) := by
    apply Integrable.const_mul _ _
    exact ((integrable_const (1 : ℝ)).add ((hi _ (by norm_num)).const_mul 2)).add
      (hi _ (by norm_num))
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have ht' : 0 < t := ht.1
  have hsq : t ^ (-1 / 2 : ℝ) = (t ^ (-1 / 4 : ℝ)) ^ 2 := by
    rw [pow_two, ← Real.rpow_add ht']
    norm_num
  change c ^ 2 * (1 + 2 * t ^ (-1 / 4 : ℝ) + t ^ (-1 / 2 : ℝ)) =
    (c * (1 + t ^ (-1 / 4 : ℝ))) ^ 2
  rw [hsq]
  ring

variable {k : ℕ}

private def tupleMajorant (N : ℝ) (U : Fin k → ℝ) : ℝ :=
  ∏ i, continuedCauchyMajorant N (U i)

private theorem norm_compound_le {N b : ℝ} (hN : 0 < N) (hb : b ∈ Icc (-N) N)
    {U X : Fin k → ℝ} (hU : ∀ i, 0 < U i) (hX : ∀ i, 0 < X i) :
    ‖continuedCauchyCompound N b U X‖ ≤ (k.factorial : ℝ) * (tupleMajorant N U * tupleMajorant N X) := by
  classical
  unfold continuedCauchyCompound
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k),
        ‖Equiv.Perm.sign σ • ∏ i, continuedCauchy N b (U (σ i)) (X i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin k), tupleMajorant N U * tupleMajorant N X := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_units_zsmul, norm_prod]
      calc
        _ ≤ ∏ i, (continuedCauchyMajorant N (U (σ i)) * continuedCauchyMajorant N (X i)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
            rw [Real.norm_eq_abs]
            exact abs_continuedCauchy_le_majorant hN hb (hU (σ i)) (hX i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun j => continuedCauchyMajorant N (U j))]
          rfl
    _ = _ := by simp [Fintype.card_perm]

theorem measurable_scalar (N b : ℝ) :
    Measurable (fun p : ℝ × ℝ => continuedCauchy N b p.1 p.2) := by
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ((p.2 + (N - b + p.1.1)) * (p.2 + (N + b + p.1.2)))⁻¹) := by fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable

private theorem measurable_compound (N b : ℝ) :
    Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) => continuedCauchyCompound N b p.1 p.2) := by
  classical
  simp only [continuedCauchyCompound, Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_sum
  intro σ _
  apply Measurable.const_mul
  apply Finset.measurable_prod
  intro i _
  have heval : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) => (p.1 (σ i), p.2 i)) := by
    fun_prop
  exact (measurable_scalar N b).comp heval

/-- Lebesgue measure restricted to strictly ordered tuples in the open interval. -/
def compoundMeasure (k : ℕ) (m : ℝ) : Measure (Fin k → ℝ) :=
  volume.restrict (orderedChamber m)

instance (m : ℝ) : SFinite (compoundMeasure k m) := by
  unfold compoundMeasure
  infer_instance

private theorem tupleMajorant_sq_integrable {N m : ℝ} (hm : 0 < m) :
    Integrable (fun U : Fin k → ℝ => tupleMajorant N U ^ 2) (compoundMeasure k m) := by
  have h := Integrable.fintype_prod (ι := Fin k) (fun _ =>
    majorant_sq_integrable (N := N) hm)
  simp only [Finset.prod_pow] at h
  change Integrable (fun U : Fin k → ℝ => tupleMajorant N U ^ 2) _ at h
  rw [← Measure.restrict_pi_pi, ← volume_pi] at h
  exact h.mono_measure (Measure.restrict_mono (fun {_} hU => Set.mem_univ_pi.mpr hU.2) le_rfl)

/-- The real determinant, viewed as a complex kernel, is square integrable on
the product of the two ordered chambers, including at either signed endpoint. -/
theorem continuedCauchyCompound_memLp {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    MemLp (fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
      (continuedCauchyCompound N b p.1 p.2 : ℂ)) 2 ((compoundMeasure k m).prod (compoundMeasure k m)) := by
  have hmeas := Complex.continuous_ofReal.measurable.comp (measurable_compound (k := k) N b)
  refine (integrable_norm_rpow_iff hmeas.aestronglyMeasurable (by norm_num)
    (by norm_num)).1 ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have ht := tupleMajorant_sq_integrable (k := k) (N := N) hm
  refine ((ht.mul_prod ht).const_mul ((k.factorial : ℝ) ^ 2)).mono'
    (hmeas.norm.pow_const 2).aestronglyMeasurable ?_
  have hs := (orderedChamber_open (k := k) m).measurableSet
  have hch : ∀ᵐ U ∂compoundMeasure k m, U ∈ orderedChamber m := ae_restrict_mem hs
  have hch_prod := (Measure.ae_prod_mem_iff_ae_ae_mem (hs.prod hs)).2
    (hch.mono fun _ hU => hch.mono fun _ hX => ⟨hU, hX⟩)
  filter_upwards [hch_prod] with p hp
  have hU (i : Fin k) := (hp.1.2 i).1
  have hX (i : Fin k) := (hp.2.2 i).1
  have hbound := norm_compound_le hN hb hU hX
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Function.comp_apply, Complex.norm_real, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) hbound

/-- The determinant is strictly positive at every pair of chamber points. -/
theorem continuedCauchyCompound_pos {N m b : ℝ} (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) {U X : Fin k → ℝ}
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    0 < continuedCauchyCompound N b U X := by
  obtain ⟨heq, hpos⟩ := continuedCauchyCompound_eq_compact hk N m b hN hm hb U X hU hX
  rw [heq]
  exact mul_pos (mul_pos (mul_pos (pow_pos (inv_pos.mpr (add_pos hN hm)) _)
    (differences_pos hU.1)) (differences_pos hX.1)) hpos

private theorem normalizer_lower {a c : Fin k → ℝ}
    (ha : ∀ i, a i ∈ Ioo (-1) 1) (hc : ∀ i, c i ∈ Ioo (-1) 1) :
    (1 / 4 : ℝ) ^ (k * k) * compactNormalizer (fun _ => 0 : Fin k → ℝ) (fun _ => 0) ≤
      compactNormalizer a c := by
  let f (y : Fin k → ℝ) := orderedDifferences y ^ 2
  have hfactor (d : ℝ) (hd : d ∈ Ioo (-1) 1) {y : ℝ} (hy : y ∈ Icc 0 1) :
      1 / 2 ≤ reciprocalFactor d y := by
    have hupper : 1 - d * y ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hd.1.le hy.1
      linarith [hy.2]
    simpa only [reciprocalFactor, one_div] using inv_anti₀ (compactDenominator_pos hd.2 hy) hupper
  have htilt {y : Fin k → ℝ} (hy : y ∈ (Icc 0 1 : Set (Fin k → ℝ))) :
      (1 / 4 : ℝ) ^ (k * k) ≤ compactTilt a c y := by
    have hprod :
        (∏ _ : Fin k, ∏ _ : Fin k, (1 / 4 : ℝ)) ≤ compactTilt a c y := by
      unfold compactTilt
      apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num)
      intro i _
      apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
      intro j _
      have hj : y j ∈ Icc 0 1 := ⟨hy.1 j, hy.2 j⟩
      calc
        (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ _ := mul_le_mul (hfactor _ (ha i) hj) (hfactor _ (hc i) hj)
          (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hfactor _ (ha i) hj))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] using hprod
  have hcont_factor (d : ℝ) (hd : d < 1) (j : Fin k) :
      ContinuousOn (fun y : Fin k → ℝ => reciprocalFactor d (y j)) (Icc 0 1) := by
    apply (continuousOn_const.sub (continuousOn_const.mul (continuous_apply j).continuousOn)).inv₀
    intro y hy
    exact (compactDenominator_pos hd ⟨hy.1 j, hy.2 j⟩).ne'
  have hcont : ContinuousOn (fun y => f y * compactTilt a c y) (Icc 0 1) := by
    apply (differences_continuous.pow 2).continuousOn.mul
    exact continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ =>
      (hcont_factor _ (ha i).2 j).mul (hcont_factor _ (hc i).2 j)
  have hcompact : IsCompact (Icc (0 : Fin k → ℝ) 1) := isCompact_Icc
  have hint : IntegrableOn (fun y => f y * compactTilt a c y) (orderedChamber 1) :=
    (hcont.integrableOn_compact hcompact).mono_set chamber_subset_cube
  have hbase : IntegrableOn f (orderedChamber 1) :=
    ((differences_continuous.pow 2).continuousOn.integrableOn_compact hcompact).mono_set chamber_subset_cube
  unfold compactNormalizer
  simp only [compactTilt, reciprocalFactor, zero_mul, sub_zero, inv_one, mul_one, Finset.prod_const_one]
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hbase.const_mul _) hint (orderedChamber_open (k := k) 1).measurableSet
  intro y hy
  rw [mul_comm ((1 / 4 : ℝ) ^ (k * k))]
  exact mul_le_mul_of_nonneg_left (htilt (chamber_subset_cube hy)) (sq_nonneg _)

/-- A positive coefficient, uniform on the signed interval, gives a separated
lower bound by the two outer Vandermondes. -/
theorem continuedCauchyCompound_vandermonde_lower {N m : ℝ} (hk : 0 < k)
    (hN : 0 < N) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Icc (-N) N, ∀ U ∈ orderedChamber (k := k) m,
      ∀ X ∈ orderedChamber (k := k) m,
        c * (orderedDifferences U * orderedDifferences X) ≤ continuedCauchyCompound N b U X := by
  let M := N + m
  let Z := compactNormalizer (fun _ => 0 : Fin k → ℝ) (fun _ => 0)
  have hM : 0 < M := add_pos hN hm
  have hZ : 0 < Z := compactNormalizer_pos _ _ (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  refine ⟨(M⁻¹) ^ (k * k) * ((1 / 4 : ℝ) ^ (k * k) * Z), by positivity, ?_⟩
  intro b hb U hU X hX
  let a (i : Fin k) := (m + b - U i) / M
  let c (i : Fin k) := (m - b - X i) / M
  have ha (i : Fin k) : a i ∈ Ioo (-1) 1 := by
    refine ⟨(lt_div_iff₀ hM).2 ?_, (div_lt_one hM).2 ?_⟩ <;>
      dsimp [M] <;> linarith [hb.1, hb.2, (hU.2 i).1, (hU.2 i).2]
  have hc (i : Fin k) : c i ∈ Ioo (-1) 1 := by
    refine ⟨(lt_div_iff₀ hM).2 ?_, (div_lt_one hM).2 ?_⟩ <;>
      dsimp [M] <;> linarith [hb.1, hb.2, (hX.2 i).1, (hX.2 i).2]
  have heq := (continuedCauchyCompound_eq_compact hk N m b hN hm hb U X hU hX).1
  rw [heq]
  have hUV : 0 ≤ (M⁻¹) ^ (k * k) * orderedDifferences U * orderedDifferences X :=
    mul_nonneg (mul_nonneg (by positivity) (differences_pos hU.1).le) (differences_pos hX.1).le
  calc
    _ = (M⁻¹) ^ (k * k) * orderedDifferences U * orderedDifferences X *
          ((1 / 4 : ℝ) ^ (k * k) * Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalizer_lower ha hc) hUV

end

end D5.S3.Analytic.Fourier.CauchyCompoundBounds
