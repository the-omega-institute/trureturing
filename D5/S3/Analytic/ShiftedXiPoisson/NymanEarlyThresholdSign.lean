/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Determine the sign of the quadratic correction at early fixed-block Nyman thresholds. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
import D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set Polynomial
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign

open D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
  (kernel iteratedDeriv_inverse_root_sq)

private theorem endpoint_bound {b u : ℝ} (hb : b ≤ 1) (hu : 0 < u) :
    ‖kernel 0 b u‖ ≤ (1 + u ^ 2)⁻¹ := by
  have hgap : 0 < 1 + u ^ 2 - b := by nlinarith [sq_pos_of_pos hu]
  have hu_le : u ^ 2 ≤ 1 + u ^ 2 - b := by linarith
  have hbase : 0 < 1 + u ^ 2 := by positivity
  have hfirst : u ^ 2 / (1 + u ^ 2 - b) ≤ 1 := (div_le_one hgap).2 hu_le
  have hinv : (1 + u ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ hbase).2 (by linarith [sq_nonneg u])
  rw [kernel, zero_add, pow_one, Real.norm_of_nonneg (by positivity)]
  calc
    _ = (u ^ 2 / (1 + u ^ 2 - b)) * ((1 + u ^ 2)⁻¹)^2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]
      ring
    _ ≤ 1 * ((1 + u ^ 2)⁻¹)^2 := mul_le_mul_of_nonneg_right hfirst (sq_nonneg _)
    _ ≤ (1 + u ^ 2)⁻¹ := by
      rw [one_mul, pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hbase.le)

private theorem inverse_root_sq_integral_closed {b : ℝ} (hb : b ∈ Ioc 0 1) :
    ((1 + Real.sqrt (1-b))⁻¹)^2 = (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), kernel 0 b u := by
  rcases lt_or_eq_of_le hb.2 with hlt | rfl
  · simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      using iteratedDeriv_inverse_root_sq 0 ⟨hb.1, hlt⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[<] (1 : ℝ)) (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun b u => kernel 0 b u) (f := kernel 0 1)
    (fun u => (1 + u ^ 2)⁻¹) ?_ ?_ integrable_inv_one_add_sq.integrableOn ?_
  · have hK : Continuous (fun x : ℝ => ((1 + Real.sqrt (1-x))⁻¹)^2) := by
      have hplus : Continuous (fun x : ℝ => 1 + Real.sqrt (1-x)) := by fun_prop
      exact (hplus.inv₀ (fun _ => by positivity)).pow 2
    have hR : Tendsto (fun x : ℝ => ((1 + Real.sqrt (1-x))⁻¹)^2)
        (𝓝[<] (1 : ℝ)) (𝓝 ((((1 : ℝ) + Real.sqrt (1-1))⁻¹)^2)) :=
      (hK.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have heq :
        (fun x : ℝ => ((1 + Real.sqrt (1-x))⁻¹)^2) =ᶠ[𝓝[<] (1 : ℝ)]
          fun x => (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), kernel 0 x u := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
        using iteratedDeriv_inverse_root_sq 0 hx
    exact tendsto_nhds_unique hR ((hlim.const_mul (4 / Real.pi)).congr' heq.symm)
  · exact Eventually.of_forall fun b => (show Measurable (kernel 0 b) by
      unfold kernel
      fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact endpoint_bound (mem_Iio.mp hb).le (mem_Ioi.mp hu)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hpos : 0 < u := mem_Ioi.mp hu
    have hgap : 1 + u ^ 2 - 1 ≠ 0 := by nlinarith [sq_pos_of_pos hpos]
    have hc : ContinuousAt (fun x : ℝ => 1 + u ^ 2 - x) 1 := by fun_prop
    have hi := hc.inv₀ hgap
    have hucont : ContinuousAt (fun _ : ℝ => u ^ 2 / (1 + u ^ 2) ^ 2) 1 :=
      continuousAt_const
    have hk : ContinuousAt (fun x => kernel 0 x u) 1 := by
      simpa only [kernel, zero_add, pow_one, Pi.mul_def, Pi.inv_def] using hucont.mul hi
    exact hk.tendsto.mono_left nhdsWithin_le_nhds

private def blockWeight (B : Finset ℝ) (u : ℝ) : ℝ :=
  u ^ 2 / (1 + u ^ 2) ^ 2 * ∏ b ∈ B, (1 + u ^ 2 - b)⁻¹

private theorem blockWeight_nonneg (B : Finset ℝ) (hB : ∀ b ∈ B, b ≤ 1) (u : ℝ) :
    0 ≤ blockWeight B u := by
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun b hb => inv_nonneg.mpr ?_)
  linarith [hB b hb, sq_nonneg u]

/-- The factor contributed by depth one cancels the square in the numerator. -/
private theorem blockWeight_bound (B : Finset ℝ) (hB : ∀ b ∈ B, b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → blockWeight B u ≤ C * (1 + u ^ 2)⁻¹ := by
  classical
  let A := B.erase 1
  let C := ∏ b ∈ A, (1 - b)⁻¹
  have hA (b : ℝ) (hb : b ∈ A) : b < 1 :=
    lt_of_le_of_ne (hB b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)
  have hC : 0 < C := Finset.prod_pos fun b hb => inv_pos.mpr (sub_pos.mpr (hA b hb))
  refine ⟨C, hC, ?_⟩
  intro u hu
  have hprod : (∏ b ∈ A, (1 + u ^ 2 - b)⁻¹) ≤ C := by
    unfold C
    refine Finset.prod_le_prod₀ (fun b hb => inv_nonneg.mpr ?_) (fun b hb =>
      inv_anti₀ (sub_pos.mpr (hA b hb)) (by linarith [sq_nonneg u]))
    linarith [hA b hb, sq_nonneg u]
  have hbase : 0 < 1 + u ^ 2 := by positivity
  have hInv : (1 + u ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ hbase).2 (by linarith [sq_nonneg u])
  have hSq : ((1 + u ^ 2)⁻¹)^2 ≤ (1 + u ^ 2)⁻¹ := by
    rw [pow_two]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hInv (inv_nonneg.mpr hbase.le)
  unfold blockWeight
  by_cases h1 : 1 ∈ B
  · rw [← Finset.mul_prod_erase B (fun b => (1 + u ^ 2 - b)⁻¹) h1]
    change u ^ 2 / (1 + u ^ 2) ^ 2 *
          ((1 + u ^ 2 - 1)⁻¹ * ∏ b ∈ A, (1 + u ^ 2 - b)⁻¹) ≤ _
    rw [show 1 + u ^ 2 - 1 = u ^ 2 by ring]
    have hcancel : u ^ 2 / (1 + u ^ 2) ^ 2 * (u ^ 2)⁻¹ =
        ((1 + u ^ 2)⁻¹)^2 := by
      rw [← inv_pow]
      field_simp [hu.ne', hbase.ne']
    rw [← mul_assoc, hcancel]
    calc
      _ ≤ ((1 + u ^ 2)⁻¹)^2 * C := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hSq hC.le
  · have hAB : A = B := Finset.erase_eq_of_notMem h1
    rw [← hAB]
    have hFrac : u ^ 2 / (1 + u ^ 2) ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
      rw [div_le_iff₀ (pow_pos hbase 2),
        show (1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ 2 = 1 + u ^ 2 by field_simp [hbase.ne']]
      linarith
    calc
      _ ≤ u ^ 2 / (1 + u ^ 2) ^ 2 * C := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hFrac hC.le

private def blockKernel (B : Finset ℝ) (n : ℕ) (x u : ℝ) : ℝ :=
  blockWeight B u * (1 + u ^ 2 - x)⁻¹ ^ (n + 1)

private theorem measurable_blockKernel (B : Finset ℝ) (n : ℕ) (x : ℝ) :
    Measurable (blockKernel B n x) := by
  unfold blockKernel blockWeight
  fun_prop

private theorem blockKernel_bound (B : Finset ℝ) (hB : ∀ b ∈ B, b ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {x c : ℝ}, x ≤ c → c < 1 → ∀ u : ℝ, 0 < u →
        ‖blockKernel B n x u‖ ≤ (C * ((1 - c)⁻¹) ^ (n + 1)) * (1 + u ^ 2)⁻¹ := by
  obtain ⟨C, hC, hW⟩ := blockWeight_bound B hB
  refine ⟨C, hC, ?_⟩
  intro n x c hxc hc u hu
  have hgap : 0 < 1 + u ^ 2 - x := by linarith [sq_nonneg u]
  have hInv := inv_anti₀ (sub_pos.mpr hc)
    (show 1 - c ≤ 1 + u ^ 2 - x by linarith [sq_nonneg u])
  rw [blockKernel, Real.norm_of_nonneg
    (mul_nonneg (blockWeight_nonneg B hB u) (by positivity))]
  have h := mul_le_mul (hW u hu) (pow_le_pow_left₀ (by positivity) hInv (n + 1))
    (by positivity) (by positivity)
  simpa only [mul_right_comm] using h

private theorem integrable_blockKernel (B : Finset ℝ) (hB : ∀ b ∈ B, b ≤ 1)
    (n : ℕ) {x : ℝ} (hx : x < 1) :
    Integrable (blockKernel B n x) (volume.restrict (Ioi 0)) := by
  obtain ⟨C, _, hC⟩ := blockKernel_bound B hB
  refine ((integrable_inv_one_add_sq.const_mul
    (C * ((1 - x)⁻¹) ^ (n + 1))).integrableOn).mono'
    (measurable_blockKernel B n x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hC n le_rfl hx u (mem_Ioi.mp hu)

private theorem hasDerivAt_blockKernel (B : Finset ℝ) (n : ℕ)
    {x : ℝ} (hx : x < 1) (u : ℝ) :
    HasDerivAt (fun y => blockKernel B n y u) ((n + 1 : ℝ) * blockKernel B (n + 1) x u) x := by
  have hp : 0 < 1 + u ^ 2 - x := by linarith [sq_nonneg u]
  have hs : HasDerivAt (fun y : ℝ => 1 + u ^ 2 - y) (-1) x := by
    simpa only [Pi.sub_def, id, zero_sub] using (hasDerivAt_const x (1 + u ^ 2)).sub (hasDerivAt_id x)
  have hinv : HasDerivAt (fun y : ℝ => (1 + u ^ 2 - y)⁻¹)
      ((1 + u ^ 2 - x)⁻¹ ^ 2) x := by
    simpa [Pi.inv_def, one_div, inv_pow] using hs.inv hp.ne'
  convert (hinv.fun_pow (n + 1)).const_mul (blockWeight B u) using 1
  · rfl
  · unfold blockKernel
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [pow_add ((1 + u ^ 2 - x)⁻¹) n 2]
    ring

private theorem hasDerivAt_blockKernel_integral (B : Finset ℝ) (hB : ∀ b ∈ B, b ≤ 1)
    (n : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y => ∫ u in Ioi (0 : ℝ), blockKernel B n y u)
      ((n + 1 : ℝ) * ∫ u in Ioi (0 : ℝ), blockKernel B (n + 1) x u) x := by
  obtain ⟨C, _, hC⟩ := blockKernel_bound B hB
  let c := (1 + x) / 2
  have hxc : x < c := by dsimp [c]; linarith
  have hc : c < 1 := by dsimp [c]; linarith
  let bound (u : ℝ) := ((n + 1 : ℝ) * (C * ((1 - c)⁻¹) ^ (n + 2))) * (1 + u ^ 2)⁻¹
  have hbint : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Iio_mem_nhds hxc) (Eventually.of_forall (fun y =>
      (measurable_blockKernel B n y).aestronglyMeasurable)) (integrable_blockKernel B hB n hx)
    (F' := fun y u => (n + 1 : ℝ) * blockKernel B (n + 1) y u)
    ((measurable_blockKernel B (n + 1) x).const_mul (n + 1 : ℝ)).aestronglyMeasurable
    (bound := bound) ?_ hbint ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro y hy
    have h := hC (n + 1) (mem_Iio.mp hy).le hc u (mem_Ioi.mp hu)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ))]
    simpa only [bound, mul_assoc] using
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n + 1 : ℝ))
  · exact Eventually.of_forall fun u y hy => hasDerivAt_blockKernel B n ((mem_Iio.mp hy).trans hc) u

private theorem iteratedDeriv_blockKernel_integral (B : Finset ℝ) (hB : ∀ b ∈ B, b ≤ 1)
    (n : ℕ) {x : ℝ} (hx : x < 1) :
    iteratedDeriv n (fun y => ∫ u in Ioi (0 : ℝ), blockKernel B 0 y u) x =
      (n.factorial : ℝ) * ∫ u in Ioi (0 : ℝ), blockKernel B n x u := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y => ∫ u in Ioi (0 : ℝ), blockKernel B 0 y u)
        =ᶠ[𝓝 x] fun y => (n.factorial : ℝ) * ∫ u in Ioi (0 : ℝ), blockKernel B n y u := by
      filter_upwards [Iio_mem_nhds hx] with y hy using ih hy
    rw [heq.deriv_eq, ((hasDerivAt_blockKernel_integral B hB n hx).const_mul _).deriv,
      Nat.factorial_succ]
    push_cast
    ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
