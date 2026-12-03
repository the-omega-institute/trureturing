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

private def residualOf (B : Finset ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - (Lagrange.interpolate B id f).eval x) / (Lagrange.nodal B id).eval x

private theorem eval_interpolate_sum (B : Finset ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (Lagrange.interpolate B id f).eval x =
      ∑ b ∈ B, f b * (Lagrange.basis B id b).eval x := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]

private theorem resolvent_residual (B : Finset ℝ) {s x : ℝ}
    (hs : s ∉ B) (hx : x ∉ B) (hsx : s ≠ x) :
    residualOf B (fun y => (s - y)⁻¹) x =
      ((Lagrange.nodal B id).eval s)⁻¹ * (s - x)⁻¹ := by
  classical
  let P := Lagrange.interpolate B id (fun y : ℝ => (s - y)⁻¹)
  let Q := Lagrange.nodal B id
  have hQs : Q.eval s ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun b hb heq => hs (heq ▸ hb))
  have hQx : Q.eval x ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun b hb heq => hx (heq ▸ hb))
  let R : ℝ[X] := (C s - X) * P + C (Q.eval s)⁻¹ * Q - 1
  have hdegP : ((C s - X) * P).degree ≤ (B.card : WithBot ℕ) := by
    by_cases he : B = ∅
    · simp [P, he]
    have hB : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have h1 : (C s - X).degree ≤ (1 : WithBot ℕ) :=
      (degree_sub_le_of_le (degree_C_le (a := s)) degree_X_le).trans (by simp)
    have hP := Lagrange.degree_interpolate_le (fun y : ℝ => (s-y)⁻¹)
      (s := B) Function.injective_id.injOn
    calc
      _ ≤ (1 : WithBot ℕ) + ((B.card - 1 : ℕ) : WithBot ℕ) :=
        (degree_mul_le _ _).trans (add_le_add h1 hP)
      _ = _ := by exact_mod_cast (show 1 + (B.card - 1) = B.card by omega)
  have hdegQ : (C (Q.eval s)⁻¹ * Q).degree ≤ (B.card : WithBot ℕ) := by
    apply degree_le_of_natDegree_le
    exact (natDegree_C_mul_le _ _).trans (le_of_eq Lagrange.natDegree_nodal)
  have hdeg : R.degree ≤ (B.card : WithBot ℕ) := by
    have hOne : (1 : ℝ[X]).degree ≤ (B.card : WithBot ℕ) :=
      degree_one_le.trans (by exact_mod_cast Nat.zero_le B.card)
    have h := degree_sub_le_of_le (degree_add_le_of_degree_le hdegP hdegQ) hOne
    simpa only [max_self] using h
  have hz : R = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (insert s B)
    · rw [Finset.card_insert_of_notMem hs]
      exact hdeg.trans_lt (by exact_mod_cast Nat.lt_succ_self B.card)
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp [R, hQs]
      have hP : P.eval y = (s-y)⁻¹ :=
        Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hy
      have hQ : Q.eval y = 0 := Lagrange.eval_nodal_at_node (v := id) hy
      have hne : s-y ≠ 0 := sub_ne_zero.mpr (show s ≠ y from fun e => hs (e ▸ hy))
      simp [R, hP, hQ, hne]
  have he := congrArg (Polynomial.eval x) hz
  simp only [R, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one, eval_zero] at he
  change ((s-x)⁻¹ - P.eval x) / Q.eval x = (Q.eval s)⁻¹ * (s-x)⁻¹
  field_simp [hQs, hQx, sub_ne_zero.mpr hsx] at he ⊢
  nlinarith [congrArg (fun a : ℝ => -a) he]

private theorem residualOf_smul (B : Finset ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    residualOf B (fun y => c * f y) x = c * residualOf B f x := by
  simp only [residualOf, eval_interpolate_sum, mul_assoc, ← Finset.mul_sum, ← mul_sub, mul_div_assoc]

private theorem residualOf_sub (B : Finset ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    residualOf B (fun y => f y - g y) x = residualOf B f x - residualOf B g x := by
  simp only [residualOf, eval_interpolate_sum, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem integrable_kernel_zero {b : ℝ} (hb : b ≤ 1) :
    Integrable (kernel 0 b) (volume.restrict (Ioi 0)) := by
  refine integrable_inv_one_add_sq.integrableOn.mono'
    ((show Measurable (kernel 0 b) by unfold kernel; fun_prop).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact endpoint_bound hb (mem_Ioi.mp hu)

private theorem residualOf_integral (B : Finset ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ)
    (hf : Integrable (f x) (volume.restrict (Ioi 0)))
    (hB : ∀ b ∈ B, Integrable (f b) (volume.restrict (Ioi 0))) :
    residualOf B (fun y => ∫ u in Ioi (0 : ℝ), f y u) x =
      ∫ u in Ioi (0 : ℝ), residualOf B (fun y => f y u) x := by
  simp only [residualOf, eval_interpolate_sum, div_eq_mul_inv]
  let term (b u : ℝ) := f b u * (Lagrange.basis B id b).eval x
  have hterm (b : ℝ) (hb : b ∈ B) : Integrable (term b) (volume.restrict (Ioi 0)) :=
    (hB b hb).mul_const _
  have hsum : Integrable (fun u => ∑ b ∈ B, term b u) (volume.restrict (Ioi 0)) :=
    integrable_finsetSum B hterm
  rw [integral_mul_const, integral_sub hf hsum, integral_finsetSum B hterm]
  unfold term
  simp_rw [integral_mul_const]

private theorem residualOf_kernel_zero (B : Finset ℝ)
    (hB : ∀ b ∈ B, b ≤ 1) {x : ℝ} (hx : x < 1) (hxB : x ∉ B) {u : ℝ} (hu : 0 < u) :
    residualOf B (fun y => kernel 0 y u) x = blockKernel B 0 x u := by
  let s := 1 + u ^ 2
  have hs : 1 < s := by dsimp [s]; nlinarith [sq_pos_of_pos hu]
  have hsn : s ∉ B := fun h => hs.not_ge (hB s h)
  have hsx : s ≠ x := ((hx.trans hs).ne).symm
  simp only [kernel, zero_add, pow_one]
  change residualOf B (fun y => u ^ 2 / (1 + u ^ 2) ^ 2 * (s - y)⁻¹) x = _
  rw [residualOf_smul, resolvent_residual B hsn hxB hsx]
  simp only [Lagrange.eval_nodal, id_eq, Finset.prod_inv_distrib, blockKernel, blockWeight,
    zero_add, pow_one, s, mul_assoc]

private theorem residualOf_rootSq (B : Finset ℝ) (hB : ∀ b ∈ B, b ∈ Ioc 0 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) (hxB : x ∉ B) :
    residualOf B (fun y => ((1 + Real.sqrt (1-y))⁻¹)^2) x =
      (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), blockKernel B 0 x u := by
  let K (y : ℝ) := ((1 + Real.sqrt (1-y))⁻¹)^2
  let F (y : ℝ) := ∫ u in Ioi (0 : ℝ), kernel 0 y u
  have hInt :
      residualOf B F x = ∫ u in Ioi (0 : ℝ), blockKernel B 0 x u := by
    unfold F
    rw [residualOf_integral B (fun y u => kernel 0 y u) x (integrable_kernel_zero hx.2.le)
      (fun b hb => integrable_kernel_zero (hB b hb).2)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact residualOf_kernel_zero B (fun b hb => (hB b hb).2) hx.2 hxB (mem_Ioi.mp hu)
  change residualOf B K x = _
  rw [← hInt, ← residualOf_smul]
  have hval : ∀ y ∈ Ioc (0 : ℝ) 1, K y = (4 / Real.pi) * F y :=
    fun y hy => inverse_root_sq_integral_closed hy
  unfold residualOf
  have hP : Lagrange.interpolate B id K =
      Lagrange.interpolate B id (fun y => (4 / Real.pi) * F y) :=
    Lagrange.interpolate_eq_of_values_eq_on K (fun y => (4 / Real.pi) * F y)
      (fun b hb => hval b (hB b hb))
  rw [hval x ⟨hx.1, hx.2.le⟩, hP]

private theorem nodal_derivative_zero (B : Finset ℝ) (hB : ∀ b ∈ B, 0 < b) :
    (Lagrange.nodal B id).derivative.eval 0 =
      -(Lagrange.nodal B id).eval 0 * ∑ b ∈ B, b⁻¹ := by
  classical
  rw [Lagrange.derivative_nodal, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Lagrange.nodal_eq_mul_nodal_erase (v := id) hb, eval_mul, eval_sub, eval_X, eval_C, id_eq]
  field_simp [(hB b hb).ne']
  ring

private theorem residualOf_inv (B : Finset ℝ) (hB : ∀ b ∈ B, 0 < b)
    {x : ℝ} (hx : 0 < x) (hxB : x ∉ B) :
    residualOf B (fun y => y⁻¹) x = ((Lagrange.nodal B id).eval 0)⁻¹ * x⁻¹ := by
  have he : (fun y : ℝ => y⁻¹) = fun y => -1 * (0-y)⁻¹ := by
    funext y
    simp
  rw [he, residualOf_smul, resolvent_residual B (fun h => (hB 0 h).false) hxB hx.ne]
  simp

private theorem hasDerivAt_resolvent_zero {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun s : ℝ => (s-y)⁻¹) (-(y⁻¹)^2) 0 := by
  have hlin : HasDerivAt (fun s : ℝ => s-y) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).sub_const y
  have h := hlin.inv (sub_ne_zero.mpr hy.symm)
  simpa only [Pi.inv_def, zero_sub, neg_div, one_div, neg_sq, inv_pow] using h

private theorem residualOf_invSq (B : Finset ℝ) (hB : ∀ b ∈ B, 0 < b)
    {x : ℝ} (hx : 0 < x) (hxB : x ∉ B) :
    residualOf B (fun y => (y⁻¹)^2) x = ((Lagrange.nodal B id).eval 0)⁻¹ *
      ((x⁻¹)^2 + (∑ b ∈ B, b⁻¹) * x⁻¹) := by
  let Q := Lagrange.nodal B id
  have hQ : Q.eval 0 ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun b hb => (hB b hb).ne)
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ b ∈ B, s < b :=
    (eventually_all_finset B).2 (fun b hb => Iio_mem_nhds (hB b hb))
  have heq : (fun s => residualOf B (fun y => (s-y)⁻¹) x) =ᶠ[𝓝 (0 : ℝ)]
      fun s => (Q.eval s)⁻¹ * (s-x)⁻¹ := by
    filter_upwards [hnear, Iio_mem_nhds hx] with s hs hsx
    exact resolvent_residual B (fun h => (hs s h).false) hxB (mem_Iio.mp hsx).ne
  have hS : HasDerivAt (fun s : ℝ =>
      ∑ b ∈ B, (s-b)⁻¹ * (Lagrange.basis B id b).eval x)
      (∑ b ∈ B, (-(b⁻¹)^2) * (Lagrange.basis B id b).eval x) 0 :=
    HasDerivAt.fun_sum (fun b hb => (hasDerivAt_resolvent_zero (hB b hb).ne').mul_const _)
  have hL : HasDerivAt (fun s => residualOf B (fun y => (s-y)⁻¹) x)
      (-residualOf B (fun y => (y⁻¹)^2) x) 0 := by
    have h := ((hasDerivAt_resolvent_zero hx.ne').sub hS).div_const (Q.eval x)
    convert h using 1
    · ext s
      simp only [residualOf, eval_interpolate_sum, Q, Pi.sub_apply]
    · simp only [residualOf, eval_interpolate_sum]
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      ring
  have hR : HasDerivAt (fun s => (Q.eval s)⁻¹ * (s-x)⁻¹)
      (-Q.derivative.eval 0 / (Q.eval 0)^2 * (0-x)⁻¹ + (Q.eval 0)⁻¹ * (-(x⁻¹)^2)) 0 := by
    simpa only [Pi.mul_def, Pi.inv_def] using
      ((Q.hasDerivAt (0 : ℝ)).inv hQ).mul (hasDerivAt_resolvent_zero hx.ne')
  have hD := hL.deriv
  rw [heq.deriv_eq, hR.deriv] at hD
  have hQ' : Q.derivative.eval 0 = -(Q.eval 0) * ∑ b ∈ B, b⁻¹ :=
    nodal_derivative_zero B hB
  change _ = (Q.eval 0)⁻¹ * _
  calc
    _ = -(-Q.derivative.eval 0 / (Q.eval 0)^2 * (0-x)⁻¹ + (Q.eval 0)⁻¹ * (-(x⁻¹)^2)) :=
      (neg_eq_iff_eq_neg.mpr hD).symm
    _ = _ := by
      rw [hQ', zero_sub, inv_neg]
      field_simp [hQ]
      ring

open NymanPrescribedUpperBlock (residual_smooth)

private def polePart (B : Finset ℝ) (x : ℝ) : ℝ :=
  ((Lagrange.nodal B id).eval 0)⁻¹ *
    (4 * (x⁻¹)^2 + (4 * (∑ b ∈ B, b⁻¹) - 2) * x⁻¹)

private def integralPart (B : Finset ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), blockKernel B n x u

private theorem residual_split (B : Finset ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hB : ∀ b ∈ B, x < b ∧ b ≤ 1) :
    NymanPrescribedUpperBlock.residual B x = polePart B x - integralPart B 0 x := by
  have hP (b : ℝ) (hb : b ∈ B) : 0 < b := hx.1.trans (hB b hb).1
  have hxB : x ∉ B := fun h => (hB x h).1.false
  change residualOf B PositiveMultiplicitySamples.kernel x = _
  unfold PositiveMultiplicitySamples.kernel
  rw [residualOf_sub, residualOf_sub, residualOf_smul, residualOf_smul,
    residualOf_invSq B hP hx.1 hxB, residualOf_inv B hP hx.1 hxB,
    NymanOddGridAsymptotic.term_zero_two,
    residualOf_rootSq B (fun b hb => ⟨hP b hb, (hB b hb).2⟩) hx hxB]
  unfold polePart integralPart
  ring

private theorem derivative_of_polePart (B : Finset ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    iteratedDeriv n (polePart B) x =
      ((Lagrange.nodal B id).eval 0)⁻¹ * (-1 : ℝ)^n *
        ((n.factorial : ℝ) * (x⁻¹)^(n+1) *
          (4 * (((n : ℝ) + 1) * x⁻¹ + ∑ b ∈ B, b⁻¹) - 2)) := by
  let S : ℝ := ∑ b ∈ B, b⁻¹
  have hP : polePart B = fun y => ((Lagrange.nodal B id).eval 0)⁻¹ *
      (PositiveMultiplicitySamples.kernel y + PositiveMultiplicitySamples.term 0 2 y +
        (4*S) * y⁻¹) := by
    funext y
    unfold polePart PositiveMultiplicitySamples.kernel
    dsimp [S]
    ring
  have hInv : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => y⁻¹) x :=
    contDiffAt_id.inv hx.1.ne'
  have hs : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => Real.sqrt (1-y)) x :=
    (contDiffAt_const.sub contDiffAt_id).sqrt (sub_ne_zero.mpr hx.2.ne')
  have hTerm : ContDiffAt ℝ (n : WithTop ℕ∞) (PositiveMultiplicitySamples.term 0 2) x := by
    rw [NymanOddGridAsymptotic.term_zero_two]
    exact ((contDiffAt_const.add hs).inv (by positivity)).pow 2
  have hH : ContDiffAt ℝ (n : WithTop ℕ∞) PositiveMultiplicitySamples.kernel x :=
    PositiveMultiplicitySamples.contDiffAt_kernel hx
  have hInv' : iteratedDeriv n (fun y : ℝ => y⁻¹) x =
      (-1 : ℝ)^n * n.factorial * x^(-1-(n : ℤ)) := by
    simpa only [iteratedDerivWithin_univ, one_div, one_mul] using
      (iteratedDerivWithin_one_div (𝕜 := ℝ) n isOpen_univ) (mem_univ x)
  rw [hP, iteratedDeriv_const_mul_field, iteratedDeriv_fun_add (hH.add hTerm)
      (contDiffAt_const.mul hInv), iteratedDeriv_fun_add hH hTerm,
    iteratedDeriv_const_mul_field, PositiveMultiplicitySamples.iteratedDeriv_kernel n hx, hInv',
    show (-1-(n : ℤ)) = -((n+1 : ℕ) : ℤ) by push_cast; omega,
    show (-2-(n : ℤ)) = -((n+2 : ℕ) : ℤ) by push_cast; omega,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  simp only [← inv_pow]
  rw [show n+2 = (n+1)+1 by omega, pow_succ (x⁻¹) (n+1)]
  have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.1.ne'
  dsimp [S]
  linear_combination -2 * ((Lagrange.nodal B id).eval 0)⁻¹ * (-1:ℝ)^n *
    (n.factorial : ℝ) * (x⁻¹)^(n+1) * hinv

private def poleProduct (B : Finset ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∏ b ∈ B, b⁻¹) * (x⁻¹)^(n+1)

private def poleFactor (B : Finset ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  4 * (((n : ℝ) + 1) * x⁻¹ + ∑ b ∈ B, b⁻¹) - 2

private theorem even_residual_derivative (B : Finset ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hB : ∀ b ∈ B, x < b ∧ b ≤ 1) (heven : Even (B.card + n)) :
    iteratedDeriv n (NymanPrescribedUpperBlock.residual B) x =
      (n.factorial : ℝ) * (poleProduct B n x * poleFactor B n x - integralPart B n x) := by
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0 : ℝ) 1 ∧ ∀ b ∈ B, y < b ∧ b ≤ 1 := by
    have hIoo : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
    refine hIoo.and ((eventually_all_finset B).2 (fun b hb => ?_))
    have hbNear : ∀ᶠ y in 𝓝 x, y < b := Iio_mem_nhds (hB b hb).1
    exact hbNear.mono (fun _ hy => ⟨hy, (hB b hb).2⟩)
  have heq : NymanPrescribedUpperBlock.residual B =ᶠ[𝓝 x] fun y => polePart B y - integralPart B 0 y := by
    filter_upwards [hnear] with y hy using residual_split B hy.1 hy.2
  have hInv : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => y⁻¹) x :=
    contDiffAt_id.inv hx.1.ne'
  have hP : ContDiffAt ℝ (n : WithTop ℕ∞) (polePart B) x :=
    contDiffAt_const.mul ((contDiffAt_const.mul (hInv.pow 2)).add (contDiffAt_const.mul hInv))
  have hR : ContDiffAt ℝ (n : WithTop ℕ∞) (NymanPrescribedUpperBlock.residual B) x :=
    residual_smooth (fun b hb => (hB b hb).1) hx le_rfl
  have heq' : integralPart B 0 =ᶠ[𝓝 x] fun y => polePart B y - NymanPrescribedUpperBlock.residual B y := by
    filter_upwards [heq] with y hy
    change NymanPrescribedUpperBlock.residual B y = polePart B y - integralPart B 0 y at hy
    linarith
  have hI := (hP.sub hR).congr_of_eventuallyEq heq'
  have hD : iteratedDeriv n (integralPart B 0) x = (n.factorial : ℝ) * integralPart B n x := by
    unfold integralPart
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_blockKernel_integral B
      (fun b hb => (hB b hb).2) n hx.2]
    ring
  have hQ : ((Lagrange.nodal B id).eval 0)⁻¹ =
      (-1 : ℝ)^B.card * ∏ b ∈ B, b⁻¹ := by
    simp only [Lagrange.eval_nodal, id_eq, zero_sub]
    rw [← Finset.prod_inv_distrib]
    simp only [inv_neg]
    have hprod : (∏ b ∈ B, -b⁻¹) = ∏ b ∈ B, (-1 : ℝ) * b⁻¹ :=
      Finset.prod_congr rfl (fun b _ => (neg_one_mul _).symm)
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_fun_sub hP hI, hD, derivative_of_polePart B n hx,
    hQ, mul_right_comm ((-1 : ℝ)^B.card), ← pow_add, heven.neg_one_pow, one_mul]
  unfold poleProduct poleFactor
  ring

private theorem integral_order_increment (B : Finset ℝ) (hB : ∀ b ∈ B, b ≤ 1)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 (1 / 2 : ℝ)) :
    integralPart B (n+2) x ≤ (x⁻¹)^2 * integralPart B n x := by
  have hx1 : x < 1 := hx.2.trans_lt (by norm_num)
  have hMono : (∫ u in Ioi (0 : ℝ), blockKernel B (n+2) x u) ≤
      ∫ u in Ioi (0 : ℝ), (x⁻¹)^2 * blockKernel B n x u := by
    refine integral_mono_ae (integrable_blockKernel B hB (n+2) hx1)
      ((integrable_blockKernel B hB n hx1).const_mul _) ?_
    apply Eventually.of_forall
    intro u
    have hgap : x ≤ 1 + u ^ 2 - x := by linarith [hx.2, sq_nonneg u]
    have hpos : 0 < 1 + u ^ 2 - x := hx.1.trans_le hgap
    have hInv := inv_anti₀ hx.1 hgap
    have hSq := pow_le_pow_left₀ (inv_nonneg.2 hpos.le) hInv 2
    have hK : blockKernel B (n+2) x u =
        blockKernel B n x u * ((1 + u^2-x)⁻¹)^2 := by
      unfold blockKernel
      rw [show n+2+1 = n+1+2 by omega, pow_add, mul_assoc]
    change blockKernel B (n+2) x u ≤ (x⁻¹)^2 * blockKernel B n x u
    rw [hK, mul_comm ((x⁻¹)^2)]
    exact mul_le_mul_of_nonneg_left hSq
      (mul_nonneg (blockWeight_nonneg B hB u) (by positivity))
  rw [integral_const_mul] at hMono
  unfold integralPart
  rw [mul_left_comm ((x⁻¹)^2)]
  exact mul_le_mul_of_nonneg_left hMono (by positivity)

/-- At a fixed-block threshold through one half, the residual derivative two orders
above the threshold is positive, including when the upper block contains depth one. -/
theorem early_threshold_derivative_pos (B : Finset ℝ) (k : ℕ) {z : ℝ}
    (hz : z ∈ Ioc 0 (1/2 : ℝ)) (hB : ∀ b ∈ B, z < b ∧ b ≤ 1)
    (heven : Even (B.card + k)) :
    let D := fun j x => iteratedDeriv j (NymanPrescribedUpperBlock.residual B) x
    D k z = 0 → 0 < D (k+2) z := by
  dsimp only
  intro hzero
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.trans_lt (by norm_num)⟩
  have heven' : Even (B.card + (k+2)) := by
    rw [← Nat.add_assoc]
    exact heven.add ⟨1, rfl⟩
  have hP : 0 < poleProduct B k z :=
    mul_pos (Finset.prod_pos fun b hb => inv_pos.mpr (hz.1.trans (hB b hb).1))
      (pow_pos (inv_pos.mpr hz.1) _)
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  rw [even_residual_derivative B k hz' hB heven] at hzero
  have hEq : poleProduct B k z * poleFactor B k z = integralPart B k z := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hfac.ne')
  have hR : poleProduct B (k+2) z * poleFactor B (k+2) z =
      (z⁻¹)^2 * (poleProduct B k z * poleFactor B k z) +
        (z⁻¹)^2 * poleProduct B k z * (8 * z⁻¹) := by
    unfold poleProduct poleFactor
    rw [show k+2+1 = k+1+2 by omega, pow_add]
    push_cast
    ring
  have hI := integral_order_increment B (fun b hb => (hB b hb).2) k hz
  rw [even_residual_derivative B (k+2) hz' hB heven', hR, hEq]
  refine mul_pos (by positivity) ?_
  have hzinv : 0 < z⁻¹ := inv_pos.mpr hz.1
  have hpos : 0 < (z⁻¹)^2 * poleProduct B k z * (8 * z⁻¹) := by positivity
  linarith

private def endpointBlock (e : ℝ) : Finset ℝ := {1, 1-e^2}

private theorem endpoint_block_nodes {e x : ℝ} (he : 0 < e) (he' : e ≤ 1/2)
    (hx : x ≤ 1/2) : ∀ b ∈ endpointBlock e, x < b ∧ b ≤ 1 := by
  have hs := pow_le_pow_left₀ he.le he' 2
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · constructor <;> linarith
  · have hb' : b = 1-e^2 := Finset.mem_singleton.mp hb
    rw [hb']
    constructor <;> nlinarith [sq_nonneg e]

private theorem endpoint_block_card {e : ℝ} (he : 0 < e) :
    (endpointBlock e).card = 2 := by
  unfold endpointBlock
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]
  nlinarith [sq_pos_of_pos he]

private theorem endpoint_block_kernel {e x u : ℝ} (he : 0 < e) (hu : 0 < u) :
    blockKernel (endpointBlock e) 2 x u =
      ((1+u^2)^2)⁻¹ * (u^2+e^2)⁻¹ * ((1+u^2-x)⁻¹)^3 := by
  have hne : (1 : ℝ) ∉ ({1-e^2} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    nlinarith [sq_pos_of_pos he]
  unfold blockKernel blockWeight endpointBlock
  rw [Finset.prod_insert hne, Finset.prod_singleton]
  rw [show 1+u^2-1 = u^2 by ring, show 1+u^2-(1-e^2) = u^2+e^2 by ring]
  field_simp [hu.ne']
  simp only [one_div, inv_pow]

private theorem endpoint_integral_lower {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    (4*e)⁻¹ ≤ integralPart (endpointBlock e) 2 (1/2) := by
  let W := blockKernel (endpointBlock e) 2 (1/2)
  have hB (b : ℝ) (hb : b ∈ endpointBlock e) : b ≤ 1 :=
    (endpoint_block_nodes he he' (x := (1/2 : ℝ)) le_rfl b hb).2
  have hInt : IntegrableOn W (Ioi 0) :=
    integrable_blockKernel _ hB 2 (by norm_num)
  have hSmall : Ioo (0 : ℝ) e ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hconst : IntegrableOn (fun _ : ℝ => (4*e^2)⁻¹) (Ioo 0 e) :=
    integrableOn_const (by rw [Real.volume_Ioo]; simp)
  have hIntLow : (∫ u in Ioo (0 : ℝ) e, (4*e^2)⁻¹) ≤ ∫ u in Ioo (0 : ℝ) e, W u := by
    refine integral_mono_ae hconst (hInt.mono_set hSmall) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu2 := pow_le_pow_left₀ hu.1.le hu.2.le 2
    have he2 := pow_le_pow_left₀ he.le he' 2
    have hA : (1+u^2)^2 ≤ 2 := by
      calc
        _ ≤ ((5/4 : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
        _ ≤ _ := by norm_num
    have hC : 0 < 1+u^2-(1/2 : ℝ) := by linarith [sq_nonneg u]
    have hC' : (1+u^2-(1/2 : ℝ))^3 ≤ 1 := by
      exact (pow_le_pow_left₀ hC.le (show 1+u^2-(1/2 : ℝ) ≤ 1 by nlinarith) 3).trans_eq (by norm_num)
    have hprod : (1+u^2)^2 * (u^2+e^2) * (1+u^2-(1/2 : ℝ))^3 ≤ 4*e^2 := by
      calc
        _ ≤ 2 * (2*e^2) * 1 := mul_le_mul
          (mul_le_mul hA (by linarith) (by positivity) (by norm_num))
          hC' (by positivity) (by positivity)
        _ = _ := by ring
    change (4*e^2)⁻¹ ≤ blockKernel (endpointBlock e) 2 (1/2) u
    rw [endpoint_block_kernel he hu.1]
    simp only [inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) hprod
  have hPos : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ W u := by
    apply Eventually.of_forall
    intro u
    change 0 ≤ blockWeight (endpointBlock e) u * (1+u^2-(1/2 : ℝ))⁻¹ ^ (2+1)
    exact mul_nonneg (blockWeight_nonneg _ hB u)
      (pow_nonneg (inv_nonneg.mpr (by nlinarith [sq_nonneg u])) _)
  have hIntBig := hIntLow.trans
    (setIntegral_mono_set hInt hPos (Eventually.of_forall fun u hu => hSmall hu))
  have hval : (∫ u in Ioo (0 : ℝ) e, (4*e^2)⁻¹) = (4*e)⁻¹ := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal he.le,
      smul_eq_mul]
    field_simp [he.ne']
  rw [hval] at hIntBig
  unfold integralPart
  change (4*e)⁻¹ ≤ (4/Real.pi) * ∫ u in Ioi (0 : ℝ), W u
  have hpi : 1 ≤ (4/Real.pi : ℝ) :=
    (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
  have hIntNonneg := (inv_nonneg.mpr (by positivity : 0 ≤ 4*e)).trans hIntBig
  exact hIntBig.trans (le_mul_of_one_le_left hIntNonneg hpi)

private theorem endpoint_integral_upper {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    integralPart (endpointBlock e) 2 e ≤ 16*(e⁻¹)^2 := by
  have hB (b : ℝ) (hb : b ∈ endpointBlock e) : b ≤ 1 :=
    (endpoint_block_nodes he he' he' b hb).2
  have hInt := integrable_blockKernel (endpointBlock e) hB 2 (he'.trans_lt (by norm_num))
  let C : ℝ := 8*(e⁻¹)^2
  have hBound : (∫ u in Ioi (0 : ℝ), blockKernel (endpointBlock e) 2 e u) ≤
      ∫ u in Ioi (0 : ℝ), C * (1+u^2)⁻¹ := by
    refine integral_mono_ae hInt (integrable_inv_one_add_sq.const_mul C).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hBase : 0 < 1+u^2 := by positivity
    have hA : ((1+u^2)^2)⁻¹ ≤ (1+u^2)⁻¹ := by
      apply inv_anti₀ hBase
      nlinarith only [sq_nonneg u, sq_nonneg (u^2)]
    have hB' : (u^2+e^2)⁻¹ ≤ (e⁻¹)^2 := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos he) (by linarith [sq_nonneg u])
    have hDen : (1/2 : ℝ) ≤ 1+u^2-e := by linarith [he', sq_nonneg u]
    have hDenPos : 0 < 1+u^2-e := (by norm_num : (0 : ℝ) < 1/2).trans_le hDen
    have hC : ((1+u^2-e)⁻¹)^3 ≤ 8 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) hDen
      have := pow_le_pow_left₀ (inv_nonneg.mpr hDenPos.le) h 3
      norm_num at this
      simpa only [inv_pow] using this
    change blockKernel (endpointBlock e) 2 e u ≤ C*(1+u^2)⁻¹
    rw [endpoint_block_kernel he hu]
    calc
      _ ≤ (1+u^2)⁻¹*(e⁻¹)^2*8 := mul_le_mul (mul_le_mul hA hB' (by positivity)
        (by positivity)) hC
        (pow_nonneg (inv_nonneg.mpr hDenPos.le) 3)
        (mul_nonneg (inv_nonneg.mpr hBase.le) (sq_nonneg _))
      _ = _ := by unfold C; ring
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero] at hBound
  unfold integralPart
  have h := mul_le_mul_of_nonneg_left hBound (by positivity : 0 ≤ 4/Real.pi)
  convert h using 1
  unfold C
  field_simp [Real.pi_ne_zero]
  ring

private theorem endpoint_pole_data {e : ℝ} (he : 0 < e) (x : ℝ) :
    poleProduct (endpointBlock e) 2 x = (1-e^2)⁻¹ * (x⁻¹)^3 ∧
      poleFactor (endpointBlock e) 2 x = 12*x⁻¹ + 2 + 4*(1-e^2)⁻¹ := by
  have hne : (1 : ℝ) ∉ ({1-e^2} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    nlinarith [sq_pos_of_pos he]
  unfold poleProduct poleFactor endpointBlock
  rw [Finset.prod_insert hne, Finset.sum_insert hne]
  simp only [Finset.prod_singleton, Finset.sum_singleton, inv_one, one_mul]
  norm_num
  ring

/-- A fixed block containing depth one realizes an interior threshold below one half. -/
theorem endpoint_block_has_early_threshold {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2048) :
    let D := fun j z =>
      iteratedDeriv j (NymanPrescribedUpperBlock.residual ({1, 1-e^2} : Finset ℝ)) z
    ∃ z ∈ Ioo e (1/2 : ℝ), D 2 z = 0 := by
  dsimp only
  let B := endpointBlock e
  let d := iteratedDeriv 2 (NymanPrescribedUpperBlock.residual B)
  have heHalf : e < 1/2 := he'.trans_lt (by norm_num)
  have hB (x : ℝ) (hx : x ≤ 1/2) : ∀ b ∈ B, x < b ∧ b ≤ 1 :=
    endpoint_block_nodes he heHalf.le hx
  have hEven : Even (B.card + 2) := by
    dsimp [B]
    rw [endpoint_block_card he]
    exact ⟨2, rfl⟩
  have hB' : 3/4 ≤ 1-e^2 := by
    nlinarith only [pow_le_pow_left₀ he.le heHalf.le 2]
  have hInv : (1-e^2)⁻¹ ≤ 4/3 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3/4) hB'
    norm_num at h
    exact h
  have hInvPos : 0 < (1-e^2)⁻¹ := inv_pos.mpr (lt_of_lt_of_le (by norm_num) hB')
  have hInvLow : 1 ≤ (1-e^2)⁻¹ := by
    simpa only [inv_one] using inv_anti₀ (by linarith : 0 < 1-e^2) (by nlinarith : 1-e^2 ≤ 1)
  have hneg : d (1/2) < 0 := by
    have hpt : (1/2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    unfold d
    rw [even_residual_derivative B 2 hpt (hB _ le_rfl) hEven,
      (endpoint_pole_data he (1/2)).1, (endpoint_pole_data he (1/2)).2]
    have hi := endpoint_integral_lower he heHalf.le
    have h512 : (512 : ℝ) ≤ (4*e)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4*e)).2
      linarith
    have hR : (1-e^2)⁻¹ * ((1/2 : ℝ)⁻¹)^3 *
        (12*(1/2 : ℝ)⁻¹ + 2 + 4*(1-e^2)⁻¹) ≤ (32/3)*(94/3) := by
      apply mul_le_mul
      · norm_num
        linarith
      · norm_num
        linarith
      · positivity
      · norm_num
    norm_num at hR ⊢
    linarith only [hR, hi, h512]
  have hpos : 0 < d e := by
    have hpt : e ∈ Ioo (0 : ℝ) 1 := ⟨he, heHalf.trans (by norm_num)⟩
    unfold d
    rw [even_residual_derivative B 2 hpt (hB _ heHalf.le) hEven,
      (endpoint_pole_data he e).1, (endpoint_pole_data he e).2]
    have hi := endpoint_integral_upper he heHalf.le
    have hE : 0 < e⁻¹ := inv_pos.mpr he
    have hE2 : (2 : ℝ) ≤ e⁻¹ := by
      have h := inv_anti₀ he heHalf.le
      norm_num at h
      exact h
    have hlow : 10*(e⁻¹)^4 ≤ (1-e^2)⁻¹*(e⁻¹)^3*(12*e⁻¹+2+4*(1-e^2)⁻¹) := by
      calc
        _ = (e⁻¹)^3*(10*e⁻¹) := by ring
        _ ≤ _ := mul_le_mul
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hInvLow (by positivity : 0 ≤ (e⁻¹)^3))
          (by linarith) (by positivity) (by positivity)
    have hsquare : (4 : ℝ) ≤ (e⁻¹)^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hE2 2
      norm_num at h
      simpa only [inv_pow] using h
    have hUpperPole : 16*(e⁻¹)^2 < 10*(e⁻¹)^4 := by
      calc
        _ < 40*(e⁻¹)^2 := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ ≤ _ := by
          calc
            _ = 10 * ((e⁻¹)^2 * 4) := by ring
            _ ≤ 10 * ((e⁻¹)^2 * (e⁻¹)^2) := by gcongr
            _ = _ := by ring
    exact mul_pos (by positivity) (sub_pos.mpr (hi.trans_lt (hUpperPole.trans_le hlow)))
  have hContinuous : ContinuousOn d (Icc e (1/2 : ℝ)) := by
    intro x hx
    have hpt : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨he.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
    have hs : ContDiffAt ℝ (2 : ℕ) (NymanPrescribedUpperBlock.residual B) x :=
      residual_smooth (fun b hb => (hB (1/2) le_rfl b hb).1) hpt hx.2
    apply ContinuousAt.continuousWithinAt
    unfold d
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.continuous.continuousAt.comp
      (hs.continuousAt_iteratedFDeriv le_rfl)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' heHalf.le hContinuous ⟨hneg.le, hpos.le⟩
  have hzl : e < z := lt_of_le_of_ne hz.1 (fun eq => hpos.ne' (eq ▸ hz0))
  have hzu : z < 1/2 := lt_of_le_of_ne hz.2 (fun eq => hneg.ne (eq ▸ hz0))
  exact ⟨z, ⟨hzl, hzu⟩, hz0⟩

end D5.S3.Analytic.ShiftedXiPoisson.NymanEarlyThresholdSign
