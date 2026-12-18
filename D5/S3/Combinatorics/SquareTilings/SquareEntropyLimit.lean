/- GID: D5/S3/Combinatorics/SquareTilings/SquareEntropyLimit
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square entropy limit for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.SquareEntropy

/-! Develop square entropy limit for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

namespace GKWSquareStage

theorem continuous_cube_mul_log : Continuous (fun x : ℝ => x ^ 3 * Real.log x) := by
  convert (continuous_id.pow 2).mul Real.continuous_mul_log using 1
  ext x
  change x ^ 3 * Real.log x = x ^ 2 * (x * Real.log x)
  ring

theorem integral_cube_mul_log :
    (∫ x in (0 : ℝ)..1, x ^ 3 * Real.log x) = -(1 / 16 : ℝ) := by
  let F (x : ℝ) := x ^ 4 * Real.log x / 4 - x ^ 4 / 16
  have hCont : Continuous F := by
    have hTerm : Continuous (fun x : ℝ => x ^ 4 * Real.log x) := by
      convert (continuous_id.pow 3).mul Real.continuous_mul_log using 1
      ext x
      change x ^ 4 * Real.log x = x ^ 3 * (x * Real.log x)
      ring
    exact (hTerm.div_const 4).sub ((continuous_id.pow 4).div_const 16)
  have hDeriv x (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (x ^ 3 * Real.log x) x := by
    have hd := (((hasDerivAt_pow 4 x).mul (Real.hasDerivAt_log hx.1.ne')).div_const 4).sub
      ((hasDerivAt_pow 4 x).div_const 16)
    convert hd using 1
    field_simp [hx.1.ne']
    all_goals ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) hCont.continuousOn hDeriv
    (continuous_cube_mul_log.intervalIntegrable 0 1)
  rw [h]
  norm_num [F, Real.log_one]

theorem uniform_grid_right_endpoint_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, f (((k : ℝ) + 1) / m)) / m)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ) 1) hf.continuousOn
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / 2) (half_pos hε)
  have hSmall := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (eventually_lt_nhds hδ)
  apply eventually_atTop.mp
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with m hSmall hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let pt (k : ℕ) : ℝ := k / (m : ℝ)
  have hStep (k : ℕ) : pt (k + 1) - pt k = 1 / m := by
    simp only [pt, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hPtMono : Monotone pt := fun _ _ hab => div_le_div_of_nonneg_right (by exact_mod_cast hab) hmR.le
  have hEnd : pt m = 1 := div_self hmR.ne'
  have hEach (k : ℕ) (hk : k < m) :
      ‖f (pt (k + 1)) / m - (∫ x in pt k..pt (k + 1), f x)‖ ≤ ε / 2 / m := by
    have hOrder : pt k ≤ pt (k + 1) := hPtMono (Nat.le_succ k)
    have hIntegral :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x => f (pt (k + 1)) - f x) (a := pt k) (b := pt (k + 1))
        (C := ε / 2) (fun x hx => by
          rw [uIoc_of_le hOrder] at hx
          have hUpper : pt (k + 1) ≤ 1 := (hPtMono (by omega : k + 1 ≤ m)).trans_eq hEnd
          have hZero : 0 ≤ pt k := by dsimp [pt]; positivity
          have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hZero.trans hx.1.le, hx.2.trans hUpper⟩
          have hk' : pt (k + 1) ∈ Icc (0 : ℝ) 1 := ⟨hZero.trans hOrder, hUpper⟩
          have hDist : dist (pt (k + 1)) x < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
            linarith [hStep k, hx.1.le, hSmall]
          simpa only [dist_eq_norm] using (hClose (pt (k + 1)) hk' x hx' hDist).le)
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, hStep k, abs_of_nonneg (by positivity)] at hIntegral
    simpa only [one_div, inv_mul_eq_div, mul_comm] using hIntegral
  have hWhole : (∑ k ∈ Finset.range m, ∫ x in pt k..pt (k + 1), f x) =
      ∫ x in (0 : ℝ)..1, f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := pt) (n := m)
      (fun k _ => hf.intervalIntegrable (pt k) (pt (k + 1)))
    rw [show pt 0 = 0 by simp [pt], hEnd] at h
    exact h
  have hSum : ‖(∑ k ∈ Finset.range m, f (pt (k + 1))) / m -
      (∫ x in (0 : ℝ)..1, f x)‖ ≤ ε / 2 := by
    rw [Finset.sum_div, ← hWhole, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ Finset.range m, ‖f (pt (k + 1)) / m - (∫ x in pt k..pt (k + 1), f x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range m, ε / 2 / m :=
        Finset.sum_le_sum fun k hk => hEach k (Finset.mem_range.mp hk)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hmR.ne']
  rw [dist_eq_norm]
  have hUpper := hSum.trans_lt (half_lt_self hε)
  simpa only [pt, Nat.cast_add, Nat.cast_one] using hUpper

noncomputable def squarePrioritySum (m : ℕ) (err : ℝ) : ℝ :=
  ∑ k : Fin m, ((1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ 3) *
    Real.log (err + (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ 12)

theorem mixed_grid_difference {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 0 < y) (hy₁ : y ≤ 1) :
    0 ≤ x ^ 3 * Real.log y - y ^ 3 * Real.log y ∧
      x ^ 3 * Real.log y - y ^ 3 * Real.log y ≤ 3 * (y - x) := by
  have hLog : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.le hy₁)
  have hInv : -Real.log y ≤ y⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at h
    linarith
  have hxy2 : x * y ≤ y ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hxy hy.le
  have hx2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have hCube : y ^ 3 - x ^ 3 ≤ 3 * y ^ 2 * (y - x) := by
    rw [show y ^ 3 - x ^ 3 = (y ^ 2 + x * y + x ^ 2) * (y - x) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy)
  have hAlgebra : x ^ 3 * Real.log y - y ^ 3 * Real.log y =
      (y ^ 3 - x ^ 3) * (-Real.log y) := by ring
  rw [hAlgebra]
  refine ⟨mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 3)) hLog, ?_⟩
  calc
    _ ≤ (3 * y ^ 2 * (y - x)) * (-Real.log y) := mul_le_mul_of_nonneg_right hCube hLog
    _ ≤ (3 * y ^ 2 * (y - x)) * y⁻¹ :=
      mul_le_mul_of_nonneg_left hInv (mul_nonneg (by positivity) (sub_nonneg.mpr hxy))
    _ = 3 * y * (y - x) := by field_simp [hy.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy)

theorem squarePrioritySum_zero_limit :
    Tendsto (fun m : ℕ => squarePrioritySum m 0) atTop (𝓝 (-(3 / 4 : ℝ))) := by
  let right (m : ℕ) : ℝ :=
    (∑ k ∈ Finset.range m, ((((k : ℝ) + 1) / m) ^ 3 * Real.log (((k : ℝ) + 1) / m))) / m
  have hRight := uniform_grid_right_endpoint_limit _ continuous_cube_mul_log
  rw [integral_cube_mul_log] at hRight
  have hLower : Tendsto (fun m => 12 * right m) atTop (𝓝 (-(3 / 4 : ℝ))) := by
    convert hRight.const_mul 12 using 1
    norm_num
  have hErr : Tendsto (fun m : ℕ => 36 / (m : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 36 using 1
    · ext m
      ring
    · ring
  have hUpper : Tendsto (fun m : ℕ => 12 * right m + 36 / m) atTop (𝓝 (-(3 / 4 : ℝ))) := by
    simpa only [add_zero] using hLower.add hErr
  have hBounds (m : ℕ) (hm : 1 ≤ m) :
      12 * right m ≤ squarePrioritySum m 0 ∧ squarePrioritySum m 0 ≤ 12 * right m + 36 / m := by
    have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    let a (k : ℕ) : ℝ := k / (m : ℝ)
    let b (k : ℕ) : ℝ := ((k : ℝ) + 1) / (m : ℝ)
    have hCmp (k : ℕ) (hk : k ∈ Finset.range m) :
        0 ≤ a k ^ 3 * Real.log (b k) - b k ^ 3 * Real.log (b k) ∧
          a k ^ 3 * Real.log (b k) - b k ^ 3 * Real.log (b k) ≤ 3 * (1 / (m : ℝ)) := by
      have hk' := Finset.mem_range.mp hk
      have ha : 0 ≤ a k := by dsimp [a]; positivity
      have hab : a k ≤ b k :=
        div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) hmR.le
      have hb : 0 < b k := by dsimp [b]; positivity
      have hb₁ : b k ≤ 1 := by
        apply (div_le_iff₀ hmR).2
        simp only [one_mul]
        exact_mod_cast (show k + 1 ≤ m by omega)
      have hStep : b k - a k = 1 / (m : ℝ) := by dsimp [a, b]; ring
      simpa only [hStep] using mixed_grid_difference ha hab hb hb₁
    have hEq : squarePrioritySum m 0 =
        (12 : ℝ) * ((∑ k ∈ Finset.range m, a k ^ 3 * Real.log (b k)) / m) := by
      unfold squarePrioritySum
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ => (1 / (m : ℝ) * a k ^ 3) * Real.log (0 + (b k) ^ 12))]
      simp only [zero_add, Real.log_pow, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [a, b]
      ring
    rw [hEq]
    constructor
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ hmR.le
      apply Finset.sum_le_sum
      intro k hk
      linarith [(hCmp k hk).1]
    · have hSum : (∑ k ∈ Finset.range m, a k ^ 3 * Real.log (b k)) ≤
          (∑ k ∈ Finset.range m, b k ^ 3 * Real.log (b k)) + 3 := by
        calc
          _ ≤ ∑ k ∈ Finset.range m, (b k ^ 3 * Real.log (b k) + 3 * (1 / (m : ℝ))) := by
            apply Finset.sum_le_sum
            intro k hk
            linarith [(hCmp k hk).2]
          _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hmR.ne']
      have hn := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSum hmR.le)
        (show (0 : ℝ) ≤ 12 by norm_num)
      convert hn using 1
      dsimp [right, b]
      ring
  exact hLower.squeeze' hUpper ((eventually_ge_atTop 1).mono fun m hm => (hBounds m hm).1)
    ((eventually_ge_atTop 1).mono fun m hm => (hBounds m hm).2)

theorem squarePrioritySum_continuousAt (m : ℕ) : ContinuousAt (squarePrioritySum m) 0 := by
  classical
  let g (k : Fin m) (err : ℝ) :=
    ((1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ 3) *
      Real.log (err + (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ 12)
  have hEach (k : Fin m) : ContinuousAt (g k) 0 := by
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
    dsimp [g]
    apply continuousAt_const.mul
    apply ContinuousAt.log (continuousAt_id.add continuousAt_const)
    change (0 : ℝ) + (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ 12 ≠ 0
    positivity
  have hSum (s : Finset (Fin m)) : ContinuousAt (fun err => ∑ k ∈ s, g k err) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const (y := (0 : ℝ)) (x := (0 : ℝ)))
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hEach k).add ih
  exact hSum Finset.univ

noncomputable def squareEntropyError (d : ℕ) : ℝ :=
  (6 * ((d - 1 : ℕ) : ℝ)) / (d.choose 2 : ℝ)

theorem squareEntropyError_limit : Tendsto squareEntropyError atTop (𝓝 0) := by
  have hInverse : Tendsto (fun d : ℕ => (12 : ℝ) / d) atTop (𝓝 0) := by
    convert (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 12 using 1
    · ext d
      ring
    · ring
  refine hInverse.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold squareEntropyError
  rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_choose_two]
  field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]
  norm_num

theorem square_degree_log_limit :
    Tendsto (fun d : ℕ => (1 / 2 : ℝ) * Real.log (d.choose 2) - Real.log d)
      atTop (𝓝 (-(Real.log 2) / 2)) := by
  let f (d : ℕ) : ℝ := (1 - 1 / (d : ℝ)) / 2
  have hF : Tendsto f atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [f] using (tendsto_const_nhds.sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (a := 1)).div_const 2
  have hLog : Tendsto (fun d => (1 / 2 : ℝ) * Real.log (f d)) atTop
      (𝓝 (-(Real.log 2) / 2)) := by
    have h := (hF.log (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * Real.log (1 / 2) = -(Real.log 2) / 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    rwa [heq] at h
  refine hLog.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (d : ℝ) ≠ 0 := by linarith
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hP : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / d := by field_simp
  dsimp [f]
  rw [hP, Nat.cast_choose_two, Real.log_div (div_ne_zero h1 h0) h2,
    Real.log_div h1 h0, Real.log_div (mul_ne_zero h0 h1) h2, Real.log_mul h0 h1]
  ring

theorem squareEntropy_eventually_lt (b : ℝ) (hb : -(3 + Real.log 2) / 2 < b) :
    ∀ᶠ d : ℕ in atTop, Real.log (gkwF 2 d {2}) / gkwN d - Real.log d < b := by
  let gridBound (m : ℕ) := -(Real.log 2) / 2 + 2 * squarePrioritySum m 0
  have hmLim : Tendsto gridBound atTop (𝓝 (-(3 + Real.log 2) / 2)) := by
    have h := (squarePrioritySum_zero_limit.const_mul 2).const_add (-(Real.log 2) / 2)
    convert h using 1
    ring
  have hSmall := (hmLim.eventually (eventually_lt_nhds hb)).and (eventually_ge_atTop 1)
  obtain ⟨m, hBelow, hm⟩ := hSmall.exists
  have hm' : 0 < m := by omega
  have hPriority : Tendsto (fun d => squarePrioritySum m (squareEntropyError d)) atTop
      (𝓝 (squarePrioritySum m 0)) :=
    (squarePrioritySum_continuousAt m).tendsto.comp squareEntropyError_limit
  have hdLim : Tendsto (fun d : ℕ => (1 / 2 : ℝ) * Real.log (d.choose 2) - Real.log d +
      2 * squarePrioritySum m (squareEntropyError d)) atTop (𝓝 (gridBound m)) :=
    square_degree_log_limit.add (hPriority.const_mul 2)
  have hEventually := hdLim.eventually (eventually_lt_nhds hBelow)
  filter_upwards [hEventually, eventually_ge_atTop (2 : ℕ)] with d hlt hd
  have hScale : (2 : ℝ)^d = 2 * gkwN d := by
    unfold gkwN
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hN : 0 < gkwN d := by unfold gkwN; positivity
  have hBound := squareEntropy_bound (m := m) hd hm'
  change Real.log (gkwF 2 d {2}) - (2 : ℝ)^d / 4 * Real.log (d.choose 2) ≤
    (2 : ℝ)^d * squarePrioritySum m (squareEntropyError d) at hBound
  rw [hScale] at hBound
  have hDiv := (div_le_div_iff_of_pos_right hN).mpr hBound
  have hRearranged : Real.log (gkwF 2 d {2}) / gkwN d - Real.log d ≤
      (1 / 2 : ℝ) * Real.log (d.choose 2) - Real.log d +
        2 * squarePrioritySum m (squareEntropyError d) := by
    rw [sub_div] at hDiv
    have hLeft : 2 * gkwN d / 4 * Real.log (d.choose 2) / gkwN d =
        (1 / 2 : ℝ) * Real.log (d.choose 2) := by field_simp [hN.ne']; ring
    have hRight : 2 * gkwN d * squarePrioritySum m (squareEntropyError d) / gkwN d =
        2 * squarePrioritySum m (squareEntropyError d) := by field_simp [hN.ne']
    rw [hLeft, hRight] at hDiv
    linarith only [hDiv]
  exact hRearranged.trans_lt hlt

end GKWSquareStage

end GKW
