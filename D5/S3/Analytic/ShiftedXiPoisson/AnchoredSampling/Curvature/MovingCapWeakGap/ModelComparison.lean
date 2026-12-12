/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ModelComparison
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Control coefficient replacement in moving-cap energy sublevels. -/

import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded sublevels for the scaled moving-cap energy. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open Set Filter Topology

theorem tendsto_from_quadratic_control :
    let quadratic (input : ℝ × ℝ) := input.1 * input.2^2
    ∀ {ι : Type*} {l : Filter ι} {K a : ℝ}, 0 < K →
    ∀ {f e : ι → ℝ}, Tendsto e l (𝓝 0) →
    (∀ᶠ i in l, quadratic (K, f i-a) ≤ e i) → Tendsto f l (𝓝 a) := by
  intro quadratic ι l K a hK f e he h
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε2 : 0 < K*ε^2 := by positivity
  filter_upwards [h, he.eventually (Iio_mem_nhds hε2)] with i hi hUpper
  rw [Real.dist_eq]
  by_contra! hBad
  have hSq := pow_le_pow_left₀ hε.le hBad 2
  rw [sq_abs] at hSq
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hSq hK.le).trans hi)) hUpper

private theorem profile_energy_sublevel {K B D M y r w : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) (hM : 0 < M) (hy : 0 < y)
    (h : K*y^2+B/y^3+D*(r-w)^2 ≤ M) :
    min 1 (B/M) ≤ y ∧ y ≤ 1+M/K ∧ |r-w| ≤ 1+M/D := by
  have hQuad : 0 ≤ K*y^2 := by positivity
  have hPole : 0 ≤ B/y^3 := by positivity
  have hRad : 0 ≤ D*(r-w)^2 := by positivity
  have hBoundPole : B/y^3 ≤ M := by linarith only [h,hQuad,hRad]
  have hBoundQuad : K*y^2 ≤ M := by linarith only [h,hPole,hRad]
  have hBoundRad : D*(r-w)^2 ≤ M := by linarith only [h,hQuad,hPole]
  have hUnit {x : ℝ} (hx : 0 ≤ x) (hOne : 1 ≤ x) : x ≤ x^2 := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hOne)]
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total 1 y with hBig | hSmall
    · exact (min_le_left _ _).trans hBig
    · have hCube : y^3 ≤ y := by
        have hSquare : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ hy.le hSmall 2
        calc
          y^3 = y^2*y := by ring
          _ ≤ 1*y := mul_le_mul_of_nonneg_right hSquare hy.le
          _ = y := one_mul _
      have hBy := (div_le_iff₀ (pow_pos hy 3)).1 hBoundPole
      exact (min_le_right _ _).trans ((div_le_iff₀ hM).2
        (by simpa only [mul_comm y M] using hBy.trans (mul_le_mul_of_nonneg_left hCube hM.le)))
  · rcases le_total y 1 with hSmall | hBig
    · linarith only [hSmall, div_nonneg hM.le hK.le]
    · have hScaled : y^2 ≤ M/K := (le_div_iff₀ hK).2 (by linarith only [hBoundQuad])
      linarith only [(hUnit hy.le hBig).trans hScaled]
  · rcases le_total |r-w| 1 with hSmall | hBig
    · linarith only [hSmall, div_nonneg hM.le hD.le]
    · have hScaled : |r-w|^2 ≤ M/D := (le_div_iff₀ hD).2 (by rw [sq_abs]; linarith only [hBoundRad])
      linarith only [(hUnit (abs_nonneg _) hBig).trans hScaled]

set_option maxHeartbeats 600000 in
theorem model_value_from_local_comparison :
    let energy (input : ℝ × ℝ × ℝ × ℝ × ℝ) :=
      input.1*input.2.2.2.1^2+input.2.1/input.2.2.2.1^3+input.2.2.1*input.2.2.2.2^2
    ∀ {ι : Type*} {l : Filter ι} {A b D w V : ℝ}, 0 < A → 0 < b → 0 < D →
    ∀ {y r B R W E : ι → ℝ}, (∀ᶠ i in l, 0 < y i) →
    Tendsto B l (𝓝 b) → Tendsto R l (𝓝 D) → Tendsto W l (𝓝 w) →
    (∀ᶠ i in l, V ≤ energy (A,b,D,y i,r i-w)) → Tendsto E l (𝓝 V) →
    (∀ K < A, ∀ᶠ i in l, K*(y i)^2+B i/(y i)^3+R i*(r i-W i)^2 ≤ E i) →
    Tendsto (fun i => energy (A,b,D,y i,r i-w)) l (𝓝 V) := by
  intro energy ι l A b D w V hA hb hD y r B R W E hy hB hR hW hModelLower hE hLower
  let M := |V|+1
  let K₀ := A/2
  let Y := 1+M/K₀
  let Z := 1+M/(D/2)
  let m := min 1 ((b/2)/M)
  have hM : 0 < M := by unfold M; positivity
  have hm : 0 < m := by unfold m; positivity
  have hY : 0 < Y := by unfold Y K₀; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hUpper := hE.eventually (Iio_mem_nhds (show V < M by
    unfold M
    linarith only [le_abs_self V]))
  have hBounds : ∀ᶠ i in l, m ≤ y i ∧ y i ≤ Y ∧ |r i-W i| ≤ Z := by
    have hB' := hB.eventually (Ioi_mem_nhds (show b/2 < b by linarith only [hb]))
    have hR' := hR.eventually (Ioi_mem_nhds (show D/2 < D by linarith only [hD]))
    filter_upwards [hy,hB',hR',hUpper,hLower K₀ (show K₀ < A by unfold K₀; linarith only [hA])]
      with i hi hBi hRi hEi he
    have hPole := div_le_div_of_nonneg_right hBi.le (pow_nonneg hi.le 3)
    have hRad := mul_le_mul_of_nonneg_right hRi.le (sq_nonneg (r i-W i))
    apply profile_energy_sublevel (show 0 < K₀ by unfold K₀; positivity)
      (show 0 < b/2 by positivity) (show 0 < D/2 by positivity) hM hi
    linarith only [hEi,he,hPole,hRad]
  have hWB : ∀ᶠ i in l, |W i-w| < 1 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 hW 1 zero_lt_one
  have hInvBound : IsBoundedUnder (· ≤ ·) l (fun i => ‖(1 : ℝ)/(y i)^3‖) := by
    refine ⟨1/m^3, ?_⟩
    change ∀ᶠ i in l, ‖(1 : ℝ)/(y i)^3‖ ≤ 1/m^3
    filter_upwards [hBounds] with i hi
    have hYi := hm.trans_le hi.1
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1/(y i)^3 by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hm 3) (pow_le_pow_left₀ hm.le hi.1 3)
  have hRadBound : IsBoundedUnder (· ≤ ·) l (fun i => ‖(r i-W i)^2‖) := by
    refine ⟨Z^2, ?_⟩
    change ∀ᶠ i in l, ‖(r i-W i)^2‖ ≤ Z^2
    filter_upwards [hBounds] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (r i-W i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hi.2.2 2
  have hSumBound : IsBoundedUnder (· ≤ ·) l (fun i => ‖(r i-w)+(r i-W i)‖) := by
    refine ⟨2*Z+1, ?_⟩
    change ∀ᶠ i in l, ‖(r i-w)+(r i-W i)‖ ≤ 2*Z+1
    filter_upwards [hBounds,hWB] with i hi hWi
    rw [Real.norm_eq_abs, show r i-w = (r i-W i)+(W i-w) by ring]
    have h₁ := abs_add_le (r i-W i) (W i-w)
    have h₂ := abs_add_le ((r i-W i)+(W i-w)) (r i-W i)
    linarith only [hi.2.2,hWi,h₁,h₂]
  have hb0 : Tendsto (fun i => b-B i) l (𝓝 0) := by
    have p := hB.const_sub b
    rw [sub_self] at p
    exact p
  have hD0 : Tendsto (fun i => D-R i) l (𝓝 0) := by
    have p := hR.const_sub D
    rw [sub_self] at p
    exact p
  have hw0 : Tendsto (fun i => W i-w) l (𝓝 0) := by
    have p := hW.sub_const w
    rw [sub_self] at p
    exact p
  let err (i : ι) :=
    (b-B i)*(1/(y i)^3) + (D-R i)*(r i-W i)^2 +
      (D*(W i-w))*((r i-w)+(r i-W i))
  have hErr : Tendsto err l (𝓝 0) := by
    have p := (hb0.zero_mul_isBoundedUnder_le hInvBound).add
      ((hD0.zero_mul_isBoundedUnder_le hRadBound).add
        ((show Tendsto (fun i => D*(W i-w)) l (𝓝 0) from by
          simpa only [mul_zero] using hw0.const_mul D).zero_mul_isBoundedUnder_le hSumBound))
    simpa only [err, add_assoc, zero_add] using p
  apply tendsto_order.2
  constructor
  · intro q hq
    exact hModelLower.mono fun _ h => hq.trans_le h
  · intro q hq
    let δ := (q-V)/2
    let K := A-δ/Y^2
    have hδ : 0 < δ := by unfold δ; linarith only [hq]
    have hK : K < A := sub_lt_self _ (div_pos hδ (by positivity))
    have hL : V < q-δ := by unfold δ; linarith only [hq]
    have hPlus : Tendsto (fun i => E i+err i) l (𝓝 V) := by
      simpa only [add_zero] using hE.add hErr
    filter_upwards [hy,hBounds,hLower K hK,hPlus.eventually (Iio_mem_nhds hL)]
      with i hyi hBoundsI hEi hPlusI
    have hY2 : (y i)^2 ≤ Y^2 := pow_le_pow_left₀ hyi.le hBoundsI.2.1 2
    have hLoss : (A-K)*(y i)^2 ≤ δ := by
      dsimp only [K]
      rw [sub_sub_cancel]
      have h := mul_le_mul_of_nonneg_left hY2 (show 0 ≤ δ/Y^2 by positivity)
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hY.ne')] at h
    have hIdentity : A*(y i)^2+b/(y i)^3+D*(r i-w)^2 =
        K*(y i)^2+B i/(y i)^3+R i*(r i-W i)^2 + err i + (A-K)*(y i)^2 := by
      unfold err
      ring
    change A*(y i)^2+b/(y i)^3+D*(r i-w)^2 < q
    rw [hIdentity]
    linarith only [hEi,hPlusI,hLoss]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
