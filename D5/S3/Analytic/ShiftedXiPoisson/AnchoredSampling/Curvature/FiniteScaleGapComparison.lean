/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleGapComparison
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleGapComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Finite-scale inverse-cube coefficient with an exact directional factor. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Gap

/-! The inverse-cube coefficient at collision with a uniform directional error. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison

open Set Filter Topology
open WeightedCappedLimit FixedCapAnchorRadial FixedCapWeakGap
open private capRegularizedHessian from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Gap

private theorem collision_coefficient_bound
    {R : ℝ × (ℝ × ℝ) → ℝ} {rho : ℝ} (hR : ContDiffAt ℝ 2 R (rho,(1,1))) :
    let p₀ : ℝ × (ℝ × ℝ) := (rho,(1,1))
    ∃ C ≥ 0, ∃ eta > 0, ∀ (p : ℝ × (ℝ × ℝ)), dist p p₀ < eta →
      0 ≤ halfGap p.2 → halfGap p.2 ≤ 1 →
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        |capRegularizedHessian R p d - (halfGap d)^2*R p₀| ≤
          C*(halfGap p.2+dist p p₀) := by
  intro p₀
  let M₁ := ‖fderiv ℝ R p₀‖+1
  let M₂ := ‖iteratedFDeriv ℝ 2 R p₀‖+1
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hn₁ := (hR.continuousAt_fderiv (by norm_num)).norm
  have hn₂ := (hR.continuousAt_iteratedFDeriv (k := 2) le_rfl).norm
  have he₁ : ∀ᶠ p in 𝓝 p₀, ‖fderiv ℝ R p‖ < M₁ :=
    hn₁.eventually (Iio_mem_nhds (by dsimp [M₁]; linarith))
  have he₂ : ∀ᶠ p in 𝓝 p₀, ‖iteratedFDeriv ℝ 2 R p‖ < M₂ :=
    hn₂.eventually (Iio_mem_nhds (by dsimp [M₂]; linarith))
  have hR1 : ContDiffAt ℝ 1 R p₀ := hR.of_le (by norm_num)
  obtain ⟨L,U,hU,hLip⟩ := hR1.exists_lipschitzOnWith
  have hAll : {p | p ∈ U ∧ ‖fderiv ℝ R p‖ < M₁ ∧ ‖iteratedFDeriv ℝ 2 R p‖ < M₂} ∈ 𝓝 p₀ :=
    inter_mem hU (inter_mem he₁ he₂)
  obtain ⟨eta,hEta,hBall⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨(L:ℝ)+M₁+M₂,by positivity,eta,hEta,?_⟩
  intro p hp hg0 hg1 d hd
  obtain ⟨hpU,h₁,h₂⟩ := hBall (Metric.mem_ball.mpr hp)
  have ha : |d.1| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    rw [sq_abs]
    unfold euclideanSquare at hd
    nlinarith [sq_nonneg d.2])
  have hb : |d.2| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    rw [sq_abs]
    unfold euclideanSquare at hd
    nlinarith [sq_nonneg d.1])
  have hCoord : ‖((0:ℝ),d)‖ ≤ 1 := by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le zero_le_one (max_le ha hb)
  have hHalf : |halfGap d| ≤ 1 := by
    unfold halfGap
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact (div_le_iff₀ (by norm_num)).2 ((abs_sub _ _).trans (by linarith))
  have hFD : |fderiv ℝ R p (0,d)| ≤ M₁ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ R p).le_opNorm ((0:ℝ),d)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hCoord).trans h₁.le)
  have hFD₂ : |iteratedFDeriv ℝ 2 R p (fun _ => (0,d))| ≤ M₂ := by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 R p).le_opNorm (fun _ => (0,d))).trans ?_
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ 2 R p))
        (pow_le_one₀ (norm_nonneg _) hCoord)).trans h₂.le
  have hValue := hLip.dist_le_mul p hpU p₀ (mem_of_mem_nhds hU)
  rw [Real.dist_eq] at hValue
  have ha₂ : (halfGap d)^2 ≤ 1 := by
    rw [← sq_abs (halfGap d)]
    exact pow_le_one₀ (abs_nonneg _) hHalf
  have hTerm₂ : |(halfGap p.2)^2/2 * iteratedFDeriv ℝ 2 R p (fun _ => (0,d))| ≤ M₂*halfGap p.2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (halfGap p.2)^2/2)]
    calc
      _ ≤ (halfGap p.2)^2/2 * M₂ := mul_le_mul_of_nonneg_left hFD₂ (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hM₂ (show 0 ≤ halfGap p.2 - (halfGap p.2)^2 by nlinarith)]
  have hTerm₁ : |halfGap p.2 * halfGap d * fderiv ℝ R p (0,d)| ≤ M₁*halfGap p.2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hg0]
    calc
      _ ≤ (halfGap p.2 * |halfGap d|) * M₁ := mul_le_mul_of_nonneg_left hFD (by positivity)
      _ ≤ _ := by
        rw [mul_comm M₁]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hg0 hHalf) hM₁
  have hTerm₀ : |(halfGap d)^2 * (R p - R p₀)| ≤ L * dist p p₀ := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha₂).trans hValue
  unfold capRegularizedHessian
  rw [show ∀ a b c x y : ℝ, a-b+c*x-c*y = (a-b)+c*(x-y) by intros; ring]
  have hT := (abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add hTerm₂ hTerm₁)) hTerm₀)
  refine hT.trans ?_
  nlinarith only [mul_nonneg L.coe_nonneg hg0, mul_nonneg hM₁ (dist_nonneg (x := p) (y := p₀)),
    mul_nonneg hM₂ (dist_nonneg (x := p) (y := p₀))]


open private cap_regularization_eq from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Gap
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (outerResidue outer_split gapDomain residues_at_collision capped_mem_gap_domain)
open private innerResidue inner_split from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap

/-- Finite-scale regularized gap bounds for all unit directions and mixtures. -/
theorem finite_scale_gap_comparison :
    let readGap (sample : ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
      let (c,u,v,share,d) := sample
      share * lineHessian (normalizeCost 0 1 0 c) (u,v) d +
        (1-share) * lineHessian (normalizeCost 0 0 1 c) (u,v) d
    ∀ {rho : ℝ}, rho ∈ Ioo 0 1 →
    ∃ C ≥ 0, ∃ eta > 0,
      ∀ {c u v share : ℝ}, c ∈ Ioo 0 1 → 0 < u → u < v → v ≤ 1 →
        share ∈ Icc 0 1 → |c-rho|+1-u < eta →
        ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
          |(halfGap (u,v))^3 * readGap (c,u,v,share,d) -
            leadingGap rho 1 * (1-(d.1+d.2)^2/2)| ≤ C*(|c-rho|+1-u) := by
  intro readGap rho hr
  let U : Set (ℝ × (ℝ × ℝ)) := {p | p.2 ∈ gapDomain p.1}
  have hU : IsOpen U := by
    change IsOpen (({a : ℝ × (ℝ × ℝ) | 0 < a.2.1}) ∩
      (({a | 0 < a.2.2}) ∩ (({a | 0 < 2-a.1*a.2.1}) ∩
        (({a | 0 < 2-a.1*a.2.2}) ∩ {a | 0 < 2-a.1*a.2.1-a.1*a.2.2}))))
    refine (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter
          ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))))
  have hSmooth : ∀ {R : ℝ × (ℝ × ℝ) → ℝ}, ContDiffOn ℝ 2 R U →
      ∀ {b : ℝ}, R (rho,(1,1))/2 = b →
      ∃ C ≥ 0, ∃ eta > 0, ∀ {c u v : ℝ}, c ∈ Ioo 0 1 → 0 < u → u < v → v ≤ 1 →
        |c-rho|+1-u < eta → ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
          |(halfGap (u,v))^3 * lineHessian (fun z => R (c,z)/(z.2-z.1)) (u,v) d -
            b*(1-(d.1+d.2)^2/2)| ≤ C*(|c-rho|+1-u) := by
    intro R hR b hb
    have hAt : (rho,((1:ℝ),(1:ℝ))) ∈ U := capped_mem_gap_domain hr zero_lt_one le_rfl le_rfl
    obtain ⟨C,hC,eta,hEta,hCompare⟩ := collision_coefficient_bound
      ((hR _ hAt).contDiffAt (hU.mem_nhds hAt))
    refine ⟨2*C,by positivity,eta,hEta,?_⟩
    intro c u v hc hu huv hv hNear d hd
    let g := halfGap (u,v)
    let E := |c-rho|+1-u
    have hDist : dist (c,(u,v)) (rho,(1,1)) ≤ E := by
      rw [Prod.dist_eq,Prod.dist_eq]
      simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (huv.le.trans hv)),
        abs_of_nonpos (sub_nonpos.mpr hv)]
      exact max_le (by dsimp [E]; linarith [huv.le.trans hv])
        (max_le (by dsimp [E]; linarith [abs_nonneg (c-rho)])
          (by dsimp [E]; linarith [abs_nonneg (c-rho),huv.le]))
    have hG : 0 < g := div_pos (sub_pos.mpr huv) (by norm_num)
    have hG1 : g ≤ 1 := by dsimp [g,halfGap]; linarith
    have hGE : g ≤ E := by dsimp [E,g,halfGap]; linarith [abs_nonneg (c-rho)]
    rw [cap_regularization_eq hU hR (capped_mem_gap_domain hc hu huv.le hv) hG.ne']
    have hIdentity : (halfGap d)^2 * R (rho,(1,1)) = b*(1-(d.1+d.2)^2/2) := by
      unfold halfGap euclideanSquare at *
      nlinarith only [hb, congrArg (fun k => b*k) hd]
    rw [← hIdentity]
    have h := hCompare (c,(u,v)) (hDist.trans_lt hNear) hG.le hG1 d hd
    refine h.trans ?_
    change C*(g+dist (c,(u,v)) (rho,(1,1))) ≤ 2*C*E
    exact (mul_le_mul_of_nonneg_left (add_le_add hGE hDist) hC).trans_eq (by ring)
  have hI : ContDiffOn ℝ 2 (fun a : ℝ × (ℝ × ℝ) => innerResidue a.1 a.2) U := by
    intro a ha
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨h1,h2,h3,h4,h5⟩ : a.2 ∈ gapDomain a.1 := ha
    unfold innerResidue
    fun_prop (disch := positivity)
  have hO : ContDiffOn ℝ 2 (fun a : ℝ × (ℝ × ℝ) => outerResidue a.1 a.2) U := by
    intro a ha
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨h1,h2,h3,h4,h5⟩ : a.2 ∈ gapDomain a.1 := ha
    unfold outerResidue
    fun_prop (disch := positivity)
  have hc1 : rho * 1 < 1 := by simpa using hr.2
  obtain ⟨hi,ho⟩ := residues_at_collision zero_lt_one hc1
  obtain ⟨C₁,hC₁,eta₁,hEta₁,hEstimate₁⟩ := hSmooth hI hi
  obtain ⟨C₂,hC₂,eta₂,hEta₂,hEstimate₂⟩ := hSmooth hO ho
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),min eta₁ eta₂,lt_min hEta₁ hEta₂,?_⟩
  intro c u v share hc hu huv hv hShare hNear d hd
  let X := (halfGap (u,v))^3*lineHessian (normalizeCost 0 1 0 c) (u,v) d
  let Y := (halfGap (u,v))^3*lineHessian (normalizeCost 0 0 1 c) (u,v) d
  let B := leadingGap rho 1 * (1-(d.1+d.2)^2/2)
  let E := |c-rho|+1-u
  have hE : 0 ≤ E := by dsimp [E]; linarith [abs_nonneg (c-rho),huv.le.trans hv]
  have hX : |X-B| ≤ max C₁ C₂*E := by
    dsimp only [X,B]
    rw [show normalizeCost 0 1 0 c = fun z => innerResidue c z/(z.2-z.1) from funext (inner_split c)]
    exact (hEstimate₁ hc hu huv hv (hNear.trans_le (min_le_left _ _)) d hd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  have hY : |Y-B| ≤ max C₁ C₂*E := by
    dsimp only [Y,B]
    rw [show normalizeCost 0 0 1 c = fun z => outerResidue c z/(z.2-z.1) from funext (outer_split c)]
    exact (hEstimate₂ hc hu huv hv (hNear.trans_le (min_le_right _ _)) d hd).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
  change |(halfGap (u,v))^3 *
      (share * lineHessian (normalizeCost 0 1 0 c) (u,v) d +
        (1-share) * lineHessian (normalizeCost 0 0 1 c) (u,v) d) - B| ≤ _
  rw [show (halfGap (u,v))^3 *
              (share * lineHessian (normalizeCost 0 1 0 c) (u,v) d +
                (1-share) * lineHessian (normalizeCost 0 0 1 c) (u,v) d)
          - B = share*(X-B)+(1-share)*(Y-B) by dsimp [X,Y]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hShare.1,abs_of_nonneg (sub_nonneg.mpr hShare.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hX hShare.1)
    (mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hShare.2))).trans_eq (by ring)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison
