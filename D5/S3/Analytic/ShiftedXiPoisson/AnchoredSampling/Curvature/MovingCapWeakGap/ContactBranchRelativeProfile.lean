/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchRelativeProfile
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchRelativeProfile
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact saturation and uniform relative error of the contact profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory Topology
open scoped Topology

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactRegularity
open ContactSublevelVolume ContactOptimizerInvariantLaw ContactBranchDisagreementCoefficient
open ContactSignedDensity ContactDeficit ContactSlope
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
open ContactBranchUniformProfile ContactBranchSmallExcess


namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactBranchRelativeProfile

noncomputable section

private theorem positive_cutoff_witness {H D L M : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hL : 0 ≤ L) (hLM : L < M)
    (hCut : L < √(1/H+1/D)) :
    ∃ u v : ℝ, v ≠ 0 ∧ L < u-v ∧ u-v < M ∧ H*u^2+D*v^2 < 1 := by
  let C := √(1/H+1/D)
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hC2 : C^2 = 1/H+1/D := Real.sq_sqrt (by positivity)
  let x := (L+min M C)/2
  have hLX : L < x := by dsimp [x]; have := lt_min hLM hCut; linarith
  have hXM : x < M := by
    have hm := min_le_left M C
    dsimp [x]
    linarith
  have hXC : x < C := by
    have hc := min_le_right M C
    dsimp [x]
    linarith
  have hX : 0 < x := hL.trans_lt hLX
  let u := x/(H*C^2)
  let v := -x/(D*C^2)
  have hLinear : u-v = x := by
    have hHD : C^2*H*D = H+D := by
      rw [hC2]
      field_simp [hH.ne',hD.ne']
      ring
    dsimp [u,v]
    field_simp [hH.ne',hD.ne',hC.ne']
    linear_combination -hHD
  have hEnergy : H*u^2+D*v^2 = x^2/C^2 := by
    have hHD : C^2*H*D = H+D := by
      rw [hC2]
      field_simp [hH.ne',hD.ne']
      ring
    dsimp [u,v]
    field_simp [hH.ne',hD.ne',hC.ne']
    linear_combination -hHD
  refine ⟨u,v,div_ne_zero (neg_ne_zero.mpr hX.ne') (mul_ne_zero hD.ne' (pow_ne_zero _ hC.ne')),?_,?_,?_⟩
  · rwa [hLinear]
  · rwa [hLinear]
  · rw [hEnergy,div_lt_iff₀ (sq_pos_of_pos hC),one_mul]
    nlinarith only [mul_pos (sub_pos.mpr hXC) (add_pos hC hX)]

private theorem negative_tilt_witness {D a r s : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hs : 0 ≤ s) (hrs : s < r) :
    ∃ v : ℝ, 0 < v ∧ D*v^2+2*a*s*v < 1 ∧ 1 < D*v^2+2*a*r*v := by
  let m := (r+s)/2
  have hr : 0 ≤ r := hs.trans hrs.le
  have hm : 0 ≤ a*m := by dsimp [m]; positivity
  let T := √((a*m)^2+D)
  have hT : a*m < T := (Real.lt_sqrt hm).2 (lt_add_of_pos_right _ hD)
  have hT2 : T^2 = (a*m)^2+D := Real.sq_sqrt (by positivity)
  let v := (T-a*m)/D
  have hv : 0 < v := div_pos (sub_pos.mpr hT) hD
  have he : D*v^2+2*a*m*v = 1 := by
    dsimp [v]
    field_simp [hD.ne']
    linear_combination hT2
  have hsm : s < m := by dsimp [m]; linarith
  have hmr : m < r := by dsimp [m]; linarith
  refine ⟨v,hv,?_,?_⟩
  · nlinarith only [he,mul_pos (mul_pos ha hv) (sub_pos.mpr hsm)]
  · nlinarith only [he,mul_pos (mul_pos ha hv) (sub_pos.mpr hmr)]


private def profileEnergy (H D a L : ℝ) (p : ℝ × ℝ) : ℝ :=
  H*p.1^2+D*p.2^2+2*a*max 0 (-L)*(p.2-p.1)

private def profileDensity (H D a L : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1-p.2 ≤ max 0 L ∧ profileEnergy H D a L p < 1 then |p.2| else 0

private theorem profile_energy_continuous (H D a L : ℝ) :
    Continuous (profileEnergy H D a L) := by unfold profileEnergy; fun_prop

private theorem profile_density_integrable {H D a L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (ha : 0 ≤ a) : Integrable (profileDensity H D a L) := by
  refine (weighted_ellipse_integral hH hD).1.mono' ?_ ?_
  · have hOrder : Measurable (fun p : ℝ × ℝ => p.1-p.2) := by fun_prop
    exact (Measurable.ite ((measurableSet_le hOrder measurable_const).inter
      (measurableSet_lt (profile_energy_continuous H D a L).measurable measurable_const))
      (by fun_prop) measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun p => by
      by_cases hp : p.1-p.2 ≤ max 0 L ∧ profileEnergy H D a L p < 1
      · have hLinear : 0 ≤ 2*a*max 0 (-L)*(p.2-p.1) := by
          rcases le_or_gt 0 L with hL | hL
          · rw [max_eq_left (neg_nonpos.mpr hL),mul_zero,zero_mul]
          · have hOrd := hp.1
            rw [max_eq_left hL.le] at hOrd
            exact mul_nonneg (by positivity) (sub_nonneg.mpr (sub_nonpos.mp hOrd))
        have hEnergy := hp.2
        dsimp only [profileEnergy] at hEnergy
        have hInside : H*p.1^2+D*p.2^2 < 1 := by linarith only [hEnergy,hLinear]
        rw [profileDensity,ite_eq_left hp,ite_eq_left hInside,Real.norm_eq_abs,abs_abs]
      · rw [profileDensity,ite_eq_right hp,norm_zero]
        split
        · exact abs_nonneg _
        · exact le_rfl

private theorem profile_density_nonnegative (H D a L : ℝ) :
    0 ≤ profileDensity H D a L := fun p => by
  unfold profileDensity
  split
  · exact abs_nonneg _
  · exact le_rfl

private theorem profile_density_mono {H D a L M : ℝ} (ha : 0 ≤ a) (hLM : L ≤ M) :
    profileDensity H D a L ≤ profileDensity H D a M := by
  intro p
  by_cases hp : p.1-p.2 ≤ max 0 L ∧ profileEnergy H D a L p<1
  · have hCut := hp.1.trans (max_le_max le_rfl hLM)
    have hEnergy : profileEnergy H D a M p ≤ profileEnergy H D a L p := by
      rcases le_or_gt 0 L with hl | hl
      · dsimp only [profileEnergy]
        rw [max_eq_left (neg_nonpos.mpr hl),max_eq_left (neg_nonpos.mpr (hl.trans hLM))]
      · have hOrd := hp.1
        rw [max_eq_left hl.le] at hOrd
        have hDiff := sub_nonneg.mpr (sub_nonpos.mp hOrd)
        have hTilt := max_le_max (a := (0:ℝ)) le_rfl (neg_le_neg hLM)
        dsimp only [profileEnergy]
        gcongr
    have hM : p.1-p.2 ≤ max 0 M ∧ profileEnergy H D a M p < 1 :=
      ⟨hCut,hEnergy.trans_lt hp.2⟩
    simp only [profileDensity,ite_eq_left hp,ite_eq_left hM,le_refl]
  · rw [show profileDensity H D a L p = 0 from ite_eq_right hp]
    exact profile_density_nonnegative H D a M p

private theorem profile_integral_pos {H D a L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (ha : 0 < a) : 0 < ∫ p, profileDensity H D a L p := by
  let S := {p : ℝ × ℝ | p.1-p.2 < max 0 L ∧ profileEnergy H D a L p < 1 ∧ p.2 ≠ 0}
  have hS : IsOpen S := by
    have hc : Continuous (fun p : ℝ × ℝ => p.1-p.2) := by fun_prop
    exact (isOpen_lt hc continuous_const).inter
      ((isOpen_lt (profile_energy_continuous H D a L) continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const))
  have hPos : 0 ≤ max 0 (-L) := le_max_left _ _
  obtain ⟨v,hv,hE,_⟩ := negative_tilt_witness hD ha hPos (lt_add_one (max 0 (-L)))
  have hMem : (0,v) ∈ S := by
    refine ⟨?_,?_,hv.ne'⟩
    · change 0-v < max 0 L
      linarith only [hv, le_max_left 0 L]
    · simpa only [profileEnergy,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,sub_zero]
        using hE
  apply (integral_pos_iff_support_of_nonneg
    (profile_density_nonnegative H D a L) (profile_density_integrable hH hD ha.le)).2
  refine (hS.measure_pos volume ⟨_,hMem⟩).trans_le (measure_mono ?_)
  intro p hp
  exact (show |p.2| ≠ 0 from abs_ne_zero.mpr hp.2.2) ∘
    (fun h => (ite_eq_left ⟨hp.1.le,hp.2.1⟩).symm.trans h)

private theorem profile_density_strict_region {H D a L M : ℝ} (hH : 0 < H) (hD : 0 < D)
    (ha : 0 < a) (hLM : L < M) (hLC : L < √(1/H+1/D)) :
    ∃ S : Set (ℝ × ℝ), IsOpen S ∧ S.Nonempty ∧
      S ⊆ {p | profileDensity H D a L p < profileDensity H D a M p} := by
  have hc : Continuous (fun p : ℝ × ℝ => p.1-p.2) := by fun_prop
  have hvOpen : IsOpen {p : ℝ × ℝ | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  by_cases hl : 0 ≤ L
  · let S := {p : ℝ × ℝ | L < p.1-p.2 ∧ p.1-p.2 < M ∧
        profileEnergy H D a M p < 1 ∧ p.2 ≠ 0}
    have hm := hl.trans hLM.le
    have hOpen : IsOpen S := (isOpen_lt continuous_const hc).inter
      ((isOpen_lt hc continuous_const).inter
        ((isOpen_lt (profile_energy_continuous H D a M) continuous_const).inter hvOpen))
    obtain ⟨u,v,hv,h₁,h₂,hE⟩ := positive_cutoff_witness hH hD hl hLM hLC
    have hp : (u,v) ∈ S := by
      refine ⟨h₁,h₂,?_,hv⟩
      simpa only [profileEnergy,max_eq_left (neg_nonpos.mpr hm),mul_zero,zero_mul,add_zero]
        using hE
    refine ⟨S,hOpen,⟨_,hp⟩,fun p hp => ?_⟩
    have hLo : ¬(p.1-p.2 ≤ max 0 L ∧ profileEnergy H D a L p < 1) := by
      rw [max_eq_right hl]
      exact fun h => hp.1.not_ge h.1
    have hHi : p.1-p.2 ≤ max 0 M ∧ profileEnergy H D a M p < 1 :=
      ⟨hp.2.1.le.trans (le_max_right _ _),hp.2.2.1⟩
    change profileDensity H D a L p < profileDensity H D a M p
    simp only [profileDensity,ite_eq_right hLo,ite_eq_left hHi,abs_pos.mpr hp.2.2.2]
  · let S := {p : ℝ × ℝ | p.1-p.2 < max 0 M ∧
        profileEnergy H D a M p < 1 ∧ 1 < profileEnergy H D a L p ∧ p.2 ≠ 0}
    have hOpen : IsOpen S := (isOpen_lt hc continuous_const).inter
      ((isOpen_lt (profile_energy_continuous H D a M) continuous_const).inter
        ((isOpen_lt continuous_const (profile_energy_continuous H D a L)).inter hvOpen))
    have hneg : 0 < -L := neg_pos.mpr (lt_of_not_ge hl)
    have hTilt : max 0 (-M) < -L := max_lt hneg (neg_lt_neg hLM)
    obtain ⟨v,hv,hLow,hHigh⟩ := negative_tilt_witness hD ha (le_max_left 0 (-M)) hTilt
    have hp : (0,v) ∈ S := by
      refine ⟨?_,?_,?_,hv.ne'⟩
      · change 0-v < max 0 M
        linarith only [hv,le_max_left 0 M]
      · simpa only [profileEnergy,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,sub_zero] using hLow
      · simpa only [profileEnergy,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,sub_zero,
          max_eq_right hneg.le] using hHigh
    refine ⟨S,hOpen,⟨_,hp⟩,fun p hp => ?_⟩
    have hLo : ¬(p.1-p.2 ≤ max 0 L ∧ profileEnergy H D a L p < 1) :=
      fun h => hp.2.2.1.not_gt h.2
    have hHi : p.1-p.2 ≤ max 0 M ∧ profileEnergy H D a M p < 1 := ⟨hp.1.le,hp.2.1⟩
    change profileDensity H D a L p < profileDensity H D a M p
    simp only [profileDensity,ite_eq_right hLo,ite_eq_left hHi,abs_pos.mpr hp.2.2.2]

private theorem profile_integral_strict {H D a L M : ℝ} (hH : 0 < H) (hD : 0 < D)
    (ha : 0 < a) (hLM : L < M) (hLC : L < √(1/H+1/D)) :
    (∫ p, profileDensity H D a L p) < ∫ p, profileDensity H D a M p := by
  let f := profileDensity H D a L
  let g := profileDensity H D a M
  have hF : Integrable f := profile_density_integrable hH hD ha.le
  have hG : Integrable g := profile_density_integrable hH hD ha.le
  have hDiff : 0 ≤ fun p => g p-f p := fun p => sub_nonneg.mpr (profile_density_mono ha.le hLM.le p)
  obtain ⟨S,hOpen,hS,hSub⟩ := profile_density_strict_region hH hD ha hLM hLC
  have hSupport : S ⊆ Function.support (fun p => g p-f p) :=
    fun p hp => (sub_pos.mpr (hSub hp)).ne'
  have hMeasure := (hOpen.measure_pos volume hS).trans_le (measure_mono hSupport)
  have hInt := (integral_pos_iff_support_of_nonneg hDiff (hG.sub hF)).2 hMeasure
  rw [integral_sub hG hF] at hInt
  exact sub_pos.mp hInt



private theorem weighted_positive_lower_bound {Φ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hPos : ∀ L, 0 < Φ L) (hMono : Monotone Φ)
    (hTail : Tendsto (fun l : ℝ => l*Φ (-l)) atTop (𝓝 b)) :
    ∃ c > 0, ∀ L, c ≤ (1+max 0 (-L))*Φ L := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (hTail.eventually (Ioi_mem_nhds (half_lt_self hb)))
  let c := min (b/2) (Φ (-R))
  refine ⟨c,lt_min (half_pos hb) (hPos _),fun L => ?_⟩
  by_cases hL : L ≤ -R
  · have hr : R ≤ -L := by linarith
    have hp : b/2 < (-L) * Φ L := by simpa only [neg_neg] using hR (-L) hr
    refine (min_le_left _ _).trans (hp.le.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (hPos L).le
    exact (le_max_right 0 (-L)).trans (le_add_of_nonneg_left zero_le_one)
  · have hm := hMono (le_of_not_ge hL)
    have hfactor : 1 ≤ 1+max 0 (-L) := le_add_of_nonneg_right (le_max_left _ _)
    refine (min_le_right _ _).trans (hm.trans ?_)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor (hPos L).le

private theorem relative_error_of_weighted_error {Φ M L c η : ℝ}
    (hΦ : 0 < Φ) (hη : 0 < η) (hLower : c ≤ (1+max 0 (-L))*Φ)
    (hError : (1+max 0 (-L))*|M-Φ| < η*c) :
    |M/Φ-1| < η := by
  have hW : 0 < 1+max 0 (-L) :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_max_left 0 (-L))
  have hr : (1+max 0 (-L))*|M-Φ| < (1+max 0 (-L))*(η*Φ) := by
    apply hError.trans_le
    calc
      η*c ≤ η*((1+max 0 (-L))*Φ) := mul_le_mul_of_nonneg_left hLower hη.le
      _ = (1+max 0 (-L))*(η*Φ) := by ring
  have hh : |M-Φ| < η*Φ := lt_of_mul_lt_mul_left hr hW.le
  rw [show M/Φ-1 = (M-Φ)/Φ by rw [sub_div,div_self hΦ.ne'],
    abs_div,abs_of_pos hΦ,div_lt_iff₀ hΦ]
  exact hh



private theorem contact_profile_positive_mono {H D k G : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hk : 0 < k) (hG : 0 < G) :
    (∀ L, 0 < contactProfileMass H D k G L) ∧ Monotone (contactProfileMass H D k G) := by
  let a := H*D/(H+D)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < 8*D*k/G := by positivity
  constructor
  · intro L
    exact mul_pos hC (profile_integral_pos (a := a) (L := L) hH hD ha)
  · intro L M hLM
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact integral_mono (profile_density_integrable hH hD ha.le)
      (profile_density_integrable hH hD ha.le) (profile_density_mono ha.le hLM)

/-- For distinct offsets, equal masses occur precisely on the full ellipse plateau. -/
theorem contact_profile_eq_iff_saturated {H D k G L M : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hk : 0 < k) (hG : 0 < G) (hLM : L < M) :
    contactProfileMass H D k G L = contactProfileMass H D k G M ↔ √(1/H+1/D) ≤ L := by
  constructor
  · intro hEq
    by_contra! hLC
    have ha : 0 < H*D/(H+D) := by positivity
    have hStrict := profile_integral_strict hH hD ha hLM hLC
    have hC : 0 < 8*D*k/G := by positivity
    exact (mul_lt_mul_of_pos_left hStrict hC).ne hEq
  · intro hSat
    rw [contact_profile_saturates hH hD hG hSat,
      contact_profile_saturates hH hD hG (hSat.trans hLM.le)]

/-- The positive profile approximates the signed disagreement volume with uniform relative error. -/
theorem uniform_contact_branch_relative_error
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      (∀ L, 0 < contactProfileMass H D k G L) ∧
      ∀ η > 0, ∃ δ > 0, ∀ {t s w : ℝ}, 0 < t → t < δ →
        0 < s → s < δ → |w-k| < δ →
        ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
          contactHessian rho (t,w) y = contactInfimum rho (t,w) →
          let q := (w-W t)/s
          let E := branchDisagreementEvent rho w (s^2) y.2 t
          |(volume E).toReal/(t*s^3)/contactProfileMass H D k G q-1| < η := by
  intro H D k G
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < D at hD
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  obtain ⟨hPos,hMono⟩ := contact_profile_positive_mono hH hD hk hG
  have hTail := contact_profile_active_endpoint (k := k) hH hD hG
  have hLimit : 0 < 2*k/(G*H) := by positivity
  obtain ⟨c,hc,hLower⟩ := weighted_positive_lower_bound hLimit hPos hMono hTail
  obtain ⟨W,hW0,hWD,hC,hError⟩ := uniform_contact_branch_profile hRoot
  refine ⟨W,hW0,hWD,hC,hPos,fun η hη => ?_⟩
  obtain ⟨δ,hδ,hδBound⟩ := hError (η*c) (mul_pos hη hc)
  refine ⟨δ,hδ,?_⟩
  intro t s w ht htδ hs hsδ hw y hy heq
  exact relative_error_of_weighted_error (hPos _) hη (hLower _) (hδBound ht htδ hs hsδ hw hy heq)

end

end ContactBranchRelativeProfile
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
