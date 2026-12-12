/- GID: D5/S3/QuantumBounds/AnisotropicCHSHArcCount
   generality: I
   mirror-B: D5/B/S3/QuantumBounds/AnisotropicCHSHArcCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact distribution of the number of nonempty strict Bob violation arcs. -/

import D5.S3.QuantumBounds.AnisotropicCHSHRotation
import Mathlib.MeasureTheory.Measure.Real

namespace D5.S3.QuantumBounds.AnisotropicCHSHArcCount

open Real Set Function MeasureTheory
open AnisotropicCHSHRotation (Plane ProjectiveAngle transformedDirection amplitudeSq arc violationSet)

noncomputable section

local instance : Fact (0 < π) := ⟨pi_pos⟩

/-- Alice's direction after applying the diagonal correlation tensor. -/
def diagonalDirection (a b γ : ℝ) : Plane := transformedDirection (a, 0) (0, b) γ

private theorem direction_bound {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (γ : ℝ) : AnisotropicCHSHRotation.lengthSq (diagonalDirection a b γ) ≤ 1 := by
  have ha₀ : 0 ≤ a := hb.trans hba
  have ha₂ : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr ha)]
  have hb₂ : b ^ 2 ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr (hba.trans ha))]
  simp only [diagonalDirection, transformedDirection, AnisotropicCHSHRotation.lengthSq,
    mul_pow, zero_mul, zero_add, add_zero]
  nlinarith [mul_nonneg (sq_nonneg (cos γ)) (sub_nonneg.mpr ha₂),
    mul_nonneg (sq_nonneg (sin γ)) (sub_nonneg.mpr hb₂), sin_sq_add_cos_sq γ]

private theorem amplitude_formula {a b : ℝ} (hab : 0 ≤ a * b) (α β γ : ℝ) :
    let p := diagonalDirection a b γ
    let q := diagonalDirection a b (γ + α)
    let m := (a ^ 2 + b ^ 2) / 2 + a * b * |sin α * sin β|
    let d := (a ^ 2 - b ^ 2) / 2
    let x := 2 * γ + α
    (amplitudeSq p q β, amplitudeSq q p β) =
      (m + d * (cos α * cos x + sin α * cos β * sin x),
       m + d * (cos α * cos x - sin α * cos β * sin x)) := by
  have hdet : a * cos γ * (b * sin (γ + α)) - b * sin γ * (a * cos (γ + α)) =
      a * b * sin α := by
    rw [sin_add, cos_add]
    linear_combination a * b * sin α * sin_sq_add_cos_sq γ
  have hl (t : ℝ) : AnisotropicCHSHRotation.lengthSq (diagonalDirection a b t) =
      (a ^ 2 + b ^ 2) / 2 + (a ^ 2 - b ^ 2) / 2 * cos (2 * t) := by
    simp [diagonalDirection, transformedDirection, AnisotropicCHSHRotation.lengthSq, cos_two_mul]
    linear_combination b ^ 2 * sin_sq_add_cos_sq t
  have hc : cos (β / 2) ^ 2 = (1 + cos β) / 2 := by
    have h := cos_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    linarith
  have hs : sin (β / 2) ^ 2 = (1 - cos β) / 2 := by
    linarith [sin_sq_add_cos_sq (β / 2)]
  have h₁ : cos (2 * γ) = cos (2 * γ + α) * cos α + sin (2 * γ + α) * sin α := by
    rw [← cos_sub, show (2 * γ + α) - α = 2 * γ by ring]
  have h₂ : cos (2 * (γ + α)) = cos (2 * γ + α) * cos α - sin (2 * γ + α) * sin α := by
    rw [← cos_add, show (2 * γ + α) + α = 2 * (γ + α) by ring]
  have hm : |sin β| * |a * b * sin α| = a * b * |sin α * sin β| := by
    rw [abs_mul (a * b), abs_of_nonneg hab, abs_mul (sin α)]
    ring
  dsimp only
  simp only [amplitudeSq, hl, hc, hs, h₁, h₂]
  simp only [diagonalDirection, transformedDirection, zero_mul, zero_add, add_zero]
  -- Reduce the two determinants to coordinates.
  change (_ + |sin β| * |a * cos γ * (b * sin (γ + α)) -
      b * sin γ * (a * cos (γ + α))|, _ + |sin β| *
      |a * cos (γ + α) * (b * sin γ) - b * sin (γ + α) * (a * cos γ)|) = _
  rw [show a * cos (γ + α) * (b * sin γ) - b * sin (γ + α) * (a * cos γ) =
      -(a * cos γ * (b * sin (γ + α)) - b * sin γ * (a * cos (γ + α))) by ring,
    abs_neg, hdet, hm]
  congr 1 <;> ring

private theorem cos_projective (x : ℝ) :
    cos (2 * x) = cos (2 * ‖(x : ProjectiveAngle)‖) := by
  rw [AddCircle.norm_eq]
  let k := round (π⁻¹ * x)
  change cos (2 * x) = cos (2 * |x - (k : ℝ) * π|)
  rw [show 2 * |x - (k : ℝ) * π| = |2 * (x - (k : ℝ) * π)| by simp [abs_mul], cos_abs,
    show 2 * (x - (k : ℝ) * π) = 2 * x - k * (2 * π) by ring]
  exact (cos_sub_int_mul_two_pi _ _).symm

private theorem threshold_ae_ball (c : ℝ) (u : ProjectiveAngle) :
    {x | c < cos (2 * dist x u)} =ᵐ[volume] Metric.closedBall u (arccos c / 2) := by
  by_cases hc₁ : c < -1
  · rw [arccos_of_le_neg_one hc₁.le,
      AddCircle.closedBall_eq_univ_of_half_period_le π pi_ne_zero u (by simp [abs_of_pos pi_pos])]
    exact Filter.Eventually.of_forall fun x => by simpa using hc₁.trans_le (neg_one_le_cos (2 * dist x u))
  by_cases hc₂ : 1 < c
  · rw [arccos_of_one_le hc₂.le, zero_div]
    have h : {x | c < cos (2 * dist x u)} = Metric.ball u 0 := by
      rw [Metric.ball_zero]
      exact eq_empty_iff_forall_notMem.mpr fun x hx =>
        hc₂.not_ge ((le_of_lt hx).trans (cos_le_one _))
    rw [h]
    exact AddCircle.closedBall_ae_eq_ball.symm
  have h : {x | c < cos (2 * dist x u)} = Metric.ball u (arccos c / 2) := by
    ext x
    have hdist : 2 * dist x u ∈ Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [dist_eq_norm]
      have hn := AddCircle.norm_le_half_period π (x := x - u) pi_ne_zero
      rw [abs_of_pos pi_pos] at hn
      linarith
    have hw : arccos c ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
    change c < cos (2 * dist x u) ↔ dist x u < arccos c / 2
    conv_lhs => rw [← cos_arccos (le_of_not_gt hc₁) (le_of_not_gt hc₂)]
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge (antitoneOn_cos hw hdist (by linarith))) h
    · intro h
      exact strictAntiOn_cos hdist hw (by linarith)
  rw [h]
  exact AddCircle.closedBall_ae_eq_ball.symm

private theorem overlap_of_ordered_centers (c s w : ℝ) (hs : 0 ≤ s)
    (hsπ : s ≤ π / 2) (hw : 0 ≤ w) (hwπ : w < π / 2) :
    volume.real (Metric.closedBall (c : ProjectiveAngle) w ∩
        Metric.closedBall ((c + s : ℝ) : ProjectiveAngle) w) =
      max (2 * w - s) 0 + max (2 * w - (π - s)) 0 := by
  have hsubset : Ioc (c - π / 2) (c + π / 2) ⊆ Metric.closedBall c (|π| / 2) := by
    rw [abs_of_pos pi_pos, Real.closedBall_eq_Icc]
    exact Ioc_subset_Icc_self
  rw [Measure.real, AddCircle.add_projection_respects_measure π (c - π / 2)
    (measurableSet_closedBall.inter measurableSet_closedBall),
    show c - π / 2 + π = c + π / 2 by ring]
  change (volume ((((↑) : ℝ → ProjectiveAngle) ⁻¹' _) ∩ _)).toReal = _
  rw [preimage_inter, inter_right_comm, AddCircle.coe_real_preimage_closedBall_inter_eq π _ hsubset,
    abs_of_pos pi_pos, ite_eq_left hwπ, Real.closedBall_eq_Icc,
    inter_eq_left.mpr (show Icc (c - w) (c + w) ⊆ Ioc (c - π / 2) (c + π / 2) from
      fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩), inter_comm]
  have hset : ((↑) : ℝ → ProjectiveAngle) ⁻¹' Metric.closedBall ((c + s : ℝ) : ProjectiveAngle) w ∩
      Icc (c - w) (c + w) =
      Icc (c + s - w) (c + w) ∪ Icc (c - w) (c + s + w - π) := by
    rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion]
    ext y
    simp only [mem_inter_iff, mem_iUnion, Real.closedBall_eq_Icc, mem_Icc, mem_union, zsmul_eq_mul]
    constructor
    · rintro ⟨⟨n, h₁, h₂⟩, h₃, h₄⟩
      have pn : 0 < π := pi_pos
      by_cases hneg : n < -1
      · have hn : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
        have hm := mul_le_mul_of_nonneg_right hn pn.le
        exfalso
        linarith
      by_cases hpos : 0 < n
      · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have hm := mul_le_mul_of_nonneg_right hn pn.le
        exfalso
        linarith
      have hn : n = -1 ∨ n = 0 := by omega
      rcases hn with rfl | rfl
      · right
        push_cast at h₂
        exact ⟨h₃, by linarith⟩
      · left
        simpa using And.intro h₁ h₄
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨⟨0, by push_cast; linarith, by push_cast; linarith⟩, by linarith, h₂⟩
      · exact ⟨⟨-1, by push_cast; linarith, by push_cast; linarith⟩, h₁, by linarith⟩
  rw [hset, measure_union (Set.disjoint_left.mpr (fun y hy hz => by
      linarith [hy.1, hz.2])) measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  have hmax (x : ℝ) : (ENNReal.ofReal x).toReal = max x 0 := by
    rcases le_total 0 x with hx | hx
    · rw [ENNReal.toReal_ofReal hx, max_eq_left hx]
    · rw [ENNReal.ofReal_eq_zero.mpr hx, ENNReal.toReal_zero, max_eq_right hx]
  rw [hmax, hmax]
  congr 2 <;> ring

private theorem overlap (u v : ProjectiveAngle) (w : ℝ) (hw : 0 ≤ w) (hwπ : w ≤ π / 2) :
    volume.real (Metric.closedBall u w ∩ Metric.closedBall v w) =
      max (2 * w - dist u v) 0 + max (2 * w - (π - dist u v)) 0 := by
  have hd₀ : 0 ≤ dist u v := dist_nonneg
  have hd₁ : dist u v ≤ π / 2 := by
    rw [dist_eq_norm]
    simpa [abs_of_pos pi_pos] using AddCircle.norm_le_half_period π (x := u - v) pi_ne_zero
  rcases eq_or_lt_of_le hwπ with rfl | hwlt
  · rw [AddCircle.closedBall_eq_univ_of_half_period_le π pi_ne_zero u (by simp [abs_of_pos pi_pos]),
      AddCircle.closedBall_eq_univ_of_half_period_le π pi_ne_zero v (by simp [abs_of_pos pi_pos]),
      inter_self, Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal pi_pos.le,
      max_eq_left (by linarith : 0 ≤ 2 * (π / 2) - dist u v),
      max_eq_left (by linarith : 0 ≤ 2 * (π / 2) - (π - dist u v))]
    ring
  let r := (AddCircle.equivIoc π (-(π / 2)) (v - u)).val
  have hr : (r : ProjectiveAngle) = v - u := AddCircle.coe_equivIoc
  have hrange := (AddCircle.equivIoc π (-(π / 2)) (v - u)).property
  change -(π / 2) < r ∧ r ≤ -(π / 2) + π at hrange
  have hrnorm : dist u v = |r| := by
    rw [dist_comm, dist_eq_norm, ← hr, AddCircle.norm_coe_eq_abs_iff π pi_ne_zero, abs_of_pos pi_pos]
    exact abs_le.mpr ⟨hrange.1.le, by linarith [hrange.2]⟩
  rw [hrnorm]
  by_cases hsign : 0 ≤ r
  · obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective u
    change (c : ProjectiveAngle) = u at hc
    have hv : ((c + r : ℝ) : ProjectiveAngle) = v := by rw [AddCircle.coe_add, hc, hr]; abel
    rw [← hc, ← hv, abs_of_nonneg hsign]
    exact overlap_of_ordered_centers c r w hsign (by linarith [hrange.2]) hw hwlt
  · obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective v
    change (c : ProjectiveAngle) = v at hc
    have hu : ((c + -r : ℝ) : ProjectiveAngle) = u := by
      rw [AddCircle.coe_add, AddCircle.coe_neg, hc, hr]
      abel
    rw [inter_comm, ← hc, ← hu, abs_of_neg (lt_of_not_ge hsign)]
    exact overlap_of_ordered_centers c (-r) w (by linarith) (by linarith [hrange.1]) hw hwlt


private def countAt (U V : Prop) [Decidable U] [Decidable V] : ℕ :=
  (if U then 1 else 0) + (if V then 1 else 0)

/-- The number of strict squared-half-amplitude thresholds exceeded at Alice's orientation. -/
def arcCount (a b α β γ : ℝ) : ℕ :=
  let p := diagonalDirection a b γ
  let q := diagonalDirection a b (γ + α)
  countAt (1 < amplitudeSq p q β) (1 < amplitudeSq q p β)

/-- The normalized frequencies of counts 0, 1 and 2 over one projective period with origin t. -/
def arcCountDistribution (a b α β t : ℝ) : ℝ × ℝ × ℝ :=
  let P := fun n => volume.real {γ ∈ Ioc t (t + π) | arcCount a b α β γ = n} / π
  (P 0, P 1, P 2)

private def distributionFromEvents (p j : ℝ) : ℝ × ℝ × ℝ := (1 - 2 * p + j, 2 * p - 2 * j, j)

/-- The closed form for the three frequencies, with arccos saturating at zero and π. -/
def arcCountFormula (a b α β : ℝ) : ℝ × ℝ × ℝ :=
  let m := (a ^ 2 + b ^ 2) / 2 + a * b * |sin α * sin β|
  let d := (a ^ 2 - b ^ 2) / 2
  let A := cos α
  let B := sin α * cos β
  let R := d * sqrt (A ^ 2 + B ^ 2)
  if R = 0 then
    if 1 < m then (0, 0, 1) else (1, 0, 0)
  else
    let h := arccos ((1 - m) / R)
    let δ := arccos ((A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2)) / 2
    distributionFromEvents (h / π) ((max (h - δ) 0 + max (h - (π - δ)) 0) / π)

private theorem distribution_of_events (a b α β t : ℝ) (S T : Set ProjectiveAngle)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hcount : ∀ γ : ℝ, arcCount a b α β γ =
      @countAt ((γ : ProjectiveAngle) ∈ S) ((γ : ProjectiveAngle) ∈ T)
        (Classical.propDecidable _) (Classical.propDecidable _))
    (hMarginal : volume.real S = volume.real T) :
    arcCountDistribution a b α β t =
      distributionFromEvents (volume.real S / π) (volume.real (S ∩ T) / π) := by
  classical
  have hm (W : Set ProjectiveAngle) (hW : MeasurableSet W) (n : ℕ)
      (hn : ∀ γ : ℝ, arcCount a b α β γ = n ↔ (γ : ProjectiveAngle) ∈ W) :
      volume.real {γ ∈ Ioc t (t + π) | arcCount a b α β γ = n} = volume.real W := by
    rw [Measure.real, Measure.real, AddCircle.add_projection_respects_measure π t hW]
    congr 2
    ext γ
    exact and_comm.trans (and_congr (hn γ) Iff.rfl)
  have h₀ := hm (S ∪ T)ᶜ (hS.union hT).compl 0 (by
    intro γ
    rw [hcount]
    by_cases hs : (γ : ProjectiveAngle) ∈ S <;> by_cases ht : (γ : ProjectiveAngle) ∈ T <;>
      simp [countAt, hs, ht])
  have h₁ := hm ((S ∪ T) \ (S ∩ T)) ((hS.union hT).diff (hS.inter hT)) 1 (by
    intro γ
    rw [hcount]
    by_cases hs : (γ : ProjectiveAngle) ∈ S <;> by_cases ht : (γ : ProjectiveAngle) ∈ T <;>
      simp [countAt, hs, ht])
  have h₂ := hm (S ∩ T) (hS.inter hT) 2 (by
    intro γ
    rw [hcount]
    by_cases hs : (γ : ProjectiveAngle) ∈ S <;> by_cases ht : (γ : ProjectiveAngle) ∈ T <;>
      simp [countAt, hs, ht])
  have hunion := measureReal_union_add_inter (μ := (volume : Measure ProjectiveAngle)) (s := S) hT
  have hcompl := measureReal_add_measureReal_compl (μ := volume) (hS.union hT)
  have hdiff := measureReal_inter_add_sdiff (μ := volume) (s := S ∪ T) (hS.inter hT)
  rw [inter_eq_right.mpr (inter_subset_left.trans subset_union_left)] at hdiff
  rw [show volume.real (univ : Set ProjectiveAngle) = π by
    rw [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal pi_pos.le]] at hcompl
  simp only [arcCountDistribution, h₀, h₁, h₂, distributionFromEvents, Prod.mk.injEq, and_true]
  constructor <;> field_simp <;> linarith

private theorem harmonic_distribution (a b α β t m d A B : ℝ) (hd : 0 ≤ d)
    (hamplitude : ∀ γ : ℝ,
      let p := diagonalDirection a b γ
      let q := diagonalDirection a b (γ + α)
      let x := 2 * γ + α
      (amplitudeSq p q β, amplitudeSq q p β) =
        (m + d * (A * cos x + B * sin x), m + d * (A * cos x - B * sin x))) :
    let R := d * sqrt (A ^ 2 + B ^ 2)
    arcCountDistribution a b α β t =
      if R = 0 then
        if 1 < m then (0, 0, 1) else (1, 0, 0)
      else
        let h := arccos ((1 - m) / R)
        let δ := arccos ((A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2)) / 2
        distributionFromEvents (h / π) ((max (h - δ) 0 + max (h - (π - δ)) 0) / π) := by
  let z : ℂ := ⟨A, B⟩
  let ρ := sqrt (A ^ 2 + B ^ 2)
  let R := d * ρ
  let φ := z.arg
  have hz : ‖z‖ = ρ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp [z, ρ]
    ring_nf
  have hA : ρ * cos φ = A := hz ▸ Complex.norm_mul_cos_arg z
  have hB : ρ * sin φ = B := hz ▸ Complex.norm_mul_sin_arg z
  have hplus (x : ℝ) : m + d * (A * cos x + B * sin x) = m + R * cos (x - φ) := by
    rw [← hA, ← hB, cos_sub]
    dsimp [R]
    ring
  have hminus (x : ℝ) : m + d * (A * cos x - B * sin x) = m + R * cos (x + φ) := by
    rw [← hA, ← hB, cos_add]
    dsimp [R]
    ring
  change arcCountDistribution a b α β t = if R = 0 then _ else _
  by_cases hR : R = 0
  · rw [ite_eq_left hR]
    have hcount (γ : ℝ) : arcCount a b α β γ = if 1 < m then 2 else 0 := by
      have H := hamplitude γ
      dsimp only at H
      simp only [hplus, hminus, hR, zero_mul, add_zero] at H
      unfold arcCount
      dsimp only
      rw [(Prod.mk.inj H).1, (Prod.mk.inj H).2]
      split <;> simp_all [countAt]
    have hvol : volume.real (Ioc t (t + π)) = π := by
      rw [Measure.real, Real.volume_Ioc, show t + π - t = π by ring, ENNReal.toReal_ofReal pi_pos.le]
    by_cases hm : 1 < m <;>
      simp [arcCountDistribution, hcount, hm] <;>
      change volume.real (Ioc t (t + π)) / π = 1 <;> rw [hvol, div_self pi_ne_zero]
  rw [ite_eq_right hR]
  have hRp : 0 < R := lt_of_le_of_ne (mul_nonneg hd (sqrt_nonneg _)) (Ne.symm hR)
  let c := (1 - m) / R
  let h := arccos c
  let u := (((φ - α) / 2 : ℝ) : ProjectiveAngle)
  let v := (((-φ - α) / 2 : ℝ) : ProjectiveAngle)
  let S : Set ProjectiveAngle := {x | c < cos (2 * dist x u)}
  let T : Set ProjectiveAngle := {x | c < cos (2 * dist x v)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hcount (γ : ℝ) : arcCount a b α β γ =
      @countAt ((γ : ProjectiveAngle) ∈ S) ((γ : ProjectiveAngle) ∈ T)
        (Classical.propDecidable _) (Classical.propDecidable _) := by
    have H := hamplitude γ
    dsimp only at H
    rw [hplus, hminus] at H
    unfold arcCount
    dsimp only
    rw [(Prod.mk.inj H).1, (Prod.mk.inj H).2]
    have hu : cos (2 * γ + α - φ) = cos (2 * dist (γ : ProjectiveAngle) u) := by
      rw [show 2 * γ + α - φ = 2 * (γ - (φ - α) / 2) by ring, cos_projective,
        dist_eq_norm, ← AddCircle.coe_sub]
    have hv : cos (2 * γ + α + φ) = cos (2 * dist (γ : ProjectiveAngle) v) := by
      rw [show 2 * γ + α + φ = 2 * (γ - (-φ - α) / 2) by ring, cos_projective,
        dist_eq_norm, ← AddCircle.coe_sub]
    rw [hu, hv]
    classical
    have aux (x : ℝ) : 1 < m + R * x ↔ c < x := by
      rw [show c = (1 - m) / R from rfl, div_lt_iff₀ hRp, mul_comm x R, sub_lt_iff_lt_add,
        add_comm]
    unfold countAt
    simp only [S, T, mem_ofPred_eq, aux]
  have hw : 0 ≤ h / 2 := div_nonneg (arccos_nonneg c) (by norm_num)
  have hwπ : h / 2 ≤ π / 2 := by linarith [arccos_le_pi c]
  have hSu := threshold_ae_ball c u
  have hTv := threshold_ae_ball c v
  have hmass (W : Set ProjectiveAngle) (x : ProjectiveAngle)
      (hW : W =ᵐ[volume] Metric.closedBall x (h / 2)) : volume.real W = h := by
    rw [Measure.real, measure_congr hW, AddCircle.volume_closedBall π,
      show 2 * (h / 2) = h by ring, min_eq_right (arccos_le_pi c),
      ENNReal.toReal_ofReal (arccos_nonneg c)]
  rw [distribution_of_events _ _ _ _ _ S T hS hT hcount ((hmass S u hSu).trans (hmass T v hTv).symm),
    hmass S u hSu]
  have hJoint : volume.real (S ∩ T) =
      max (h - dist u v) 0 + max (h - (π - dist u v)) 0 := by
    rw [Measure.real, measure_congr (Filter.EventuallyEqSet.inter hSu hTv), ← Measure.real,
      overlap u v (h / 2) hw hwπ, show 2 * (h / 2) = h by ring]
  rw [hJoint]
  have hdist : dist u v = arccos ((A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2)) / 2 := by
    have he : dist u v = ‖(φ : ProjectiveAngle)‖ := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      congr 2
      change (φ - α) / 2 - (-φ - α) / 2 = φ
      ring
    have hρ : ρ ^ 2 = A ^ 2 + B ^ 2 := sq_sqrt (by positivity)
    have hρ₀ : ρ ≠ 0 := fun h₀ => hR (by simp [R, h₀])
    have hd₀ : 0 ≤ 2 * dist u v := by positivity
    have hdπ : 2 * dist u v ≤ π := by
      rw [he]
      have hh := AddCircle.norm_le_half_period π (x := (φ : ProjectiveAngle)) pi_ne_zero
      rw [abs_of_pos pi_pos] at hh
      linarith
    have hc : (A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2) = cos (2 * dist u v) := by
      rw [he, ← cos_projective, cos_two_mul', ← hρ]
      field_simp
      rw [← hA, ← hB]
      ring
    rw [arccos_eq_of_eq_cos hd₀ hdπ hc]
    ring
  rw [hdist]

open Classical in
/-- For a diagonal contraction, count the two nonempty strict Bob arcs as Alice
rotates through any projective period. -/
theorem arc_count_law {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (α t β : ℝ) :
    let frequencies := arcCountDistribution a b α β t
    frequencies = arcCountFormula a b α β ∧
    ∀ γ : ℝ,
      let p := diagonalDirection a b γ
      let q := diagonalDirection a b (γ + α)
      let U := amplitudeSq p q β
      let V := amplitudeSq q p β
      let m := (a ^ 2 + b ^ 2) / 2 + a * b * |sin α * sin β|
      let d := (a ^ 2 - b ^ 2) / 2
      let x := 2 * γ + α
      (U, V) = (m + d * (cos α * cos x + sin α * cos β * sin x),
                m + d * (cos α * cos x - sin α * cos β * sin x)) ∧
      violationSet p q β = arc p q β ∪ arc q p β ∧
      Disjoint (arc p q β) (arc q p β) ∧
      ((arc p q β).Nonempty ↔ 1 < U) ∧
      ((arc q p β).Nonempty ↔ 1 < V) ∧
      arcCount a b α β γ =
        (if (arc p q β).Nonempty then 1 else 0) +
          (if (arc q p β).Nonempty then 1 else 0) := by
  have hab := mul_nonneg (hb.trans hba) hb
  refine ⟨?_, fun γ => ?_⟩
  · have hd : 0 ≤ (a ^ 2 - b ^ 2) / 2 :=
      div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba 2)) (by norm_num)
    exact harmonic_distribution a b α β t _ _ _ _ hd (amplitude_formula hab α β)
  · dsimp only
    obtain ⟨hUnion, hDisjoint, hU, hV, _, _⟩ := AnisotropicCHSHRotation.rotation_law β
      (direction_bound hb hba ha γ) (direction_bound hb hba ha (γ + α))
    refine ⟨amplitude_formula hab α β γ, hUnion, hDisjoint, hU, hV, ?_⟩
    classical
    simp [arcCount, countAt, hU, hV]

end

end D5.S3.QuantumBounds.AnisotropicCHSHArcCount
