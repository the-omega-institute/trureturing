/- GID: D5/S3/Geometry/ProbabilityTransport/FiniteCompetitorGrid
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FiniteCompetitorGrid
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Signed survival residuals on a finite carrier attain band minima among its clipped knots. -/

import D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness

/-! # Finite competitor grid for a signed residual on a finite carrier -/

namespace CostTransport.FiniteCompetitorGrid

open MeasureTheory Set
open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.SignedSurvivalUniform (weighted_kernel_integrable)

private theorem correction_blend (Q : Measure ℝ) (h : ℝ → ℝ) (hh : Integrable h Q)
    (hPos : ∀ᵐ w ∂Q, 0 < w) {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hGap : ∀ᵐ w ∂Q, w ≤ a ∨ b ≤ w) :
    correction Q h ((1-θ)*a+θ*b) = (1-θ)*correction Q h a + θ*correction Q h b := by
  let z := (1-θ)*a+θ*b
  have hza : a ≤ z := by dsimp [z]; nlinarith [mul_nonneg hθ (sub_nonneg.mpr hab)]
  have hzb : z ≤ b := by
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (sub_nonneg.mpr hab)]
  unfold correction
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((weighted_kernel_integrable Q h hh hPos ha).const_mul (1-θ))
    ((weighted_kernel_integrable Q h hh hPos (ha.trans hab)).const_mul θ)]
  apply integral_congr_ae
  filter_upwards [hPos,hGap] with w hw hGap
  change h w * max (1-z/w) 0 =
    (1-θ)*(h w * max (1-a/w) 0) + θ*(h w * max (1-b/w) 0)
  rcases hGap with hwa | hbw
  · have clip {u : ℝ} (hu : w ≤ u) : max (1-u/w) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hw).mpr (by simpa only [one_mul] using hu)))
    rw [clip (hwa.trans hza), clip hwa, clip (hwa.trans hab)]
    ring
  · have affine {u : ℝ} (hu : u ≤ w) : max (1-u/w) 0 = 1-u/w :=
      max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr hu))
    rw [affine (hzb.trans hbw), affine (hab.trans hbw), affine hbw]
    dsimp [z]
    ring

/-- The band endpoints and the interior carrier knots suffice to test a minimum of a signed
survival correction. The same knots apply to every integrable profile on the carrier. -/
theorem isMinOn_iff_finite_carrier_knots (Q : Measure ℝ) (h : ℝ → ℝ) (hh : Integrable h Q)
    (hPos : ∀ᵐ w ∂Q, 0 < w) (S : Finset ℝ) (hS : ∀ᵐ w ∂Q, w ∈ S)
    {l q r : ℝ} (hl : 0 ≤ l) (hq : q ∈ Icc l r) :
    IsMinOn (correction Q h) (Icc l r) q ↔
      ∀ t ∈ insert l (insert r (S.filter fun w => w ∈ Ioo l r)),
        correction Q h q ≤ correction Q h t := by
  classical
  let T : Finset ℝ := insert l (insert r (S.filter fun w => w ∈ Ioo l r))
  have hSub : ∀ t ∈ T, t ∈ Icc l r := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | rfl | ⟨_, htm⟩
    · exact ⟨le_rfl, hq.1.trans hq.2⟩
    · exact ⟨hq.1.trans hq.2, le_rfl⟩
    · exact ⟨htm.1.le, htm.2.le⟩
  change IsMinOn (correction Q h) (Icc l r) q ↔
    ∀ t ∈ T, correction Q h q ≤ correction Q h t
  refine ⟨fun hmin t ht => hmin (hSub t ht), ?_⟩
  intro hmin t ht
  change t ∈ Icc l r at ht
  by_cases htT : t ∈ T
  · exact hmin t htT
  let low := T.filter (· ≤ t)
  let high := T.filter (t ≤ ·)
  have hlo : low.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨by simp [T], ht.1⟩⟩
  have hhi : high.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨by simp [T], ht.2⟩⟩
  let a := low.max' hlo
  let b := high.min' hhi
  have ha := Finset.mem_filter.mp (Finset.max'_mem low hlo)
  have hb := Finset.mem_filter.mp (Finset.min'_mem high hhi)
  have hat : a < t := lt_of_le_of_ne ha.2 (fun eq => htT (eq ▸ ha.1))
  have hab : a < b := hat.trans_le hb.2
  have gap : ∀ᵐ w ∂Q, w ≤ a ∨ b ≤ w := by
    filter_upwards [hS] with w hwS
    by_cases hwl : w ≤ l
    · exact Or.inl (hwl.trans (hSub a ha.1).1)
    by_cases hrw : r ≤ w
    · exact Or.inr ((hSub b hb.1).2.trans hrw)
    have hw : w ∈ T := by simp [T, hwS, mem_Ioo, lt_of_not_ge hwl, lt_of_not_ge hrw]
    by_cases hwt : w ≤ t
    · exact Or.inl (Finset.le_max' low w (Finset.mem_filter.mpr ⟨hw,hwt⟩))
    · exact Or.inr (Finset.min'_le high w (Finset.mem_filter.mpr ⟨hw,le_of_not_ge hwt⟩))
  let θ := (t-a)/(b-a)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hat.le) (sub_nonneg.mpr hab.le)
  have hθ' : θ ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hb.2 a)
  have hmix : (1-θ)*a+θ*b=t := by
    calc
      _ = a+θ*(b-a) := by ring
      _ = a+(t-a) := by rw [show θ=(t-a)/(b-a) from rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
      _ = t := by ring
  have heq := correction_blend Q h hh hPos (hl.trans (hSub a ha.1).1) hab.le hθ hθ' gap
  rw [hmix] at heq
  change correction Q h q ≤ correction Q h t
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left (hmin a ha.1) (sub_nonneg.mpr hθ'),
    mul_le_mul_of_nonneg_left (hmin b hb.1) hθ]

end CostTransport.FiniteCompetitorGrid
