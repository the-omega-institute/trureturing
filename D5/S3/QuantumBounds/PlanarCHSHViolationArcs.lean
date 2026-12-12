/- GID: D5/S3/QuantumBounds/PlanarCHSHViolationArcs
   generality: I
   mirror-B: D5/B/S3/QuantumBounds/PlanarCHSHViolationArcs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact envelope, attained peak, and strict violation arcs of planar cosine CHSH. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.QuantumBounds.PlanarCHSHViolationArcs

open Real Set Function MeasureTheory
open scoped BigOperators

noncomputable section

/-- The scalar cosine correlator for Alice's settings 0, α and Bob's θ, θ+β. -/
def correlator (α β η θ : ℝ) (i j : Fin 2) : ℝ :=
  η * cos ((if i = 0 then 0 else α) - (if j = 0 then θ else θ + β))

/-- The CHSH sum with the entry at k negated. -/
def singleMinus (α β η θ : ℝ) (k : Fin 2 × Fin 2) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, correlator α β η θ i j) -
    2 * correlator α β η θ k.1 k.2

/-- The largest magnitude among the four single-minus scores. -/
def maxScore (α β η θ : ℝ) : ℝ :=
  max (max |singleMinus α β η θ (0, 1)| |singleMinus α β η θ (1, 0)|)
    (max |singleMinus α β η θ (0, 0)| |singleMinus α β η θ (1, 1)|)

/-- The shift from Bob's rotation angle to the centered phase. -/
def center (α β : ℝ) : ℝ := (α - β) / 2

/-- The radius of the first-quadrant envelope. -/
def radius (α β : ℝ) : ℝ := sqrt (1 + sin α * sin β)

/-- The nonnegative centered phase at which the score attains its maximum. -/
def peakPhase (α β : ℝ) : ℝ := arccos (cos (center α β) / radius α β)

/-- The half-width of each strict violation arc above threshold. -/
def halfWidth (α β η : ℝ) : ℝ := arccos (1 / (η * radius α β))

/-- Centered phases in one projective period with score strictly greater than two. -/
def violationSet (α β η : ℝ) : Set ℝ :=
  {x ∈ Ico (-(π / 2)) (π / 2) | 2 < maxScore α β η (x + center α β)}

private theorem phase_coefficients {α β : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) :
    0 ≤ cos (center α β) ∧ 0 ≤ sin ((α + β) / 2) ∧
    |cos ((α + β) / 2)| ≤ cos (center α β) ∧
    |sin (center α β)| ≤ sin ((α + β) / 2) ∧
    cos (center α β) ^ 2 + sin ((α + β) / 2) ^ 2 = 1 + sin α * sin β := by
  have ⟨hα₀, hαπ⟩ := hα
  have ⟨hβ₀, hβπ⟩ := hβ
  have hC : 0 ≤ cos (center α β) :=
    cos_nonneg_of_mem_Icc ⟨by unfold center; linarith, by unfold center; linarith⟩
  have hT : 0 ≤ sin ((α + β) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hp : 0 ≤ sin α * sin β :=
    mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hα₀ hαπ)
      (sin_nonneg_of_nonneg_of_le_pi hβ₀ hβπ)
  have hdiff : cos (center α β) ^ 2 - cos ((α + β) / 2) ^ 2 = sin α * sin β := by
    have hκ : 2 * center α β = α - β := by unfold center; ring
    have hσ : 2 * ((α + β) / 2) = α + β := by ring
    have h₁ := cos_two_mul (center α β)
    have h₂ := cos_two_mul ((α + β) / 2)
    rw [hκ, cos_sub] at h₁
    rw [hσ, cos_add] at h₂
    linarith
  have hκ := sin_sq_add_cos_sq (center α β)
  have hσ := sin_sq_add_cos_sq ((α + β) / 2)
  refine ⟨hC, hT, ?_, ?_, by linarith⟩
  · exact (sq_le_sq₀ (abs_nonneg _) hC).mp (by rw [sq_abs]; linarith)
  · exact (sq_le_sq₀ (abs_nonneg _) hT).mp (by rw [sq_abs]; linarith)

/-- The two complementary single-minus pairs give the exact pointwise score envelope. -/
theorem maxScore_eq_envelope {α β η : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π)
    (hη : 0 ≤ η) (θ : ℝ) :
    maxScore α β η θ =
      2 * η * (cos (center α β) * |cos (θ - center α β)| +
        sin ((α + β) / 2) * |sin (θ - center α β)|) := by
  let κ := center α β
  let σ := (α + β) / 2
  let x := θ - κ
  have h00 : correlator α β η θ 0 0 = η * cos (x + κ) := by
    simp [correlator, x]
  have h01 : correlator α β η θ 0 1 = η * cos (x + σ) := by
    change η * cos (0 - (θ + β)) = _
    rw [zero_sub, cos_neg]
    congr 2
    dsimp [x, κ, σ, center]
    ring
  have h10 : correlator α β η θ 1 0 = η * cos (x - σ) := by
    change η * cos (α - θ) = _
    rw [← cos_neg (α - θ)]
    congr 2
    dsimp [x, κ, σ, center]
    ring
  have h11 : correlator α β η θ 1 1 = η * cos (x - κ) := by
    change η * cos (α - (θ + β)) = _
    rw [← cos_neg (α - (θ + β))]
    congr 2
    dsimp [x, κ, center]
    ring
  let u := cos κ * cos x
  let v := sin σ * sin x
  let w := cos σ * cos x
  let z := sin κ * sin x
  have hs01 : singleMinus α β η θ (0, 1) = (2 * η) * u + (2 * η) * v := by
    simp only [singleMinus, Fin.sum_univ_two, h00, h01, h10, h11, cos_add, cos_sub, u, v]
    ring
  have hs10 : singleMinus α β η θ (1, 0) = (2 * η) * u - (2 * η) * v := by
    simp only [singleMinus, Fin.sum_univ_two, h00, h01, h10, h11, cos_add, cos_sub, u, v]
    ring
  have hs00 : singleMinus α β η θ (0, 0) = (2 * η) * w + (2 * η) * z := by
    simp only [singleMinus, Fin.sum_univ_two, h00, h01, h10, h11, cos_add, cos_sub, w, z]
    ring
  have hs11 : singleMinus α β η θ (1, 1) = (2 * η) * w - (2 * η) * z := by
    simp only [singleMinus, Fin.sum_univ_two, h00, h01, h10, h11, cos_add, cos_sub, w, z]
    ring
  obtain ⟨hC, hT, hW, hV, _⟩ := phase_coefficients hα hβ
  have hscale : 0 ≤ 2 * η := by positivity
  have hu : |(2 * η) * u| = (2 * η) * (cos κ * |cos x|) := by
    simp only [u, abs_mul, abs_of_nonneg hscale, abs_of_nonneg (show 0 ≤ cos κ from hC)]
  have hv : |(2 * η) * v| = (2 * η) * (sin σ * |sin x|) := by
    simp only [v, abs_mul, abs_of_nonneg hscale, abs_of_nonneg (show 0 ≤ sin σ from hT)]
  have hw : |(2 * η) * w| ≤ |(2 * η) * u| := by
    rw [hu]
    simp only [w, abs_mul, abs_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hW (abs_nonneg (cos x))) hscale
  have hz : |(2 * η) * z| ≤ |(2 * η) * v| := by
    rw [hv]
    simp only [z, abs_mul, abs_of_nonneg hscale]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hV (abs_nonneg (sin x))) hscale
  change _ = (2 * η) * (cos κ * |cos x| + sin σ * |sin x|)
  rw [maxScore, hs01, hs10, hs00, hs11, mul_add, ← hu, ← hv]
  apply le_antisymm
  · -- The diagonal coefficients are dominated by the off-diagonal ones.
    refine max_le (max_le (abs_add_le ..) ?_) (max_le ?_ ?_)
    · simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((2 * η) * u) (-((2 * η) * v))
    · exact (abs_add_le ..).trans (add_le_add hw hz)
    · refine le_trans ?_ (add_le_add hw hz)
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((2 * η) * w) (-((2 * η) * z))
  · -- Choose the off-diagonal score whose two contributions have the same sign.
    apply le_max_of_le_left
    rcases le_total 0 (cos x) with hcos | hcos <;> rcases le_total 0 (sin x) with hsin | hsin
    · apply le_max_of_le_left
      rw [abs_of_nonneg (mul_nonneg hscale (mul_nonneg hC hcos)),
        abs_of_nonneg (mul_nonneg hscale (mul_nonneg hT hsin))]
      exact le_abs_self _
    · apply le_max_of_le_right
      rw [abs_of_nonneg (mul_nonneg hscale (mul_nonneg hC hcos)),
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hscale
          (mul_nonpos_of_nonneg_of_nonpos hT hsin)), ← sub_eq_add_neg]
      exact le_abs_self _
    · apply le_max_of_le_right
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hscale
        (mul_nonpos_of_nonneg_of_nonpos hC hcos)),
        abs_of_nonneg (mul_nonneg hscale (mul_nonneg hT hsin))]
      linarith only [neg_le_abs ((2 * η) * u - (2 * η) * v)]
    · apply le_max_of_le_left
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hscale
        (mul_nonpos_of_nonneg_of_nonpos hC hcos)),
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hscale
          (mul_nonpos_of_nonneg_of_nonpos hT hsin)), ← neg_add]
      exact neg_le_abs _

/-- A half-turn of Bob's settings preserves the largest score magnitude. -/
theorem maxScore_periodic (α β η : ℝ) : Periodic (maxScore α β η) π := by
  intro θ
  have hc (i j : Fin 2) : correlator α β η (θ + π) i j = -correlator α β η θ i j := by
    by_cases hj : j = 0
    · simp [correlator, hj, show (if i = 0 then 0 else α) - (θ + π) =
        ((if i = 0 then 0 else α) - θ) - π by ring, cos_sub_pi, mul_neg]
    · simp [correlator, hj, show (if i = 0 then 0 else α) - (θ + π + β) =
        ((if i = 0 then 0 else α) - (θ + β)) - π by ring, cos_sub_pi, mul_neg]
  have hs (k : Fin 2 × Fin 2) :
      singleMinus α β η (θ + π) k = -singleMinus α β η θ k := by
    simp only [singleMinus, hc, Finset.sum_neg_distrib]
    ring
  simp only [maxScore, hs, abs_neg]

private theorem peak_coordinates {α β : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) :
    0 < radius α β ∧ peakPhase α β ∈ Icc 0 (π / 2) ∧
    radius α β * cos (peakPhase α β) = cos (center α β) ∧
    radius α β * sin (peakPhase α β) = sin ((α + β) / 2) := by
  obtain ⟨hC, hT, _, _, hsq⟩ := phase_coefficients hα hβ
  have hp := mul_nonneg (sin_nonneg_of_mem_Icc hα) (sin_nonneg_of_mem_Icc hβ)
  have hR : 0 < radius α β := sqrt_pos.2 (by linarith)
  have hRsq : radius α β ^ 2 = 1 + sin α * sin β := sq_sqrt (by linarith)
  have hratio : 0 ≤ cos (center α β) / radius α β := div_nonneg hC hR.le
  have hratio' : cos (center α β) / radius α β ≤ 1 := by
    apply (div_le_one hR).2
    exact (sq_le_sq₀ hC hR.le).1 (by rw [hRsq, ← hsq]; linarith [sq_nonneg (sin ((α + β) / 2))])
  have hψ : peakPhase α β ∈ Icc 0 (π / 2) :=
    ⟨arccos_nonneg _, arccos_le_pi_div_two.2 hratio⟩
  have hcos : radius α β * cos (peakPhase α β) = cos (center α β) := by
    rw [peakPhase, cos_arccos (by linarith) hratio', mul_comm, div_mul_cancel₀ _ hR.ne']
  refine ⟨hR, hψ, hcos, ?_⟩
  have hsin : 0 ≤ radius α β * sin (peakPhase α β) :=
    mul_nonneg hR.le (sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, pi_pos]))
  apply (sq_eq_sq₀ hsin hT).1
  calc
    (radius α β * sin (peakPhase α β)) ^ 2 =
        radius α β ^ 2 - (radius α β * cos (peakPhase α β)) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_one_sub]
      congr 1
      linarith [sin_sq_add_cos_sq (peakPhase α β)]
    _ = sin ((α + β) / 2) ^ 2 := by rw [hcos, hRsq, ← hsq]; ring

/-- The sharp bound holds at every rotation and is attained at the specified peak phase. -/
theorem maxScore_peak {α β η : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π)
    (hη : 0 ≤ η) :
    (∀ θ, maxScore α β η θ ≤ 2 * η * radius α β) ∧
    maxScore α β η (peakPhase α β + center α β) = 2 * η * radius α β := by
  obtain ⟨hR, hψ, hcos, hsin⟩ := peak_coordinates hα hβ
  have hphase (θ : ℝ) :
      maxScore α β η θ = 2 * η * radius α β *
        (cos (peakPhase α β) * |cos (θ - center α β)| +
          sin (peakPhase α β) * |sin (θ - center α β)|) := by
    rw [maxScore_eq_envelope hα hβ hη, ← hcos, ← hsin]
    ring
  constructor
  · intro θ
    rw [hphase]
    calc
      _ ≤ (2 * η * radius α β) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by norm_num) hη) hR.le)
        nlinarith [sin_sq_add_cos_sq (θ - center α β), sin_sq_add_cos_sq (peakPhase α β),
          sq_nonneg (cos (peakPhase α β) - |cos (θ - center α β)|),
          sq_nonneg (sin (peakPhase α β) - |sin (θ - center α β)|),
          sq_abs (cos (θ - center α β)), sq_abs (sin (θ - center α β))]
      _ = _ := mul_one _
  · rw [hphase, add_sub_cancel_right,
      abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, pi_pos], hψ.2⟩),
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, pi_pos]))]
    rw [← pow_two, ← pow_two, add_comm, sin_sq_add_cos_sq, mul_one]

/-- At or below the visibility threshold there are no strict violations. -/
theorem violationSet_eq_empty {α β η : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π)
    (hη : 0 ≤ η) (hthreshold : η * radius α β ≤ 1) :
    violationSet α β η = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hx.2.not_ge ((maxScore_peak hα hβ hη).1 _ |>.trans (by linarith))

/-- Above threshold the two strict arcs are disjoint and lie in the centered period. -/
theorem violationSet_eq_arcs {α β η : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π)
    (hη : η ≤ 1) (hthreshold : 1 < η * radius α β) :
    let ψ := peakPhase α β
    let δ := halfWidth α β η
    violationSet α β η = Ioo (ψ - δ) (ψ + δ) ∪ Ioo (-ψ - δ) (-ψ + δ) ∧
      Disjoint (Ioo (ψ - δ) (ψ + δ)) (Ioo (-ψ - δ) (-ψ + δ)) := by
  intro ψ δ
  obtain ⟨hR, hψ, hcos, hsin⟩ := peak_coordinates hα hβ
  change ψ ∈ Icc 0 (π / 2) at hψ
  change radius α β * cos ψ = cos (center α β) at hcos
  change radius α β * sin ψ = sin ((α + β) / 2) at hsin
  have hscale : 0 < η * radius α β := by linarith
  have hη₀ : 0 < η := pos_of_mul_pos_left hscale hR.le
  have hratio : 0 ≤ 1 / (η * radius α β) := by positivity
  have hratio' : 1 / (η * radius α β) < 1 := (div_lt_one hscale).2 hthreshold
  have hδ : 0 < δ := arccos_pos.2 hratio'
  have hδπ : δ ≤ π / 2 := arccos_le_pi_div_two.2 hratio
  have hcδ : cos δ = 1 / (η * radius α β) := cos_arccos (by linarith) hratio'.le
  have hcos_le : cos ψ ≤ cos δ := by
    rw [hcδ, le_div_iff₀ hscale]
    calc
      cos ψ * (η * radius α β) = η * cos (center α β) := by
        rw [← hcos]
        ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_left (cos_le_one _) hη₀.le).trans (by simpa using hη)
  have hsin_le : cos (π / 2 - ψ) ≤ cos δ := by
    rw [cos_pi_div_two_sub, hcδ, le_div_iff₀ hscale]
    calc
      sin ψ * (η * radius α β) = η * sin ((α + β) / 2) := by
        rw [← hsin]
        ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_left (sin_le_one _) hη₀.le).trans (by simpa using hη)
  have hδ_mem : δ ∈ Icc 0 π := ⟨hδ.le, by linarith [pi_pos]⟩
  have hδψ : δ ≤ ψ :=
    (strictAntiOn_cos.le_iff_ge ⟨hψ.1, by linarith [hψ.2, pi_pos]⟩ hδ_mem).mp hcos_le
  have hδend : δ ≤ π / 2 - ψ :=
    (strictAntiOn_cos.le_iff_ge
      ⟨by linarith [hψ.2], by linarith [hψ.1, pi_pos]⟩ hδ_mem).mp hsin_le
  have hwindow (x : ℝ) (hx : x ∈ Ico (-(π / 2)) (π / 2)) :
      2 < maxScore α β η (x + center α β) ↔ abs (|x| - ψ) < δ := by
    have hxabs : |x| ≤ π / 2 := abs_le.2 ⟨hx.1, hx.2.le⟩
    have hdist : abs (|x| - ψ) ∈ Icc 0 π :=
      ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hψ.2, abs_nonneg x, pi_pos],
        by linarith [hψ.1, pi_pos]⟩⟩
    have hphase : maxScore α β η (x + center α β) =
        2 * η * radius α β * cos (|x| - ψ) := by
      rw [maxScore_eq_envelope hα hβ hη₀.le, add_sub_cancel_right,
        abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨hx.1, hx.2.le⟩), ← cos_abs x,
        abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]), ← hcos, ← hsin, cos_sub]
      ring
    rw [hphase, ← cos_abs (|x| - ψ), ← strictAntiOn_cos.lt_iff_gt hδ_mem hdist, hcδ]
    rw [div_lt_iff₀ hscale]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · ext x
    simp only [violationSet, mem_ofPred_eq, mem_union, mem_Ioo]
    constructor
    · rintro ⟨hx, hscore⟩
      have hdist := abs_lt.mp ((hwindow x hx).mp hscore)
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h] at hdist
        exact Or.inl ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
      · rw [abs_of_nonpos h] at hdist
        exact Or.inr ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
    · intro h
      have hx : x ∈ Ico (-(π / 2)) (π / 2) := by
        rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
        · exact ⟨by linarith [pi_pos], by linarith⟩
        · exact ⟨by linarith, by linarith [pi_pos]⟩
      refine ⟨hx, (hwindow x hx).mpr (abs_lt.mpr ?_)⟩
      rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
      · rw [abs_of_nonneg (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos (by linarith)]
        exact ⟨by linarith, by linarith⟩
  · refine Set.disjoint_left.2 ?_
    intro x hx hy
    exact (not_lt_of_ge hδψ) (by linarith [hx.1, hy.2])

/-- The fraction of a projective period with strict violation, including the threshold. -/
theorem violationSet_normalized_volume {α β η : ℝ}
    (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) (hη : η ∈ Icc 0 1) :
    (volume (violationSet α β η)).toReal / π =
      if 1 < η * radius α β then 4 * halfWidth α β η / π else 0 := by
  classical
  by_cases h : 1 < η * radius α β
  · obtain ⟨hset, hdisjoint⟩ := violationSet_eq_arcs hα hβ hη.2 h
    have hδ : 0 < halfWidth α β η :=
      arccos_pos.2 ((div_lt_one (by linarith)).2 h)
    rw [ite_eq_left h, hset, measure_union hdisjoint measurableSet_Ioo, volume_Ioo, volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  · rw [ite_eq_right h, violationSet_eq_empty hα hβ hη.1 (le_of_not_gt h)]
    simp

/-- The normalized strict violation measure over any interval of length π equals the
centered-period measure. The starting angle is in Bob's original rotation coordinate. -/
theorem violationInterval_normalized_volume (α β η start : ℝ) :
    (volume {θ ∈ Ico start (start + π) | 2 < maxScore α β η θ}).toReal / π =
      (volume (violationSet α β η)).toReal / π := by
  classical
  let event : Set ℝ := {θ | 2 < maxScore α β η θ}
  have hscore : Continuous (maxScore α β η) := by
    unfold maxScore singleMinus correlator
    simp [Fin.sum_univ_two]
    fun_prop
  have hevent : MeasurableSet event := measurableSet_lt continuous_const.measurable hscore.measurable
  have hperiod : Periodic (event.indicator (1 : ℝ → ℝ)) π := by
    intro θ
    simp only [indicator, event, mem_ofPred_eq, maxScore_periodic α β η θ, Pi.one_apply]
  have hvol (a b : ℝ) (hab : a ≤ b) (shift : ℝ) :
      (∫ x in a..b, event.indicator (1 : ℝ → ℝ) (x + shift)) =
        (volume (Ico a b ∩ (fun x => x + shift) ⁻¹' event)).toReal := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc]
    have hshift : MeasurableSet ((fun x => x + shift) ⁻¹' event) :=
      hevent.preimage (measurable_id.add_const shift)
    change (∫ x in Ico a b, ((fun x => x + shift) ⁻¹' event).indicator (fun _ => (1 : ℝ)) x) = _
    rw [setIntegral_indicator hshift, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have h := hperiod.intervalIntegral_add_eq start (-(π / 2) + center α β)
  rw [show -(π / 2) + center α β + π = π / 2 + center α β by ring,
    ← intervalIntegral.integral_comp_add_right (event.indicator (1 : ℝ → ℝ)) (center α β)] at h
  rw [hvol _ _ (by linarith [pi_pos]) (center α β)] at h
  have hstart := hvol start (start + π) (le_add_of_nonneg_right pi_pos.le) 0
  simp only [add_zero, preimage_id'] at hstart
  exact congrArg (· / π) (hstart.symm.trans h)

end

end D5.S3.QuantumBounds.PlanarCHSHViolationArcs
