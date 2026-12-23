/- GID: D5/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/PinchingAffineCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The midpoint of attained Rayleigh extrema is the unique minimax affine fit, and the population midpoint is an effect through eight slots. -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators RealInnerProductSpace

namespace D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration

universe uE uF

variable {E : Type uE} {F : Type uF}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem abs_antipodal (a b e : ℝ) (hp : |a + b| ≤ e) (hm : |a - b| ≤ e) :
    |a| + |b| ≤ e := by
  rw [abs_le] at hp hm
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb]
      exact hp.2
    · rw [abs_of_neg (lt_of_not_ge hb)]
      linarith only [hm.2]
  · rw [abs_of_neg (lt_of_not_ge ha)]
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb]
      linarith only [hm.1]
    · rw [abs_of_neg (lt_of_not_ge hb)]
      linarith only [hp.1]

private theorem paired (A : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] ℝ) {a e : ℝ}
    (hfit : ∀ u : E, ‖u‖ = 1 → |‖A u‖ ^ 2 - (a + L u)| ≤ e)
    {u : E} (hu : ‖u‖ = 1) : |‖A u‖ ^ 2 - a| + |L u| ≤ e := by
  have hp := hfit u hu
  have hm := hfit (-u) (by simpa only [norm_neg] using hu)
  simp only [map_neg, norm_neg] at hm
  apply abs_antipodal (‖A u‖ ^ 2 - a) (L u) e
  · convert hm using 1
    ring_nf
  · convert hp using 1
    ring_nf

private theorem unit_sum (n v : E) {s t : ℝ}
    (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) (horth : ⟪n, v⟫ = 0)
    (hst : s ^ 2 + t ^ 2 = 1) : ‖s • n + t • v‖ = 1 := by
  have hsq := norm_add_sq_real (s • n) (t • v)
  simp only [norm_smul, hn, hv, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, horth, mul_zero, add_zero, hst] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private theorem antipodal_image_norm (A : E →ₗ[ℝ] F) (n v : E) (s t : ℝ) :
    ‖A (s • n + t • v)‖ ^ 2 + ‖A ((-s) • n + t • v)‖ ^ 2 =
      2 * (s ^ 2 * ‖A n‖ ^ 2 + t ^ 2 * ‖A v‖ ^ 2) := by
  simp only [map_add, map_smul, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, neg_sq, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem tangent_nonpos (A : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] ℝ)
    {lo hi : ℝ} (hlohi : lo ≤ hi) (n v : E)
    (hn : ‖n‖ = 1) (hmin : ‖A n‖ ^ 2 = lo)
    (hv : ‖v‖ = 1) (horth : ⟪n, v⟫ = 0) (hvhi : ‖A v‖ ^ 2 ≤ hi)
    (hfit : ∀ u : E, ‖u‖ = 1 →
      |‖A u‖ ^ 2 - ((lo + hi) / 2 + L u)| ≤ (hi - lo) / 2) :
    L v ≤ 0 := by
  have htBound (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      L v ≤ t * (hi - lo) := by
    let s := Real.sqrt (1 - t ^ 2)
    have hs2 : s ^ 2 = 1 - t ^ 2 := by
      exact Real.sq_sqrt (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')])
    have hplus := unit_sum n v hn hv horth (s := s) (t := t) (by linarith only [hs2])
    have hminus := unit_sum n v hn hv horth (s := -s) (t := t) (by rw [neg_sq]; linarith only [hs2])
    have h1 := (abs_le.mp (hfit (s • n + t • v) hplus)).1
    have h2 := (abs_le.mp (hfit ((-s) • n + t • v) hminus)).1
    simp only [map_add, map_smul, smul_eq_mul] at h1 h2
    have hsum := antipodal_image_norm A n v s t
    rw [hs2, hmin] at hsum
    simp only [map_add, map_smul] at hsum
    have htprod : t * L v ≤ t ^ 2 * (hi - lo) := by
      nlinarith only [h1, h2, hsum, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hvhi)]
    exact (mul_le_mul_iff_right₀ ht).mp (by nlinarith only [htprod])
  by_contra h
  have hvp := lt_of_not_ge h
  have hdiv : 0 < L v / (hi - lo + 1) :=
    div_pos hvp (by linarith only [hlohi])
  obtain ⟨t, htp, htt⟩ := exists_between (lt_min zero_lt_one hdiv)
  have ht1 : t ≤ 1 := (htt.trans_le (min_le_left _ _)).le
  have ht2 : t * (hi - lo + 1) < L v :=
    (lt_div_iff₀ (by linarith only [hlohi])).mp (htt.trans_le (min_le_right _ _))
  linarith only [htBound t htp ht1, ht2, htp]

private theorem slope_zero (A : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] ℝ)
    {lo hi : ℝ} (hlohi : lo ≤ hi) (n : E)
    (hn : ‖n‖ = 1) (hmin : ‖A n‖ ^ 2 = lo)
    (hupper : ∀ u : E, ‖u‖ = 1 → ‖A u‖ ^ 2 ≤ hi)
    (hfit : ∀ u : E, ‖u‖ = 1 →
      |‖A u‖ ^ 2 - ((lo + hi) / 2 + L u)| ≤ (hi - lo) / 2) : L = 0 := by
  have hpair := paired A L hfit hn
  rw [hmin, abs_of_nonpos (by linarith only [hlohi])] at hpair
  have hLn : L n = 0 := abs_eq_zero.mp (le_antisymm (by linarith only [hpair]) (abs_nonneg _))
  have hunit (v : E) (hv : ‖v‖ = 1) (horth : ⟪n, v⟫ = 0) : L v = 0 := by
    have hp := tangent_nonpos A L hlohi n v hn hmin hv horth (hupper v hv) hfit
    have hvn : ‖-v‖ = 1 := by simpa only [norm_neg] using hv
    have horthn : ⟪n, -v⟫ = 0 := by simp only [inner_neg_right, horth, neg_zero]
    have hm := tangent_nonpos A L hlohi n (-v) hn hmin hvn horthn (hupper (-v) hvn) hfit
    simpa only [map_neg] using le_antisymm hp (neg_nonpos.mp (by simpa only [map_neg] using hm))
  ext x
  let v := x - ⟪n, x⟫ • n
  have horth : ⟪n, v⟫ = 0 := by
    simp [v, inner_sub_right, real_inner_smul_right, hn]
  have hvzero : L v = 0 := by
    by_cases hv : v = 0
    · simp [hv]
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hun : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le)]
        exact inv_mul_cancel₀ hnorm.ne'
      have horthun : ⟪n, ‖v‖⁻¹ • v⟫ = 0 := by simp [real_inner_smul_right, horth]
      have hz := hunit (‖v‖⁻¹ • v) hun horthun
      rw [map_smul, smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hnorm.ne')
  simp [v, smul_eq_mul, hLn] at hvzero
  simpa using hvzero

/-- The best uniform affine fit to the squared norm of a linear image on the unit sphere
is its midrange constant, uniquely when both Rayleigh bounds are attained. -/
theorem classification (A : E →ₗ[ℝ] F) (lo hi : ℝ)
    (hlower : ∀ u : E, ‖u‖ = 1 → lo ≤ ‖A u‖ ^ 2)
    (hupper : ∀ u : E, ‖u‖ = 1 → ‖A u‖ ^ 2 ≤ hi)
    (hmin : ∃ u : E, ‖u‖ = 1 ∧ ‖A u‖ ^ 2 = lo)
    (hmax : ∃ u : E, ‖u‖ = 1 ∧ ‖A u‖ ^ 2 = hi) :
    (∀ u : E, ‖u‖ = 1 → |‖A u‖ ^ 2 - (lo + hi) / 2| ≤ (hi - lo) / 2) ∧
    (∀ (a : ℝ) (L : E →ₗ[ℝ] ℝ) (e : ℝ),
      (∀ u : E, ‖u‖ = 1 → |‖A u‖ ^ 2 - (a + L u)| ≤ e) →
        (hi - lo) / 2 ≤ e ∧ (e = (hi - lo) / 2 → a = (lo + hi) / 2 ∧ L = 0)) := by
  obtain ⟨n, hn, hnlo⟩ := hmin
  obtain ⟨m, hm, hmhi⟩ := hmax
  have hlohi : lo ≤ hi := hnlo ▸ hupper n hn
  constructor
  · intro u hu
    exact abs_le.mpr ⟨by linarith only [hlower u hu], by linarith only [hupper u hu]⟩
  · intro a L e hfit
    have hp := paired A L hfit hn
    have hq := paired A L hfit hm
    rw [hnlo] at hp
    rw [hmhi] at hq
    have hpa : |lo - a| ≤ e := by linarith only [hp, abs_nonneg (L n)]
    have hqa : |hi - a| ≤ e := by linarith only [hq, abs_nonneg (L m)]
    have he : (hi - lo) / 2 ≤ e := by
      linarith only [(abs_le.mp hpa).1, (abs_le.mp hqa).2]
    refine ⟨he, ?_⟩
    intro heq
    have ha : a = (lo + hi) / 2 := by
      linarith only [(abs_le.mp hpa).1, (abs_le.mp hqa).2, heq]
    refine ⟨ha, slope_zero A L hlohi n hn hnlo hupper ?_⟩
    simpa only [ha, heq] using hfit

private theorem seven_mul_sum_sq (d : ℕ) (hd : d ≤ 8) (p : Fin d → ℝ)
    (hp : ∑ i, p i = 1) (k : Fin d) :
    1 - 2 * p k ≤ 7 * ∑ i, p i ^ 2 := by
  classical
  let rest : Finset (Fin d) := Finset.univ.erase k
  have hCardNat : rest.card ≤ 7 := by
    simp [rest, Finset.card_erase_of_mem (Finset.mem_univ k)]
    omega
  have hCard : (rest.card : ℝ) ≤ 7 := by exact_mod_cast hCardNat
  have hRest : ∑ i ∈ rest, p i = 1 - p k := by
    apply eq_sub_of_add_eq
    simp [rest, hp]
  have hRestSq : ∑ i ∈ rest, p i ^ 2 = (∑ i, p i ^ 2) - p k ^ 2 := by
    apply eq_sub_of_add_eq
    simp [rest]
  have hSpread := sq_sum_le_card_mul_sum_sq (s := rest) (f := p)
  have hRestSqNonneg : 0 ≤ ∑ i ∈ rest, p i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (p i))
  have hScale := mul_le_mul_of_nonneg_right hCard hRestSqNonneg
  have hComparison := hSpread.trans hScale
  rw [hRest, hRestSq] at hComparison
  nlinarith only [hComparison, sq_nonneg (p k)]

/-- The midpoint readout is an effect on probability vectors with at most eight entries. -/
theorem eight_slot_effect (d : ℕ) (hd : d ≤ 8) (p m : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i)
    (hpMass : ∑ i, p i = 1) (hmMass : ∑ i, m i = 1)
    (hPair : ∀ i, p i + m i ≤ 1)
    (lambda c : ℝ) (hLambda : lambda = (∑ i, (p i - m i) ^ 2) / 4)
    (hCenterLower : lambda / 2 ≤ c)
    (hCenterUpper : c ≤ (lambda + ∑ i, p i * m i) / 2) :
    0 ≤ 1 - (∑ i, p i ^ 2) + lambda - c ∧
      1 - (∑ i, p i ^ 2) + lambda - c ≤ 1 := by
  have hLambdaNonneg : 0 ≤ lambda := by
    rw [hLambda]
    exact div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg (p i - m i))) (by norm_num)
  have hRowSum : (∑ i, p i ^ 2) + ∑ i, p i * m i ≤ 1 := calc
    _ = ∑ i, p i * (p i + m i) := by
      simp only [mul_add, ← Finset.sum_add_distrib, pow_two]
    _ ≤ ∑ i, p i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hPair i) (hp i)
    _ = 1 := hpMass
  have hDotNonneg : 0 ≤ ∑ i, p i * m i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hm i))
  have hMSquared : (∑ i, m i ^ 2) ≤ 1 := calc
    _ ≤ ∑ i, m i := by
      apply Finset.sum_le_sum
      intro i _
      have hCap : m i ≤ 1 := by linarith only [hPair i, hp i]
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hCap (hm i)
    _ = 1 := hmMass
  have hVariance : 4 * lambda =
      (∑ i, p i ^ 2) + (∑ i, m i ^ 2) - 2 * ∑ i, p i * m i := calc
    _ = ∑ i, (p i - m i) ^ 2 := by rw [hLambda]; ring
    _ = ∑ i, (p i ^ 2 + m i ^ 2 - 2 * (p i * m i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hSpread : 1 - 2 * ∑ i, p i * m i ≤ 7 * ∑ i, p i ^ 2 := calc
    _ = ∑ i, (m i - 2 * (p i * m i)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmMass]
    _ = ∑ i, m i * (1 - 2 * p i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, m i * (7 * ∑ j, p j ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (seven_mul_sum_sq d hd p hpMass i) (hm i)
    _ = _ := by rw [← Finset.sum_mul, hmMass, one_mul]
  constructor
  · linarith only [hLambdaNonneg, hRowSum, hDotNonneg, hCenterUpper]
  · linarith only [hMSquared, hVariance, hSpread, hCenterLower]

end D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration
