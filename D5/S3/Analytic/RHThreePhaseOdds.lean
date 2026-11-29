/- GID: D5/S3/Analytic/RHThreePhaseOdds
   generality: G
   mirror-B: D5/B/S3/Analytic/RHThreePhaseOdds
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: Unique Positive Calibration Factor for Three Phase Odds -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.RHThreePhaseOdds

/-- Sum of three signed contrasts obtained by dividing the observed odds by a common factor. -/
noncomputable def phaseOddsBalance (u v w k : ℝ) : ℝ :=
  (u - k) / (u + k) + (v - k) / (v + k) + (w - k) / (w + k)

/-- The polynomial obtained after clearing the denominators in the three-contrast balance. -/
noncomputable def phaseOddsCubic (u v w k : ℝ) : ℝ :=
  3 * k ^ 3 + (u + v + w) * k ^ 2 - (u * v + u * w + v * w) * k - 3 * u * v * w

/-- For positive odds and multiplier, the cubic equation is equivalent to zero contrast sum. -/
theorem phaseOddsBalance_eq_zero_iff {u v w k : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hk : 0 < k) :
    phaseOddsBalance u v w k = 0 ↔ phaseOddsCubic u v w k = 0 := by
  have hu' : u + k ≠ 0 := ne_of_gt (add_pos hu hk)
  have hv' : v + k ≠ 0 := ne_of_gt (add_pos hv hk)
  have hw' : w + k ≠ 0 := ne_of_gt (add_pos hw hk)
  have hprod :
      phaseOddsBalance u v w k * ((u + k) * (v + k) * (w + k)) =
        -phaseOddsCubic u v w k := by
    unfold phaseOddsBalance phaseOddsCubic
    field_simp [hu', hv', hw'] <;> ring
  constructor
  · intro h
    have hneg : -phaseOddsCubic u v w k = 0 := by
      simpa only [h, zero_mul] using hprod.symm
    exact neg_eq_zero.mp hneg
  · intro h
    have hzero : phaseOddsBalance u v w k * ((u + k) * (v + k) * (w + k)) = 0 := by
      simpa only [h, neg_zero] using hprod
    exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero (mul_ne_zero hu' hv') hw')

private theorem phaseOddsTerm_lt {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a < b) :
    (x - b) / (x + b) < (x - a) / (x + a) := by
  have hb : 0 < b := lt_trans ha hab
  apply (div_lt_div_iff₀ (add_pos hx hb) (add_pos hx ha)).2
  have hcross : 0 < (2 * x) * (b - a) :=
    mul_pos (mul_pos zero_lt_two hx) (sub_pos.mpr hab)
  nlinarith only [hcross]

private theorem phaseOddsBalance_lt {u v w a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ha : 0 < a) (hab : a < b) :
    phaseOddsBalance u v w b < phaseOddsBalance u v w a := by
  unfold phaseOddsBalance
  exact add_lt_add (add_lt_add (phaseOddsTerm_lt hu ha hab) (phaseOddsTerm_lt hv ha hab))
    (phaseOddsTerm_lt hw ha hab)

/-- The calibration cubic for a positive odds triple has at most one positive root. -/
theorem phaseOddsCubic_pos_root_unique {u v w a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (har : phaseOddsCubic u v w a = 0) (hbr : phaseOddsCubic u v w b = 0) : a = b := by
  have haz := (phaseOddsBalance_eq_zero_iff hu hv hw ha).2 har
  have hbz := (phaseOddsBalance_eq_zero_iff hu hv hw hb).2 hbr
  rcases lt_trichotomy a b with hab | hab | hba
  · have hlt := phaseOddsBalance_lt hu hv hw ha hab
    rw [hbz, haz] at hlt
    exact (lt_irrefl (0 : ℝ) hlt).elim
  · exact hab
  · have hlt := phaseOddsBalance_lt hu hv hw hb hba
    rw [haz, hbz] at hlt
    exact (lt_irrefl (0 : ℝ) hlt).elim

end D5.S3.Analytic.RHThreePhaseOdds
