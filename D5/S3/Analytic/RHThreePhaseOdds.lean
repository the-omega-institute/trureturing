/- GID: D5/S3/Analytic/RHThreePhaseOdds
   generality: G
   mirror-B: D5/B/S3/Analytic/RHThreePhaseOdds
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: Unique Positive Calibration Factor for Three Phase Odds -/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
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
theorem phase_odds_balance_eq_zero_iff {u v w k : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hk : 0 < k) :
    phaseOddsBalance u v w k = 0 ↔ phaseOddsCubic u v w k = 0 := by
  have hu' : u + k ≠ 0 := ne_of_gt (add_pos hu hk)
  have hv' : v + k ≠ 0 := ne_of_gt (add_pos hv hk)
  have hw' : w + k ≠ 0 := ne_of_gt (add_pos hw hk)
  have hprod :
      phaseOddsBalance u v w k * ((u + k) * (v + k) * (w + k)) =
        -phaseOddsCubic u v w k := by
    unfold phaseOddsBalance phaseOddsCubic
    field_simp [hu', hv', hw']
    ring
  constructor
  · intro h
    have hneg : -phaseOddsCubic u v w k = 0 := by
      simpa only [h, zero_mul] using hprod.symm
    exact neg_eq_zero.mp hneg
  · intro h
    have hzero : phaseOddsBalance u v w k * ((u + k) * (v + k) * (w + k)) = 0 := by
      simpa only [h, neg_zero] using hprod
    exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero (mul_ne_zero hu' hv') hw')

private theorem phase_odds_term_lt {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a < b) :
    (x - b) / (x + b) < (x - a) / (x + a) := by
  have hb : 0 < b := lt_trans ha hab
  apply (div_lt_div_iff₀ (add_pos hx hb) (add_pos hx ha)).2
  have hcross : 0 < (2 * x) * (b - a) :=
    mul_pos (mul_pos zero_lt_two hx) (sub_pos.mpr hab)
  nlinarith only [hcross]

private theorem phase_odds_balance_lt {u v w a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ha : 0 < a) (hab : a < b) :
    phaseOddsBalance u v w b < phaseOddsBalance u v w a := by
  unfold phaseOddsBalance
  exact add_lt_add (add_lt_add (phase_odds_term_lt hu ha hab) (phase_odds_term_lt hv ha hab))
    (phase_odds_term_lt hw ha hab)

/-- The calibration cubic for a positive odds triple has at most one positive root. -/
theorem phase_odds_cubic_pos_root_unique {u v w a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (har : phaseOddsCubic u v w a = 0) (hbr : phaseOddsCubic u v w b = 0) : a = b := by
  have haz := (phase_odds_balance_eq_zero_iff hu hv hw ha).2 har
  have hbz := (phase_odds_balance_eq_zero_iff hu hv hw hb).2 hbr
  rcases lt_trichotomy a b with hab | hab | hba
  · have hlt := phase_odds_balance_lt hu hv hw ha hab
    rw [hbz, haz] at hlt
    exact (lt_irrefl (0 : ℝ) hlt).elim
  · exact hab
  · have hlt := phase_odds_balance_lt hu hv hw hb hba
    rw [haz, hbz] at hlt
    exact (lt_irrefl (0 : ℝ) hlt).elim

/-- The positive root lies in the closed interval between the smallest and largest odds. -/
theorem phase_odds_cubic_pos_root_exists_in_interval {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ∃ k ∈ Set.Icc (min u (min v w)) (max u (max v w)), 0 < k ∧ phaseOddsCubic u v w k = 0 := by
  let a := min u (min v w)
  let b := max u (max v w)
  have ha : 0 < a := lt_min hu (lt_min hv hw)
  have au : a ≤ u := min_le_left _ _
  have av : a ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have aw : a ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  have ub : u ≤ b := le_max_left _ _
  have vb : v ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have wb : w ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hab := au.trans ub
  have hb := lt_of_lt_of_le ha hab
  have hlo : 0 ≤ phaseOddsBalance u v w a :=
    add_nonneg (add_nonneg (div_nonneg (sub_nonneg.mpr au) (add_pos hu ha).le)
      (div_nonneg (sub_nonneg.mpr av) (add_pos hv ha).le))
      (div_nonneg (sub_nonneg.mpr aw) (add_pos hw ha).le)
  have hhi : phaseOddsBalance u v w b ≤ 0 :=
    add_nonpos (add_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ub) (add_pos hu hb).le)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr vb) (add_pos hv hb).le))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr wb) (add_pos hw hb).le)
  have term (x : ℝ) (hx : 0 < x) :
      ContinuousOn (fun k : ℝ => (x-k)/(x+k)) (Set.Icc a b) :=
    (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      (fun _ h => (add_pos hx (ha.trans_le h.1)).ne')
  have hc : ContinuousOn (phaseOddsBalance u v w) (Set.Icc a b) :=
    ((term u hu).add (term v hv)).add (term w hw)
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc' hab hc ⟨hhi,hlo⟩
  exact ⟨k,hk,ha.trans_le hk.1,(phase_odds_balance_eq_zero_iff hu hv hw (ha.trans_le hk.1)).mp he⟩

/-- Every positive odds triple admits exactly one positive calibration root. -/
theorem phase_odds_cubic_exists_unique {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ∃! k, 0 < k ∧ phaseOddsCubic u v w k = 0 := by
  obtain ⟨k, _, hk, he⟩ := phase_odds_cubic_pos_root_exists_in_interval hu hv hw
  exact ⟨k, ⟨hk, he⟩, fun y hy => phase_odds_cubic_pos_root_unique hu hv hw hy.1 hk hy.2 he⟩

end D5.S3.Analytic.RHThreePhaseOdds
