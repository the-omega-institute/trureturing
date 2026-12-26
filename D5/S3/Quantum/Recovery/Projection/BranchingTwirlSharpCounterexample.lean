/- GID: D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Exact algebraic scalar minimax certificates and strict canonical comparison for a branching twirl decoder. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace BranchingCounterexample

noncomputable def err : ℝ := (1 + Real.sqrt 7)/6
noncomputable def weight (e : ℝ) : ℝ := (e+2)/9
noncomputable def pivot (e : ℝ) : ℝ := (10+12*e)/29
noncomputable def first (e p : ℝ) : ℝ := e*p+weight e*(1-p)
noncomputable def second (e p : ℝ) : ℝ := (1-weight e)*(1-p)
noncomputable def coeff (e : ℝ) : ℝ := (1-weight e)+weight e*(e-weight e)

theorem err_root : 6*err^2-2*err-1=0 := by
  unfold err
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  nlinarith

theorem err_interval : 3/5 < err ∧ err < 61/100 := by
  unfold err
  have hs := Real.sqrt_nonneg (7:ℝ)
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  constructor <;> nlinarith

theorem pivot_expr {e : ℝ} (he : 6*e^2-2*e-1=0) :
    pivot e = 4*e^2/(1+4*e^2) := by
  unfold pivot
  have hz : (1+4*e^2:ℝ) ≠ 0 := by positivity
  field_simp [hz]
  linear_combination 2*(4*e-5)*he

theorem pivot_interval {e : ℝ} (he : 3/5 < e) (he' : e < 61/100) :
    0 ≤ pivot e ∧ pivot e ≤ 1 := by
  unfold pivot
  constructor <;> linarith

theorem decoder_columns {e : ℝ} (he : 3/5 < e) (he' : e < 61/100) :
    0 ≤ e ∧ 0 ≤ 1-e ∧ 0 ≤ weight e ∧ 0 ≤ 1-weight e ∧
    e+0+(1-e)=1 ∧ weight e+(1-weight e)+0=1 := by
  unfold weight
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> ring

theorem upper_factor {e : ℝ} (he : 6*e^2-2*e-1=0) (p : ℝ) :
    (first e p+e)*(second e p+e)-p*(second e p+e)-(1-p)*(first e p+e) =
      coeff e*(p-pivot e)^2 := by
  unfold first second coeff pivot weight
  linear_combination ((-192*e^2+928*e*p-504*e+12035*p+9264)/(81*29^2))*he

theorem coeff_pos {e : ℝ} (he : 3/5 < e) (he' : e < 61/100) : 0 < coeff e := by
  unfold coeff weight
  have hd : 0 ≤ (e+2)/9 := by linarith
  have hr : 0 ≤ e-(e+2)/9 := by linarith
  have hb : 0 < 1-(e+2)/9 := by linarith
  exact add_pos_of_pos_of_nonneg hb (mul_nonneg hd hr)

theorem scalar_upper {e : ℝ} (heq : 6*e^2-2*e-1=0)
    (he : 3/5 < e) (he' : e < 61/100) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p/(first e p+e)+(1-p)/(second e p+e) ≤ 1 := by
  have hE : 0 < e := by linarith
  have hd : 0 ≤ weight e := by unfold weight; linarith
  have hdb : 0 ≤ 1-weight e := by unfold weight; linarith
  have hz : 0 ≤ 1-p := by linarith
  have ha : 0 < first e p+e := by
    unfold first
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hE.le hp) (mul_nonneg hd hz)) hE
  have hb : 0 < second e p+e := by
    unfold second
    exact add_pos_of_nonneg_of_pos (mul_nonneg hdb hz) hE
  have hfac := upper_factor heq p
  have hnonneg := mul_nonneg (coeff_pos he he').le (sq_nonneg (p-pivot e))
  have hnum : p*(second e p+e)+(1-p)*(first e p+e) ≤ (first e p+e)*(second e p+e) := by linarith
  calc
    _ = (p*(second e p+e)+(1-p)*(first e p+e))/((first e p+e)*(second e p+e)) := by
      field_simp [ha.ne',hb.ne']
    _ ≤ 1 := (div_le_iff₀ (mul_pos ha hb)).2 (by simpa using hnum)

theorem scalar_upper_attained {e : ℝ} (heq : 6*e^2-2*e-1=0)
    (he : 3/5 < e) (he' : e < 61/100) :
    let p := pivot e
    p/(first e p+e)+(1-p)/(second e p+e) = 1 := by
  dsimp only
  let p := pivot e
  obtain ⟨hp,hp'⟩ := pivot_interval he he'
  have hE : 0 < e := by linarith
  have hd : 0 ≤ weight e := by unfold weight; linarith
  have hdb : 0 ≤ 1-weight e := by unfold weight; linarith
  have hz : 0 ≤ 1-p := by linarith
  have ha : 0 < first e p+e := by
    unfold first
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hE.le hp) (mul_nonneg hd hz)) hE
  have hb : 0 < second e p+e := by
    unfold second
    exact add_pos_of_nonneg_of_pos (mul_nonneg hdb hz) hE
  have hfac := upper_factor heq p
  have hzero : p-pivot e=0 := by simp [p]
  rw [hzero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hfac
  change p/(first e p+e)+(1-p)/(second e p+e)=1
  calc
    _ = (p*(second e p+e)+(1-p)*(first e p+e))/((first e p+e)*(second e p+e)) := by
      field_simp [ha.ne',hb.ne']
    _ = 1 := (div_eq_iff (mul_pos ha hb).ne').2 (by linarith)

#print axioms scalar_upper_attained

theorem lower_factor {e : ℝ} (he : 6*e^2-2*e-1=0) (p : ℝ) :
    (e*(p+2)-p)^2-4*p*(1-p) = ((e-1)^2+4)*(p-pivot e)^2 := by
  unfold pivot
  linear_combination (4*(-6*e^2+29*e*p+116*p+125)/29^2)*he

noncomputable def lowerRatio (p : ℝ) : ℝ := (p+2*Real.sqrt (p*(1-p)))/(p+2)

theorem lowerRatio_le {e : ℝ} (heq : 6*e^2-2*e-1=0)
    (he : 3/5 < e) (he' : e < 61/100) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    lowerRatio p ≤ e := by
  have hA : 0 ≤ e*(p+2)-p := by nlinarith
  have hnonneg : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  have hs := Real.sq_sqrt hnonneg
  have hfac := lower_factor heq p
  have hq : 0 ≤ ((e-1)^2+4)*(p-pivot e)^2 := by positivity
  have hsq : (2*Real.sqrt (p*(1-p)))^2 ≤ (e*(p+2)-p)^2 := by nlinarith
  have hn : 0 ≤ 2*Real.sqrt (p*(1-p)) := by positivity
  have hle := (sq_le_sq₀ hn hA).mp hsq
  unfold lowerRatio
  exact (div_le_iff₀ (by linarith : 0 < p+2)).2 (by linarith)

theorem lowerRatio_attained {e : ℝ} (heq : 6*e^2-2*e-1=0)
    (he : 3/5 < e) (he' : e < 61/100) :
    lowerRatio (pivot e)=e := by
  let p := pivot e
  obtain ⟨hp,hp'⟩ := pivot_interval he he'
  have hA : 0 ≤ e*(p+2)-p := by nlinarith
  have hnonneg : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  have hs := Real.sq_sqrt hnonneg
  have hfac := lower_factor heq p
  unfold lowerRatio
  have hn : 0 ≤ 2*Real.sqrt (p*(1-p)) := by positivity
  have hs_eq : (2*Real.sqrt (p*(1-p)))^2 = (e*(p+2)-p)^2 := by
    have hzero : p-pivot e=0 := by simp [p]
    rw [hzero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hfac
    nlinarith
  have hlin : 2*Real.sqrt (p*(1-p)) = e*(p+2)-p :=
    le_antisymm ((sq_le_sq₀ hn hA).mp hs_eq.le) ((sq_le_sq₀ hA hn).mp hs_eq.ge)
  change (p+2*Real.sqrt (p*(1-p)))/(p+2)=e
  rw [hlin]
  exact (div_eq_iff (by linarith : p+2≠0)).2 (by ring)

theorem scalar_lower_optimal (C : ℝ) :
    (∀ p : ℝ, 0≤p → p≤1 → lowerRatio p ≤ C) ↔ err ≤ C := by
  obtain ⟨he,he'⟩ := err_interval
  constructor
  · intro h
    obtain ⟨hp,hp'⟩ := pivot_interval he he'
    have hw := h (pivot err) hp hp'
    rwa [lowerRatio_attained err_root he he'] at hw
  · intro h p hp hp'
    exact (lowerRatio_le err_root he he' p hp hp').trans h

theorem canonical_gap : err < (Real.sqrt 5-1)/2 := by
  have hs := Real.sqrt_nonneg (5:ℝ)
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hlow : 111/50 < Real.sqrt 5 := by nlinarith
  linarith [err_interval.2]

#print axioms err_root
#print axioms err_interval
#print axioms pivot_expr
#print axioms pivot_interval
#print axioms decoder_columns
#print axioms upper_factor
#print axioms coeff_pos
#print axioms scalar_upper
#print axioms lower_factor
#print axioms lowerRatio_le
#print axioms lowerRatio_attained
#print axioms scalar_lower_optimal
#print axioms canonical_gap
end BranchingCounterexample
