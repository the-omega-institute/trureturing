/- GID: D5/S3/Observer/Conditioning/BinaryRefreshPrediction
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/BinaryRefreshPrediction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Common stationary first and second click moments bound the diameter of all next predictions after a retain-or-redraw Bayes update. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.BinaryRefreshPrediction

/-- The mean and second raw moment of a click probability. -/
abbrev Moments := ℝ × ℝ

def admissible (p : Moments) := 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1^2 ≤ p.2 ∧ p.2 ≤ p.1

def evidence (bit : Bool) (p : Moments) := if bit then p.1 else 1-p.1

def joint (bit : Bool) (p : Moments) := if bit then p.2 else p.1-p.2

def mass (r : ℝ) (bit : Bool) (p h : Moments) :=
  (1-r)*evidence bit p + r*evidence bit h

def predict (r : ℝ) (bit : Bool) (p h : Moments) :=
  (1-r)*p.1 + r*((1-r)*joint bit p+r*joint bit h)/mass r bit p h

def capacity (r : ℝ) (bit : Bool) (p : Moments) := (1-r)*evidence bit p+r

def lower (r : ℝ) (bit : Bool) (p : Moments) :=
  (1-r)*p.1 + r*((1-r)*joint bit p)/capacity r bit p

private lemma likelihood_bounds (bit : Bool) (p : Moments) (hp : admissible p) :
    0 ≤ joint bit p ∧ joint bit p ≤ evidence bit p ∧ evidence bit p ≤ 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := hp
  cases bit
  · exact ⟨sub_nonneg.mpr hd,by dsimp [joint,evidence]; nlinarith [sq_nonneg (p.1-1)], by dsimp [evidence]; linarith⟩
  · exact ⟨(sq_nonneg p.1).trans hc,hd,hb⟩

private lemma interval (r : ℝ) (bit : Bool) (p h : Moments) (hp : admissible p)
    (hh : admissible h) (hr : 0 ≤ r) (hu : r ≤ 1) (pos : 0 < mass r bit p h) :
    lower r bit p ≤ predict r bit p h ∧
      predict r bit p h ≤ lower r bit p + r^2/capacity r bit p := by
  obtain ⟨pj,pe,pu⟩ := likelihood_bounds bit p hp
  obtain ⟨hj,he,hw⟩ := likelihood_bounds bit h hh
  have free : 0 ≤ 1-r := sub_nonneg.mpr hu
  have lecap : mass r bit p h ≤ capacity r bit p := by
    unfold mass capacity; gcongr; simpa using mul_le_mul_of_nonneg_left hw hr
  have cap := pos.trans_le lecap
  let N := (1-r)*joint bit p+r*joint bit h
  have low_nonneg := mul_nonneg free pj
  have raw : (1-r)*joint bit p ≤ N := by dsimp [N]; linarith [mul_nonneg hr hj]
  have low : (1-r)*joint bit p/capacity r bit p ≤ N/mass r bit p h :=
    (div_le_div_of_nonneg_left low_nonneg pos lecap).trans (div_le_div_of_nonneg_right raw pos.le)
  have diff : 0 ≤ (1-r)*(evidence bit p-joint bit p) := mul_nonneg free (sub_nonneg.mpr pe)
  have high : (1-r)*(evidence bit p-joint bit p) ≤ mass r bit p h-N := by
    unfold mass; dsimp [N]; nlinarith [mul_nonneg hr (sub_nonneg.mpr he)]
  have complement : (1-r)*(evidence bit p-joint bit p)/capacity r bit p ≤
      (mass r bit p h - N)/mass r bit p h :=
    (div_le_div_of_nonneg_left diff pos lecap).trans (div_le_div_of_nonneg_right high pos.le)
  have ub : N/mass r bit p h ≤ ((1-r)*joint bit p+r)/capacity r bit p := by
    rw [sub_div, div_self pos.ne'] at complement
    have split : ((1-r)*joint bit p+r)/capacity r bit p =
        1-(1-r)*(evidence bit p-joint bit p)/capacity r bit p := by
      field_simp [cap.ne']; unfold capacity; ring
    rw [split]; linarith
  unfold lower predict
  change (1-r)*p.1+r*((1-r)*joint bit p)/_ ≤ (1-r)*p.1+r*N/_ ∧
    (1-r)*p.1+r*N/_ ≤ (1-r)*p.1+r*((1-r)*joint bit p)/_+r^2/_
  constructor
  · simpa only [← mul_div_assoc] using add_le_add_right (mul_le_mul_of_nonneg_left low hr) ((1-r)*p.1)
  · have e := mul_le_mul_of_nonneg_left ub hr
    calc (1-r)*p.1+r*N/mass r bit p h ≤
          (1-r)*p.1+r*(((1-r)*joint bit p+r)/capacity r bit p) := by
            simpa only [← mul_div_assoc] using add_le_add_right e ((1-r)*p.1)
         _ = _ := by ring

/-- Every inherited history with positive evidence lies in one interval depending only
on the observed bit and the two stationary moments. Two such predictions differ by at
most the squared retention probability divided by the maximum possible bit mass. -/
theorem prediction_diameter (r : ℝ) (bit : Bool) (p : Moments) (hp : admissible p)
    (hr : 0 ≤ r) (hu : r ≤ 1) (pe : 0 < evidence bit p) :
    (∀ h : Moments, admissible h → 0 < mass r bit p h →
      lower r bit p ≤ predict r bit p h ∧
        predict r bit p h ≤ lower r bit p + r^2/capacity r bit p) ∧
    ∀ h k : Moments, admissible h → admissible k → 0 < mass r bit p h → 0 < mass r bit p k →
      |predict r bit p h-predict r bit p k| ≤ r^2/capacity r bit p ∧
      r^2/capacity r bit p ≤ r^2/evidence bit p := by
  refine ⟨fun h hh hm => interval r bit p h hp hh hr hu hm, ?_⟩
  intro h k hh hk ph pk
  have first := interval r bit p h hp hh hr hu ph
  have second := interval r bit p k hp hk hr hu pk
  refine ⟨abs_le.mpr ⟨by linarith [first.1,second.2],by linarith [first.2,second.1]⟩, ?_⟩
  apply div_le_div_of_nonneg_left (sq_nonneg r) pe
  have e := (likelihood_bounds bit p hp).2.2
  unfold capacity; nlinarith [mul_nonneg hr (sub_nonneg.mpr e)]

end D5.S3.Observer.Conditioning.BinaryRefreshPrediction
