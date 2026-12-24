/- GID: D5/S3/Analytic/Asymptotics/SpectralIncrementRatio
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralIncrementRatio
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adjacent finite spectral-loss increments have ordered band-edge ratios. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Three-point spectral increments

Compare adjacent increments of a finite cosine loss to the increments of
the band-edge loss. A derivative ratio gives the corresponding comparison
for any three ordered times, including intervals with a positive initial time.
-/

open Set
open scoped BigOperators

namespace SpectralIncrementRatio

private theorem sine_cross_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (t : ℝ) (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    0 ≤ r * Real.cos (r * t) * Real.sin t - Real.cos t * Real.sin (r * t) := by
  let W := fun s : ℝ => r * Real.cos (r * s) * Real.sin s - Real.cos s * Real.sin (r * s)
  have hW (s : ℝ) : HasDerivAt W ((1 - r ^ 2) * Real.sin (r * s) * Real.sin s) s := by
    have hc := (Real.hasDerivAt_cos (r * s)).comp s ((hasDerivAt_id s).const_mul r)
    have hs := (Real.hasDerivAt_sin (r * s)).comp s ((hasDerivAt_id s).const_mul r)
    have h := ((hc.const_mul r).mul (Real.hasDerivAt_sin s)).sub
      ((Real.hasDerivAt_cos s).mul hs)
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, mul_one]
      ring
  have hmono : MonotoneOn W (Icc 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro s _
      exact (hW s).continuousAt.continuousWithinAt
    · exact fun s _ => (hW s).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have h0 : 0 ≤ s := hs'.1
      have hpi : s ≤ Real.pi := hs'.2
      have hmul0 : 0 ≤ r * s := mul_nonneg hr0 h0
      have hmulpi : r * s ≤ Real.pi := by
        have h := mul_le_of_le_one_left h0 hr1
        linarith [Real.pi_pos]
      have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
      exact mul_nonneg (mul_nonneg hr2
        (Real.sin_nonneg_of_nonneg_of_le_pi hmul0 hmulpi))
        (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)
  have h := hmono (show (0 : ℝ) ∈ Icc 0 Real.pi by
    exact ⟨le_rfl, by positivity⟩) (show t ∈ Icc 0 Real.pi from ⟨ht0, htpi⟩) ht0
  simpa [W] using h

private theorem sine_ratio_monotone (r x y : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi) :
    Real.sin (r*x) / Real.sin x ≤ Real.sin (r*y) / Real.sin y := by
  let f := fun t : ℝ => Real.sin (r*t) / Real.sin t
  have hsin (t : ℝ) (ht : t ∈ Icc x y) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (hx.trans_le ht.1) (ht.2.trans_lt hy)
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt f
        ((r * Real.cos (r*t) * Real.sin t - Real.cos t * Real.sin (r*t)) / Real.sin t ^ 2) t := by
    have h := ((Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)).div
      (Real.hasDerivAt_sin t) (hsin t ht).ne'
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, mul_one]
      ring
  have hmono : MonotoneOn f (Icc x y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact div_nonneg (sine_cross_nonneg r hr0 hr1 t
        (hx.le.trans ht'.1) (ht'.2.trans hy.le)) (sq_nonneg _)
  exact hmono ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy

private theorem cosine_increment_ratio (v u s t : ℝ) (hv : |v| ≤ 1)
    (hu : 0 ≤ u) (hus : u < s) (hst : s < t) (ht : t ≤ Real.pi) :
    ((1 - Real.cos (s*v)) - (1 - Real.cos (u*v))) *
        ((1 - Real.cos t) - (1 - Real.cos s)) ≤
      ((1 - Real.cos (t*v)) - (1 - Real.cos (s*v))) *
        ((1 - Real.cos s) - (1 - Real.cos u)) := by
  let r := |v|
  have hr0 : 0 ≤ r := abs_nonneg _
  let F := fun x : ℝ => 1 - Real.cos (r*x)
  let D := fun x : ℝ => 1 - Real.cos x
  have hF (x : ℝ) : HasDerivAt F (r * Real.sin (r*x)) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub
      (((hasDerivAt_id x).const_mul r).cos)
    convert h using 1
    · rfl
    · simp
      ring
  have hD (x : ℝ) : HasDerivAt D (Real.sin x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
    convert h using 1
    simp
  have hstep (a b : ℝ) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
      ∃ z ∈ Ioo a b, (F b - F a)/(D b - D a) =
        r * (Real.sin (r*z)/Real.sin z) := by
    obtain ⟨z, hz, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      F (fun z => r * Real.sin (r*z)) hab
      (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => hF x)
      D Real.sin
      (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => hD x)
    have hzsin := Real.sin_pos_of_pos_of_lt_pi (ha.trans_lt hz.1) (hz.2.trans_le hb)
    have hDb : 0 < D b - D a := by
      dsimp only [D]
      linarith [Real.cos_lt_cos_of_nonneg_of_le_pi ha hb hab]
    refine ⟨z,hz,?_⟩
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hDb.ne' hzsin.ne').2
    simpa only [mul_comm] using h.symm
  obtain ⟨p,hp,hpEq⟩ := hstep u s hus hu (hst.le.trans ht)
  obtain ⟨q,hq,hqEq⟩ := hstep s t hst (hu.trans hus.le) ht
  have hrat : (F s - F u)/(D s - D u) ≤ (F t - F s)/(D t - D s) := by
    rw [hpEq,hqEq]
    exact mul_le_mul_of_nonneg_left (sine_ratio_monotone r p q hr0 hv
      (hu.trans_lt hp.1) (hp.2.le.trans hq.1.le) (hq.2.trans_le ht)) hr0
  have hcos (x : ℝ) (hx : 0 ≤ x) : Real.cos (x*v) = Real.cos (r*x) := by
    rw [← Real.cos_abs (x*v),abs_mul,abs_of_nonneg hx]
    congr 1
    exact mul_comm _ _
  rw [hcos u hu,hcos s (hu.trans hus.le),hcos t (hu.trans (hus.trans hst).le)]
  exact (div_le_div_iff₀
    (show 0 < D s - D u by
      dsimp only [D]
      linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hu (hst.le.trans ht) hus])
    (show 0 < D t - D s by
      dsimp only [D]
      linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (hu.trans hus.le) ht hst])).1 hrat

private theorem finite_increment_ratio {ι : Type*} [Fintype ι]
    (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, |v i| ≤ 1)
    (u s t : ℝ) (hu : 0 ≤ u) (hus : u < s) (hst : s < t) (ht : t ≤ Real.pi) :
    let D := fun x : ℝ => 1 - Real.cos x
    let L := fun x : ℝ => ∑ i, w i * (1 - Real.cos (x * v i))
    (L s - L u) * (D t - D s) ≤ (L t - L s) * (D s - D u) := by
  dsimp only
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul, mul_assoc]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (cosine_increment_ratio (v i) u s t (hv i) hu hus hst ht) (hw i)

private theorem strict_exp_chord (a u s t : ℝ) (ha : 0 < a)
    (hus : u < s) (hst : s < t) :
    let A := fun x : ℝ => 1 - Real.exp (-a*x)
    let r := (s-u)/(t-u)
    A u < A t ∧ (1-r)*A u + r*A t < A s := by
  let A := fun x : ℝ => 1 - Real.exp (-a*x)
  let r := (s-u)/(t-u)
  have ht : 0 < t-u := sub_pos.mpr (hus.trans hst)
  have hr0 : 0 < r := div_pos (sub_pos.mpr hus) ht
  have hr1 : r < 1 := (div_lt_one ht).2 (by linarith)
  have hr := div_mul_cancel₀ (s-u) ht.ne'
  have ht' : -a*t < -a*u := mul_lt_mul_of_neg_left (hus.trans hst) (by linarith)
  have harg : (1-r)*(-a*u)+r*(-a*t) = -a*s := by
    change r * (t-u) = s-u at hr
    calc
      _ = -a*(u+r*(t-u)) := by ring
      _ = _ := by rw [hr]; ring
  have h := strictConvexOn_exp.2
    (show (-a*u) ∈ (univ : Set ℝ) by simp)
    (show (-a*t) ∈ (univ : Set ℝ) by simp)
    ht'.ne' (sub_pos.mpr hr1) hr0 (show (1-r)+r=1 by ring)
  simp only [smul_eq_mul] at h
  rw [harg] at h
  change A u < A t ∧ (1-r)*A u+r*A t < A s
  constructor
  · exact sub_lt_sub_left (Real.exp_lt_exp.mpr ht') _
  · dsimp only [A]
    linarith

/-- The ratios of consecutive spectral-loss increments to band-edge increments
are ordered. The same comparison applies to finite survival probabilities
in the half-angle window. When the band-edge increment fraction is at most the
elapsed-time fraction, a three-point contrast separates affine spectral and
exponential probability readouts. -/
theorem spectral_increment_ratio {ι : Type*} [Fintype ι]
    (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, |v i| ≤ 1) :
    (∀ u s t : ℝ, 0 ≤ u → u < s → s < t → t ≤ Real.pi →
      let D := fun x : ℝ => 1 - Real.cos x
      let L := fun x : ℝ => ∑ i, w i * (1 - Real.cos (x*v i))
      (L s - L u)*(D t - D s) ≤ (L t - L s)*(D s - D u)) ∧
    ((∑ i, w i = 1) → ∀ u s t : ℝ, 0 ≤ u → u < s → s < t → t ≤ Real.pi/2 →
      let D := fun x : ℝ => 1 - Real.cos (2*x)
      let P := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
        (∑ i, w i * Real.sin (x*v i))^2)
      let c := (D s - D u)/(D t - D u)
      let r := (s-u)/(t-u)
      (P s - P u)*(D t - D s) ≤ (P t - P s)*(D s - D u) ∧
      ∀ a bC bM gainC gainM ρ : ℝ, 0 < a → 0 ≤ gainC → 0 < gainM →
        c ≤ ρ → ρ ≤ r →
        let A := fun x : ℝ => 1 - Real.exp (-a*x)
        let fC := fun x : ℝ => bC + gainC * P x
        let fM := fun x : ℝ => bM + gainM * A x
        let contrast := fun f : ℝ → ℝ => f s - ρ*f t - (1-ρ)*f u
        contrast fC ≤ 0 ∧ 0 < contrast fM) := by
  refine ⟨finite_increment_ratio w v hw hv, ?_⟩
  intro hw1 u s t hu hus hst ht
  let D := fun x : ℝ => 1 - Real.cos (2*x)
  let P := fun x : ℝ => 1 - ((∑ i, w i * Real.cos (x*v i))^2 +
    (∑ i, w i * Real.sin (x*v i))^2)
  let c := (D s - D u)/(D t - D u)
  let r := (s-u)/(t-u)
  let W := fun p : ι × ι => w p.1 * w p.2
  let V := fun p : ι × ι => (v p.1-v p.2)/2
  have hW (p : ι × ι) : 0 ≤ W p := mul_nonneg (hw p.1) (hw p.2)
  have hV (p : ι × ι) : |V p| ≤ 1 := by
    have h1 := abs_le.mp (hv p.1)
    have h2 := abs_le.mp (hv p.2)
    apply abs_le.mpr
    constructor <;> dsimp only [V] <;> linarith
  obtain ⟨hpair, _, _, _, _⟩ :=
    SpectralProbabilityMinimax.spectral_probability_minimax w v hw hw1 hv
  have hPairDef (x : ℝ) : P x = ∑ i, ∑ j, w i * w j * (1 - Real.cos (x*(v i-v j))) :=
    hpair x
  have hrep (x : ℝ) : (∑ p, W p * (1 - Real.cos ((2*x)*V p))) = P x := by
    rw [hPairDef, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [W,V]
    rw [show (2*x)*((v i-v j)/2)=x*(v i-v j) by ring]
  have hprob : (P s - P u)*(D t - D s) ≤ (P t - P s)*(D s - D u) := by
    have h := finite_increment_ratio W V hW hV (2*u) (2*s) (2*t)
      (by linarith) (by linarith) (by linarith) (by linarith)
    dsimp only at h
    rw [hrep, hrep, hrep] at h
    exact h
  refine ⟨hprob, ?_⟩
  intro a bC bM gainC gainM ρ ha hgC hgM hρc hρr
  let A := fun x : ℝ => 1 - Real.exp (-a*x)
  let fC := fun x : ℝ => bC + gainC * P x
  let fM := fun x : ℝ => bM + gainM * A x
  let contrast := fun f : ℝ → ℝ => f s - ρ*f t - (1-ρ)*f u
  have hd : 0 < D t - D u := by
    dsimp only [D]
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2*u by linarith)
      (show 2*t ≤ Real.pi by linarith) (show 2*u < 2*t by linarith)]
  have hPc : P s - P u ≤ c*(P t - P u) := by
    change _ ≤ ((D s-D u)/(D t-D u))*(P t-P u)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).2
    linarith
  have hPmono : P u ≤ P t := by
    rw [hPairDef, hPairDef]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
    have habs : |v i-v j| ≤ 2 := by
      have hi := abs_le.mp (hv i)
      have hj := abs_le.mp (hv j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax : |t * (v i-v j)| ≤ Real.pi := by
      rw [abs_mul, abs_of_nonneg (hu.trans (hus.trans hst).le)]
      have := mul_le_mul_of_nonneg_left habs (hu.trans (hus.trans hst).le)
      linarith
    have hle : |u * (v i-v j)| ≤ |t * (v i-v j)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (hu.trans (hus.trans hst).le)]
      exact mul_le_mul_of_nonneg_right (hus.trans hst).le (abs_nonneg _)
    apply sub_le_sub_left _ 1
    rw [← Real.cos_abs (t*(v i-v j)), ← Real.cos_abs (u*(v i-v j))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hmax hle
  have hPC : P s - P u ≤ ρ*(P t-P u) :=
    hPc.trans (mul_le_mul_of_nonneg_right hρc (sub_nonneg.mpr hPmono))
  obtain ⟨hAmono, hAchord⟩ := strict_exp_chord a u s t ha hus hst
  change A u < A t at hAmono
  change (1-r)*A u + r*A t < A s at hAchord
  have hAineq : ρ*(A t-A u) < A s-A u := by
    have hle := mul_le_mul_of_nonneg_right hρr (sub_nonneg.mpr hAmono.le)
    linarith
  change contrast fC ≤ 0 ∧ 0 < contrast fM
  constructor
  · have h := mul_nonpos_of_nonneg_of_nonpos hgC (sub_nonpos.mpr hPC)
    dsimp only [contrast,fC]
    linarith
  · have h := mul_pos hgM (sub_pos.mpr hAineq)
    dsimp only [contrast,fM]
    linarith

end SpectralIncrementRatio
