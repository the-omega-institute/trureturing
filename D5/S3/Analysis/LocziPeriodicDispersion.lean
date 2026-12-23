/- GID: D5/S3/Analysis/LocziPeriodicDispersion
   generality: I
   mirror-B: D5/B/S3/Analysis/LocziPeriodicDispersion
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The string potential bound gives the Lóczi–Ketcheson dispersion inequality. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The periodic string potential inequality

A periodic potential whose slope satisfies a one-sided bound obeys a
full-period interpolation inequality. Its application to the normalized string uses
the coefficient identities supplied by Lóczi and Ketcheson, Remark 13.5.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace D5.S3.Analysis.LocziPeriodicDispersion

private theorem primitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ z in a..y, f z) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- On an increasing interval the slope is bounded by the slope of the
unit-curvature parabola started at its left endpoint. -/
private theorem slope_sq_le {v p : ℝ → ℝ} {a b : ℝ}
    (hv : ∀ x, HasDerivAt v (p x) x) (hpc : Continuous p)
    (ha : p a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < p x)
    (hslope : ∀ s t : ℝ, s ≤ t → p t - p s ≤ t - s)
    {x : ℝ} (hx : x ∈ Ioo a b) : p x ^ 2 ≤ 2 * (v x - v a) := by
  let c := x - p x
  have hac : a ≤ c := by linarith [hslope a x hx.1.le, ha]
  have hcx : c ≤ x := by linarith [hpos x hx]
  have hmono : MonotoneOn v (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y _ => (hv y).continuousAt.continuousWithinAt)
    · exact fun y _ => (hv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hv y).deriv]
      exact (hpos y hy).le
  have hvc := hmono ⟨le_rfl, hx.1.le.trans hx.2.le⟩ ⟨hac, hcx.trans hx.2.le⟩ hac
  have hline : Continuous (fun s : ℝ => s - c) := continuous_id.sub continuous_const
  have harea := intervalIntegral.integral_mono_on hcx
    (hline.intervalIntegrable (μ := volume) c x) (hpc.intervalIntegrable c x) (fun s hs => by
      dsimp [c]
      linarith [hslope s x hs.2])
  have hparabola (s : ℝ) : HasDerivAt (fun s : ℝ => (s - c) ^ 2 / 2) (s - c) s := by
    convert (((hasDerivAt_id s).sub_const c).pow 2).div_const 2 using 1
    · rfl
    · change s - c = 2 * (s - c) ^ 1 * 1 / 2
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hparabola s)
    (hline.intervalIntegrable c x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hv s)
      (hpc.intervalIntegrable c x)] at harea
  have hxc : x - c = p x := by dsimp [c]; ring
  rw [hxc, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] at harea
  linarith

/-- The linearized energy inequality on a single increasing interval. -/
private theorem increasing_interval {v p : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hv : ∀ x, HasDerivAt v (p x) x) (hpc : Continuous p)
    (ha : p a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < p x)
    (hslope : ∀ s t : ℝ, s ≤ t → p t - p s ≤ t - s)
    (ht : 0 ≤ t) :
    0 ≤ ∫ x in a..b, 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2 := by
  let m := v a
  let q (x : ℝ) := Real.sqrt (2 * (v x - m))
  let P (s : ℝ) := (5 * m ^ 2 + t ^ 2) * s + (5 * m - 2 * t) * s ^ 3 / 3 + s ^ 5 / 4
  let g (x : ℝ) := 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2
  let F (x : ℝ) := ∫ y in a..x, g y
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hqc : Continuous q := (continuous_const.mul (hvc.sub continuous_const)).sqrt
  have hgc : Continuous g :=
    ((continuous_const.mul (hvc.pow 2)).sub (continuous_const.mul (hpc.pow 2))).add
      continuous_const
  have hF (x : ℝ) : HasDerivAt F (g x) x := primitive_hasDerivAt hgc a x
  have hP (s : ℝ) : HasDerivAt P
      (5 * (m + s ^ 2 / 2) ^ 2 - 2 * t * s ^ 2 + t ^ 2) s := by
    convert (((hasDerivAt_id s).const_mul (5 * m ^ 2 + t ^ 2)).add
      ((((hasDerivAt_id s).pow 3).const_mul (5 * m - 2 * t)).div_const 3)).add
      (((hasDerivAt_id s).pow 5).div_const 4) using 1
    · funext y
      simp only [P, Pi.add_apply, id_eq, Pi.pow_apply]
    · simp only [id_eq]
      ring
  have hPnonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ P s := by
    calc
      0 ≤ 5 * s * (m + s ^ 2 / 6) ^ 2 + s * (t - s ^ 2 / 3) ^ 2 := by positivity
      _ = P s := by dsimp [P]; ring
  have hmono : MonotoneOn (fun x => F x - P (q x)) (Icc a b) := by
    have hcont : Continuous (fun x => F x - P (q x)) :=
      (continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt).sub
        ((continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt).comp hqc)
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont.continuousOn
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hpx := hpos x hx
      have hsquare : p x ^ 2 ≤ 2 * (v x - m) := slope_sq_le hv hpc ha hpos hslope hx
      have hrad : 0 < 2 * (v x - m) := (sq_pos_of_pos hpx).trans_le hsquare
      have hqx : 0 < q x := Real.sqrt_pos.2 hrad
      have hsq : q x ^ 2 = 2 * (v x - m) := Real.sq_sqrt hrad.le
      have hle : p x ≤ q x := by
        apply le_of_sq_le_sq _ hqx.le
        rwa [hsq]
      have hq : HasDerivAt q (p x / q x) x := by
        convert (((hv x).sub_const m).const_mul 2).sqrt hrad.ne' using 1
        change p x / q x = 2 * p x / (2 * q x)
        field_simp [hqx.ne']
      have hder : HasDerivAt (fun y => F y - P (q y)) _ x :=
        (hF x).sub ((hP (q x)).comp x hq)
      first
      | exact hder.differentiableAt.differentiableWithinAt
      | rw [hder.deriv]
        have hvx : m + q x ^ 2 / 2 = v x := by linarith
        rw [hvx]
        have hfrac : p x / q x ≤ 1 := (div_le_one hqx).2 hle
        have hm : 0 ≤ (5 * v x ^ 2 + t ^ 2) * (1 - p x / q x) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hfrac)
        have hn : 0 ≤ (2 * t * p x) * (q x - p x) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hle)
        have hcancel : q x ^ 2 * (p x / q x) = q x * p x := by
          field_simp [hqx.ne']
        dsimp [g]
        linear_combination hm + hn - 2 * t * hcancel
  have h := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have hqa : q a = 0 := by simp [q, m]
  have hPa : P 0 = 0 := by simp [P]
  have hFa : F a = 0 := intervalIntegral.integral_same
  change F a - P (q a) ≤ F b - P (q b) at h
  rw [hqa, hPa, hFa, sub_zero] at h
  exact (hPnonneg (Real.sqrt_nonneg _)).trans (by linarith)

/-- Glue interval inequalities across the entire zero set. The compact minimum
argument also applies when the turning points accumulate. -/
private theorem nonneg_integral_across_zeros {p g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : Continuous p) (hg : Continuous g) (ha : p a = 0) (hb : p b = 0)
    (hzero : ∀ x, p x = 0 → 0 ≤ g x)
    (hgap : ∀ c e : ℝ, c < e → p c = 0 → p e = 0 →
      (∀ x ∈ Ioo c e, p x ≠ 0) → 0 ≤ ∫ x in c..e, g x) :
    0 ≤ ∫ x in a..b, g x := by
  by_contra! h
  let ε := -(∫ x in a..b, g x) / (2 * (b - a))
  have hε : 0 < ε := div_pos (neg_pos.mpr h) (by linarith)
  let F (x : ℝ) := (∫ y in a..x, g y) + ε * (x - a)
  have hF (x : ℝ) : HasDerivAt F (g x + ε) x := by
    simpa [F, Pi.add_def] using
      (primitive_hasDerivAt hg a x).add (((hasDerivAt_id x).sub_const a).const_mul ε)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hFa : F a = 0 := by simp [F]
  have hFb : F b < F a := by
    rw [hFa]
    dsimp [F, ε]
    rw [show (-(∫ x in a..b, g x) / (2 * (b - a))) * (b - a) =
        -(∫ x in a..b, g x) / 2 by field_simp [sub_ne_zero.mpr hab.ne']]
    linarith
  let Z : Set ℝ := {x | p x = 0}
  have hZ : IsClosed Z := isClosed_eq hp continuous_const
  obtain ⟨z, hz, hzmin⟩ := (isCompact_Icc.inter_right hZ).exists_isMinOn
    (show (Icc a b ∩ Z).Nonempty from ⟨a, ⟨le_rfl, hab.le⟩, ha⟩) hFc.continuousOn
  have hza : a < z := by
    have hzle := hzmin (show b ∈ Icc a b ∩ Z from ⟨⟨hab.le, le_rfl⟩, hb⟩)
    exact lt_of_le_of_ne hz.1.1 (by rintro rfl; exact (hzle.trans_lt hFb).false)
  have hpos : {x : ℝ | 0 < g x + ε} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (hg.add continuous_const)).mem_nhds
      (show 0 < g z + ε from add_pos_of_nonneg_of_pos (hzero z hz.2) hε)
  obtain ⟨l, r, ⟨hl, hr⟩, hnear⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpos
  let c := (max a l + z) / 2
  have hmax : max a l < z := max_lt hza hl
  have hmid : max a l < c := by dsimp [c]; linarith
  have hac : a ≤ c := (le_max_left a l).trans hmid.le
  have hcl : l < c := (le_max_right a l).trans_lt hmid
  have hcz : c < z := by dsimp [c]; linarith
  have hstrict : StrictMonoOn F (Icc c z) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hFc.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hF x).deriv]
    exact hnear ⟨hcl.trans hx.1, hx.2.trans hr⟩
  have hright : ∀ x ∈ Ioo c z, p x ≠ 0 := by
    intro x hx hxzero
    have hmin := hzmin (show x ∈ Icc a b ∩ Z from
      ⟨⟨hac.trans hx.1.le, hx.2.le.trans hz.1.2⟩, hxzero⟩)
    exact (hmin.trans_lt (hstrict ⟨hx.1.le, hx.2.le⟩ ⟨hcz.le, le_rfl⟩ hx.2)).false
  obtain ⟨u, hu, humax⟩ := (isCompact_Icc.inter_right hZ).exists_isMaxOn
    (show (Icc a c ∩ Z).Nonempty from ⟨a, ⟨le_rfl, hac⟩, ha⟩)
    continuous_id.continuousOn
  have huz : u < z := hu.1.2.trans_lt hcz
  have hbetween : ∀ x ∈ Ioo u z, p x ≠ 0 := by
    intro x hx hxzero
    rcases le_or_gt x c with hxc | hxc
    · have hxu := humax (show x ∈ Icc a c ∩ Z from ⟨⟨hu.1.1.trans hx.1.le, hxc⟩, hxzero⟩)
      exact (hx.1.trans_le hxu).false
    · exact hright x ⟨hxc, hx.2⟩ hxzero
  have hzle := hzmin (show u ∈ Icc a b ∩ Z from
    ⟨⟨hu.1.1, huz.le.trans hz.1.2⟩, hu.2⟩)
  have hcomp := hgap u z huz hu.2 hz.2 hbetween
  have hadd : (∫ y in a..u, g y) + (∫ y in u..z, g y) = ∫ y in a..z, g y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a u) (hg.intervalIntegrable u z)
  change (∫ y in a..z, g y) + ε * (z - a) ≤ (∫ y in a..u, g y) + ε * (u - a) at hzle
  have hinc := mul_pos hε (sub_pos.mpr huz)
  linarith

private theorem nonzero_interval {v p : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hv : ∀ x, HasDerivAt v (p x) x) (hpc : Continuous p)
    (ha : p a = 0) (hb : p b = 0) (hne : ∀ x ∈ Ioo a b, p x ≠ 0)
    (hslope : ∀ s t : ℝ, s ≤ t → p t - p s ≤ t - s) (ht : 0 ≤ t) :
    0 ≤ ∫ x in a..b, 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2 := by
  by_cases hpos : ∀ x ∈ Ioo a b, 0 < p x
  · exact increasing_interval hab hv hpc ha hpos hslope ht
  push Not at hpos
  obtain ⟨y, hy, hpy⟩ := hpos
  have hpy' : p y < 0 := lt_of_le_of_ne hpy (hne y hy)
  have hneg : ∀ x ∈ Ioo a b, p x < 0 := by
    intro x hx
    by_contra! hpx
    have hpx' : 0 < p x := lt_of_le_of_ne hpx (hne x hx).symm
    have himage := ((isPreconnected_Ioo : IsPreconnected (Ioo a b)).image p
      hpc.continuousOn).ordConnected
    obtain ⟨z, hz, hpz⟩ := himage.out (show p y ∈ p '' Ioo a b from ⟨y, hy, rfl⟩)
      (show p x ∈ p '' Ioo a b from ⟨x, hx, rfl⟩) (show (0 : ℝ) ∈ Icc (p y) (p x) from
        ⟨hpy'.le, hpx'.le⟩)
    exact hne z hz hpz
  have hflip (x : ℝ) : HasDerivAt (fun y : ℝ => -y) (-1) x :=
    (hasDerivAt_id x).neg
  have hv' (x : ℝ) : HasDerivAt (fun y => v (-y)) (-p (-x)) x := by
    simpa [Function.comp_def] using (hv (-x)).comp x (hflip x)
  have hpc' : Continuous (fun y => -p (-y)) := (hpc.comp continuous_neg).neg
  have hslope' (s t : ℝ) (hst : s ≤ t) : -p (-t) - -p (-s) ≤ t - s := by
    linarith [hslope (-t) (-s) (neg_le_neg hst)]
  have hleft : -(p (-(-b))) = 0 := by simp [hb]
  have hpos' (x : ℝ) (hx : x ∈ Ioo (-b) (-a)) : 0 < -p (-x) := by
    exact neg_pos.mpr (hneg (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have h := increasing_interval (neg_lt_neg hab) hv' hpc' hleft hpos' hslope' ht
  simpa only [neg_sq, intervalIntegral.integral_comp_neg
    (f := fun x => 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2), neg_neg] using h

/-- Differentiating a periodic function preserves its period. -/
private theorem periodic_of_hasDerivAt {f p : ℝ → ℝ} (hfper : Function.Periodic f 1)
    (hf : ∀ x, HasDerivAt f (p x) x) : Function.Periodic p 1 := by
  intro x
  have hshift : HasDerivAt (fun y => f (y + 1)) (p (x + 1)) x := by
    simpa [Function.comp_def] using (hf (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  rw [hfper.funext] at hshift
  exact hshift.unique (hf x)

/-- The full-period estimate from the one-sided bound on increments of the slope. -/
private theorem energy_sq_le {v p : ℝ → ℝ} (hvper : Function.Periodic v 1)
    (hv : ∀ x, HasDerivAt v (p x) x) (hpc : Continuous p)
    (hslope : ∀ s t : ℝ, s ≤ t → p t - p s ≤ t - s) :
    (∫ x in (0 : ℝ)..1, p x ^ 2) ^ 2 ≤ 5 * ∫ x in (0 : ℝ)..1, v x ^ 2 := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hpper := periodic_of_hasDerivAt hvper hv
  obtain ⟨a, _, ha⟩ := exists_hasDerivAt_eq_zero zero_lt_one hvc.continuousOn
    (by simpa using (hvper 0).symm) (fun x _ => hv x)
  have hb : p (a + 1) = 0 := (hpper a).trans ha
  let A := ∫ x in (0 : ℝ)..1, p x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg (p x))
  let g (x : ℝ) := 5 * v x ^ 2 - 2 * A * p x ^ 2 + A ^ 2
  have hgc : Continuous g :=
    ((continuous_const.mul (hvc.pow 2)).sub (continuous_const.mul (hpc.pow 2))).add
      continuous_const
  have hgper : Function.Periodic g 1 := by
    intro x
    simp only [g, hvper x, hpper x]
  have hgzero (x : ℝ) (hz : p x = 0) : 0 ≤ g x := by
    simp only [g, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    positivity
  have hg : 0 ≤ ∫ x in a..(a + 1), g x :=
    nonneg_integral_across_zeros (by linarith) hpc hgc ha hb hgzero
      (fun c e hce hc he hne => nonzero_interval hce hv hpc hc he hne hslope hA)
  rw [hgper.intervalIntegral_add_eq a 0, zero_add] at hg
  have hi₁ : IntervalIntegrable (fun x => 5 * v x ^ 2) volume 0 1 :=
    (continuous_const.mul (hvc.pow 2)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x => 2 * A * p x ^ 2) volume 0 1 :=
    (continuous_const.mul (hpc.pow 2)).intervalIntegrable _ _
  dsimp [g] at hg
  rw [intervalIntegral.integral_add (hi₁.sub hi₂) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hg
  simp only [sub_zero, one_smul] at hg
  change 0 ≤ 5 * (∫ x in (0 : ℝ)..1, v x ^ 2) - 2 * A * A + A ^ 2 at hg
  change A ^ 2 ≤ _
  nlinarith

private theorem locallyIntegrable_interval {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private theorem absolutelyContinuous_of_primitive {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hg : ∀ x, g x - g a = ∫ y in a..x, f y) :
    AbsolutelyContinuousOnInterval g a b := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ => g a) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have hprimitive := hf.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  refine (hconst.fun_add hprimitive).congr ?_
  intro x _
  dsimp
  linarith [hg x]

/-- Integration by parts identifies the energy with the weighted potential mean. -/
private theorem energy_eq_weighted_mean {w v p : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 1) (hpc : Continuous p)
    (hvper : Function.Periodic v 1) (hv : ∀ x, HasDerivAt v (p x) x)
    (hp : ∀ b, p b - p 0 = ∫ x in (0 : ℝ)..b, 1 - w x)
    (hpd : ∀ᵐ x ∂volume, HasDerivAt p (1 - w x) x)
    (hvmean : ∫ x in (0 : ℝ)..1, v x = 0) :
    (∫ x in (0 : ℝ)..1, p x ^ 2) = ∫ x in (0 : ℝ)..1, w x * v x := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hpper := periodic_of_hasDerivAt hvper hv
  have hVac : AbsolutelyContinuousOnInterval v 0 1 :=
    absolutelyContinuous_of_primitive (hpc.intervalIntegrable 0 1) fun b =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x)
        (hpc.intervalIntegrable 0 b)).symm
  have hPac : AbsolutelyContinuousOnInterval p 0 1 :=
    absolutelyContinuous_of_primitive ((continuous_const.intervalIntegrable 0 1).sub hw) hp
  have hi := hVac.integral_deriv_mul_eq_sub hPac
  have heq : (∫ x in (0 : ℝ)..1, deriv v x * p x + v x * deriv p x) =
      ∫ x in (0 : ℝ)..1, p x ^ 2 + (v x - w x * v x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hpd] with x hx _
    rw [(hv x).deriv, hx.deriv]
    ring
  have hPint : IntervalIntegrable (fun x => p x ^ 2) volume 0 1 :=
    (hpc.pow 2).intervalIntegrable _ _
  have hWVint := hw.mul_continuousOn hvc.continuousOn
  have hVint := hvc.intervalIntegrable (μ := volume) 0 1
  have hv01 : v 1 = v 0 := by simpa using hvper 0
  have hp01 : p 1 = p 0 := by simpa using hpper 0
  rw [heq, hv01, hp01, sub_self, intervalIntegral.integral_add hPint (hVint.sub hWVint),
    intervalIntegral.integral_sub hVint hWVint, hvmean] at hi
  linarith

/-- The weighted variance identity and its strict form on a nonconstant period. -/
private theorem weighted_variance {w v : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    (hv : Continuous v) (hwpos : ∀ᵐ x ∂volume, 0 < w x)
    (hwmass : ∫ x in (0 : ℝ)..1, w x = 1) :
    let A := ∫ x in (0 : ℝ)..1, w x * v x
    let C := ∫ x in (0 : ℝ)..1, w x * v x ^ 2
    A ^ 2 ≤ C ∧ (A ^ 2 = C → EqOn v (fun _ => A) (Icc 0 1)) := by
  dsimp only
  let A := ∫ x in (0 : ℝ)..1, w x * v x
  let C := ∫ x in (0 : ℝ)..1, w x * v x ^ 2
  let g (x : ℝ) := w x * (v x - A) ^ 2
  have hgi : IntervalIntegrable g volume 0 1 :=
    hw.mul_continuousOn ((hv.sub continuous_const).pow 2).continuousOn
  have hnonneg : 0 ≤ᵐ[volume] g := by
    filter_upwards [hwpos] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  have hvar : ∫ x in (0 : ℝ)..1, g x = C - A ^ 2 := by
    have h₁ : IntervalIntegrable (fun x => w x * v x ^ 2) volume 0 1 :=
      hw.mul_continuousOn (hv.pow 2).continuousOn
    have h₂ := (hw.mul_continuousOn hv.continuousOn).const_mul (2 * A)
    have h₃ := hw.const_mul (A ^ 2)
    have harg (x : ℝ) : g x = w x * v x ^ 2 - (2 * A) * (w x * v x) + A ^ 2 * w x := by
      dsimp [g]
      ring
    simp_rw [harg]
    rw [intervalIntegral.integral_add (h₁.sub h₂) h₃,
      intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hwmass]
    change C - 2 * A * A + A ^ 2 * 1 = C - A ^ 2
    ring
  change A ^ 2 ≤ C ∧ (A ^ 2 = C → EqOn v (fun _ => A) (Icc 0 1))
  constructor
  · have h := intervalIntegral.integral_nonneg_of_ae zero_le_one hnonneg
    rw [hvar] at h
    linarith
  · intro heq
    have hzero : (∫ x in (0 : ℝ)..1, g x) = 0 := by rw [hvar, heq, sub_self]
    have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (ae_restrict_of_ae hnonneg) hgi).mp hzero
    have hvc : v =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun _ => A := by
      filter_upwards [hz, ae_restrict_of_ae (s := Ioc (0 : ℝ) 1) hwpos] with x hx hpos
      change w x * (v x - A) ^ 2 = 0 at hx
      have hsq := (mul_eq_zero.mp hx).resolve_left hpos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hvc
    exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hvc hv.continuousOn continuousOn_const

/-- The Lóczi–Ketcheson bound in the normalized string coordinate, using the
coefficient formulas of Remark 13.5. The primitive law includes densities
with jumps, and equality holds exactly at unit density almost everywhere. -/
theorem result {w v p : ℝ → ℝ} (hw : LocallyIntegrable w volume)
    (hwpos : ∀ᵐ x ∂volume, 0 < w x)
    (hvper : Function.Periodic v 1)
    (hvmean : ∫ x in (0 : ℝ)..1, v x = 0)
    (hv : ∀ x, HasDerivAt v (p x) x)
    (hp : ∀ a b : ℝ, p b - p a = ∫ x in a..b, 1 - w x)
    (r₁ r₂ : ℝ)
    (hr₁ : r₁ = -(∫ x in (0 : ℝ)..1, p x ^ 2))
    (hr₂ : r₂ = 2 * (∫ x in (0 : ℝ)..1, p x ^ 2) ^ 2 -
      3 * (∫ x in (0 : ℝ)..1, v x ^ 2) - ∫ x in (0 : ℝ)..1, w x * v x ^ 2) :
    r₂ ≤ (2 / 5) * r₁ ^ 2 ∧ (r₂ = (2 / 5) * r₁ ^ 2 ↔ w =ᵐ[volume] fun _ => 1) := by
  have hf : LocallyIntegrable (fun x => 1 - w x) volume :=
    (locallyIntegrable_const (1 : ℝ)).sub hw
  have heqp : p = fun b => p 0 + ∫ x in (0 : ℝ)..b, 1 - w x :=
    funext fun b => by linarith [hp 0 b]
  have hpc : Continuous p := by
    rw [heqp]
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (locallyIntegrable_interval hf) 0)
  have hpd : ∀ᵐ x ∂volume, HasDerivAt p (1 - w x) x := by
    rw [heqp]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf] with x hx
    exact (hx 0).const_add (p 0)
  have hslope (s t : ℝ) (hst : s ≤ t) : p t - p s ≤ t - s := by
    have h : 0 ≤ ∫ x in s..t, w x :=
      intervalIntegral.integral_nonneg_of_ae hst (hwpos.mono fun _ hx => hx.le)
    rw [hp, intervalIntegral.integral_sub (continuous_const.intervalIntegrable s t)
      (locallyIntegrable_interval hw s t), intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  have hwint := locallyIntegrable_interval hw 0 1
  have hp01 : p 1 = p 0 := by simpa using periodic_of_hasDerivAt hvper hv 0
  have hwmass : ∫ x in (0 : ℝ)..1, w x = 1 := by
    have hzero : (∫ x in (0 : ℝ)..1, 1 - w x) = 0 :=
      (hp 0 1).symm.trans (sub_eq_zero.mpr hp01)
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) hwint,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hAB := energy_sq_le hvper hv hpc hslope
  have hA := energy_eq_weighted_mean hwint hpc hvper hv (hp 0) hpd hvmean
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  obtain ⟨hC, hCeq⟩ := weighted_variance hwint hvc hwpos hwmass
  have hC' := hC
  rw [← hA] at hC'
  rw [hr₁, hr₂, neg_sq]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have heqC : (∫ x in (0 : ℝ)..1, w x * v x) ^ 2 = ∫ x in (0 : ℝ)..1, w x * v x ^ 2 := by
      rw [← hA]
      linarith
    have heqv := hCeq heqC
    have hvconst : v = fun _ => ∫ x in (0 : ℝ)..1, w x * v x := by
      funext x
      have hx : Int.fract x ∈ Icc (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      rw [← show v (Int.fract x) = v x by
        simpa only [Int.fract, mul_one] using hvper.sub_int_mul_eq (x := x) ⌊x⌋]
      exact heqv hx
    have hpzero : p = 0 := by
      funext x
      have h := hv x
      rw [hvconst] at h
      exact h.unique (hasDerivAt_const x _)
    filter_upwards [hpd] with x hx
    rw [hpzero] at hx
    exact (sub_eq_zero.mp (hx.unique (hasDerivAt_const x (0 : ℝ)))).symm
  · intro hwone
    have hpconst (x : ℝ) : p x = p 0 := by
      have hi : (∫ y in (0 : ℝ)..x, 1 - w y) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [hwone] with y hy _
        exact sub_eq_zero.mpr hy.symm
      exact sub_eq_zero.mp ((hp 0 x).trans hi)
    have hp0 : p 0 = 0 := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x)
        (hpc.intervalIntegrable 0 1)
      have hv01 : v 1 = v 0 := by simpa using hvper 0
      simpa [hpconst, hv01, intervalIntegral.integral_const] using hi
    have hpzero (x : ℝ) : p x = 0 := (hpconst x).trans hp0
    have hvconst (x : ℝ) : v x = v 0 :=
      is_const_of_deriv_eq_zero (fun y => (hv y).differentiableAt)
        (fun y => (hv y).deriv.trans (hpzero y)) x 0
    have hv0 : v 0 = 0 := by simpa [hvconst, intervalIntegral.integral_const] using hvmean
    have hvzero (x : ℝ) : v x = 0 := (hvconst x).trans hv0
    simp [hpzero, hvzero]

#print axioms result

end D5.S3.Analysis.LocziPeriodicDispersion
