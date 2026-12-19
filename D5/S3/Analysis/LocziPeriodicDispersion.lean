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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The periodic string potential inequality

A classical periodic potential with second derivative at most one satisfies a
one-sided interpolation bound. Its application to the normalized string uses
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
private theorem slope_sq_le {v p d : ℝ → ℝ} {a b : ℝ}
    (hv : ∀ x, HasDerivAt v (p x) x) (hp : ∀ x, HasDerivAt p (d x) x)
    (ha : p a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < p x) (hd : ∀ x, d x ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo a b) : p x ^ 2 ≤ 2 * (v x - v a) := by
  have hder (y : ℝ) : HasDerivAt (fun y => p y ^ 2 - 2 * v y)
      (2 * p y * (d y - 1)) y := by
    convert ((hp y).pow 2).sub ((hv y).const_mul 2) using 1
    ring
  have hanti : AntitoneOn (fun y => p y ^ 2 - 2 * v y) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun y _ => (hder y).continuousAt.continuousWithinAt)
    · intro y _
      exact (hder y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hder y).deriv]
      rw [interior_Icc] at hy
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity [hpos y hy]) (sub_nonpos.mpr (hd y))
  have := hanti ⟨le_rfl, hx.1.le.trans hx.2.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
  change p x ^ 2 - 2 * v x ≤ p a ^ 2 - 2 * v a at this
  rw [ha] at this
  nlinarith

/-- The linearized energy inequality on a single increasing interval. -/
private theorem increasing_interval {v p d : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hv : ∀ x, HasDerivAt v (p x) x) (hp : ∀ x, HasDerivAt p (d x) x)
    (ha : p a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < p x) (hd : ∀ x, d x ≤ 1)
    (ht : 0 ≤ t) :
    0 ≤ ∫ x in a..b, 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2 := by
  let m := v a
  let q (x : ℝ) := Real.sqrt (2 * (v x - m))
  let P (s : ℝ) := (5 * m ^ 2 + t ^ 2) * s + (5 * m - 2 * t) * s ^ 3 / 3 + s ^ 5 / 4
  let g (x : ℝ) := 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2
  let F (x : ℝ) := ∫ y in a..x, g y
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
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
      have hslope : p x ^ 2 ≤ 2 * (v x - m) := slope_sq_le hv hp ha hpos hd hx
      have hrad : 0 < 2 * (v x - m) := (sq_pos_of_pos hpx).trans_le hslope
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

private theorem nonzero_interval {v p d : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hv : ∀ x, HasDerivAt v (p x) x) (hp : ∀ x, HasDerivAt p (d x) x)
    (ha : p a = 0) (hb : p b = 0) (hne : ∀ x ∈ Ioo a b, p x ≠ 0)
    (hd : ∀ x, d x ≤ 1) (ht : 0 ≤ t) :
    0 ≤ ∫ x in a..b, 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2 := by
  by_cases hpos : ∀ x ∈ Ioo a b, 0 < p x
  · exact increasing_interval hab hv hp ha hpos hd ht
  push Not at hpos
  obtain ⟨y, hy, hpy⟩ := hpos
  have hpy' : p y < 0 := lt_of_le_of_ne hpy (hne y hy)
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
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
  have hp' (x : ℝ) : HasDerivAt (fun y => -p (-y)) (d (-x)) x := by
    simpa [Function.comp_def, Pi.neg_def] using ((hp (-x)).comp x (hflip x)).neg
  have hleft : -(p (-(-b))) = 0 := by simp [hb]
  have hpos' (x : ℝ) (hx : x ∈ Ioo (-b) (-a)) : 0 < -p (-x) := by
    exact neg_pos.mpr (hneg (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have h := increasing_interval (neg_lt_neg hab) hv' hp' hleft hpos' (fun x => hd (-x)) ht
  have hreflect := intervalIntegral.integral_comp_sub_left
    (a := -b) (b := -a) (fun x => 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2) 0
  rw [← (by simpa only [zero_sub, neg_neg] using hreflect :
    (∫ x in -b..-a, 5 * v (-x) ^ 2 - 2 * t * p (-x) ^ 2 + t ^ 2) =
      ∫ x in a..b, 5 * v x ^ 2 - 2 * t * p x ^ 2 + t ^ 2)]
  simpa only [neg_sq] using h

/-- Differentiating a periodic function preserves its period. -/
private theorem periodic_of_hasDerivAt {f p : ℝ → ℝ} (hfper : Function.Periodic f 1)
    (hf : ∀ x, HasDerivAt f (p x) x) : Function.Periodic p 1 := by
  intro x
  have hshift : HasDerivAt (fun y => f (y + 1)) (p (x + 1)) x := by
    simpa [Function.comp_def] using (hf (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  rw [hfper.funext] at hshift
  exact hshift.unique (hf x)

/-- The full-period estimate needs only a classical upper bound on the second
derivative. No mean condition on the potential is used here. -/
private theorem energy_sq_le {v p d : ℝ → ℝ} (hvper : Function.Periodic v 1)
    (hv : ∀ x, HasDerivAt v (p x) x) (hp : ∀ x, HasDerivAt p (d x) x)
    (hd : ∀ x, d x ≤ 1) :
    (∫ x in (0 : ℝ)..1, p x ^ 2) ^ 2 ≤ 5 * ∫ x in (0 : ℝ)..1, v x ^ 2 := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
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
      (fun c e hce hc he hne => nonzero_interval hce hv hp hc he hne hd hA)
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

/-- Integration by parts identifies the energy with the weighted potential mean. -/
private theorem energy_eq_weighted_mean {w v p : ℝ → ℝ} (hw : Continuous w)
    (hvper : Function.Periodic v 1) (hv : ∀ x, HasDerivAt v (p x) x)
    (hp : ∀ x, HasDerivAt p (1 - w x) x) (hvmean : ∫ x in (0 : ℝ)..1, v x = 0) :
    (∫ x in (0 : ℝ)..1, p x ^ 2) = ∫ x in (0 : ℝ)..1, w x * v x := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hpper := periodic_of_hasDerivAt hvper hv
  have hfun (x : ℝ) : HasDerivAt (fun y => v y * p y)
      (p x ^ 2 + (v x - w x * v x)) x := by
    convert (hv x).mul (hp x) using 1
    ring
  have hPint : IntervalIntegrable (fun x => p x ^ 2) volume 0 1 :=
    (hpc.pow 2).intervalIntegrable _ _
  have hWVint : IntervalIntegrable (fun x => w x * v x) volume 0 1 :=
    (hw.mul hvc).intervalIntegrable _ _
  have hVint : IntervalIntegrable v volume 0 1 := hvc.intervalIntegrable _ _
  have hi : ∫ x in (0 : ℝ)..1, p x ^ 2 + (v x - w x * v x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hfun x)
      (hPint.add (hVint.sub hWVint))]
    have hv01 : v 1 = v 0 := by simpa using hvper 0
    have hp01 : p 1 = p 0 := by simpa using hpper 0
    rw [hv01, hp01, sub_self]
  rw [intervalIntegral.integral_add hPint (hVint.sub hWVint),
    intervalIntegral.integral_sub hVint hWVint, hvmean] at hi
  linarith

/-- The weighted variance identity and its strict form on a nonconstant period. -/
private theorem weighted_variance {w v : ℝ → ℝ} (hw : Continuous w) (hv : Continuous v)
    (hwpos : ∀ x, 0 < w x) (hwmass : ∫ x in (0 : ℝ)..1, w x = 1) :
    let A := ∫ x in (0 : ℝ)..1, w x * v x
    let C := ∫ x in (0 : ℝ)..1, w x * v x ^ 2
    A ^ 2 ≤ C ∧ ((∃ x ∈ Icc (0 : ℝ) 1, v x ≠ A) → A ^ 2 < C) := by
  dsimp only
  let A := ∫ x in (0 : ℝ)..1, w x * v x
  let C := ∫ x in (0 : ℝ)..1, w x * v x ^ 2
  let g (x : ℝ) := w x * (v x - A) ^ 2
  have hgc : Continuous g := hw.mul ((hv.sub continuous_const).pow 2)
  have hnonneg (x : ℝ) : 0 ≤ g x := mul_nonneg (hwpos x).le (sq_nonneg _)
  have hvar : ∫ x in (0 : ℝ)..1, g x = C - A ^ 2 := by
    have h₁ : Continuous (fun x => w x * v x ^ 2) := hw.mul (hv.pow 2)
    have h₂ : Continuous (fun x => (2 * A) * (w x * v x)) :=
      continuous_const.mul (hw.mul hv)
    have h₃ : Continuous (fun x => A ^ 2 * w x) := continuous_const.mul hw
    have harg (x : ℝ) : g x = w x * v x ^ 2 - (2 * A) * (w x * v x) + A ^ 2 * w x := by
      dsimp [g]
      ring
    simp_rw [harg]
    have h₁₂ : IntervalIntegrable (fun x => w x * v x ^ 2 - (2 * A) * (w x * v x))
        volume 0 1 := (h₁.sub h₂).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h₁₂ (h₃.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (h₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hwmass]
    change C - 2 * A * A + A ^ 2 * 1 = C - A ^ 2
    ring
  change A ^ 2 ≤ C ∧ ((∃ x ∈ Icc (0 : ℝ) 1, v x ≠ A) → A ^ 2 < C)
  constructor
  · have h : 0 ≤ ∫ x in (0 : ℝ)..1, g x :=
      intervalIntegral.integral_nonneg zero_le_one (fun x _ => hnonneg x)
    rw [hvar] at h
    linarith
  · rintro ⟨x, hx, hne⟩
    have h := intervalIntegral.integral_pos zero_lt_one hgc.continuousOn (fun x _ => hnonneg x)
      ⟨x, hx, mul_pos (hwpos x) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
    rw [hvar] at h
    linarith

/-- Conjecture 11.14 in the normalized string coordinate, using the two
acoustic coefficient identities of Lóczi and Ketcheson, Remark 13.5. The
potential and its derivative are classical functions on the full real line. -/
theorem result {w v p : ℝ → ℝ} (hw : Continuous w) (hwpos : ∀ x, 0 < w x)
    (hwmass : ∫ x in (0 : ℝ)..1, w x = 1) (hvper : Function.Periodic v 1)
    (hvmean : ∫ x in (0 : ℝ)..1, v x = 0)
    (hv : ∀ x, HasDerivAt v (p x) x) (hp : ∀ x, HasDerivAt p (1 - w x) x)
    (r₁ r₂ : ℝ)
    (hr₁ : r₁ = -(∫ x in (0 : ℝ)..1, p x ^ 2))
    (hr₂ : r₂ = 2 * (∫ x in (0 : ℝ)..1, p x ^ 2) ^ 2 -
      3 * (∫ x in (0 : ℝ)..1, v x ^ 2) - ∫ x in (0 : ℝ)..1, w x * v x ^ 2) :
    r₂ ≤ (2 / 5) * r₁ ^ 2 := by
  have hAB := energy_sq_le hvper hv hp (fun x => by linarith [hwpos x])
  have hA := energy_eq_weighted_mean hw hvper hv hp hvmean
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  obtain ⟨hC, hCstrict⟩ := weighted_variance hw hvc hwpos hwmass
  rw [hr₁, hr₂, neg_sq]
  by_cases hnonconstant : ∃ x ∈ Icc (0 : ℝ) 1, v x ≠ (∫ y in (0 : ℝ)..1, w y * v y)
  · have hC' := hCstrict hnonconstant
    rw [← hA] at hC'
    exact le_of_lt (by linarith)
  · rw [← hA] at hC
    linarith

#print axioms result

end D5.S3.Analysis.LocziPeriodicDispersion
