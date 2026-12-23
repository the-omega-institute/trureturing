/- GID: D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockReadoutBox
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first paired clock commands admit an exact fit criterion for a closed readout box. -/

module
public import D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The attainable means form a strip bounded by the endpoint rays and the unit-mass response. -/

set_option autoImplicit false

public section

open Real Set Finset
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
open D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability

namespace D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox

noncomputable section

private def responseRatio (d t : ℝ) := sinh (t + d) / sinh t

private def upper (J d x : ℝ) :=
  min (responseRatio d d * x) (cosh d * x + sinh d * sqrt (J^2 + x^2))

private theorem slope_anti (d : ℝ) (hd : 0 < d) :
    AntitoneOn (responseRatio d) (Ioi 0) := by
  intro t ht u hu htu
  apply (div_le_div_iff₀ (sinh_pos_iff.mpr hu) (sinh_pos_iff.mpr ht)).2
  have hdet : sinh (t + d) * sinh u - sinh (u + d) * sinh t =
      sinh d * sinh (u - t) := by
    rw [sinh_add t d, sinh_add u d, sinh_sub]
    ring
  have hn := mul_nonneg (sinh_nonneg_iff.mpr hd.le)
    (sinh_nonneg_iff.mpr (sub_nonneg.mpr htu))
  linarith

private theorem upper_mono {J d : ℝ} (hd : 0 < d) :
    MonotoneOn (upper J d) (Ici 0) := by
  intro x hx y hy hxy
  have hratio : 0 ≤ responseRatio d d := div_nonneg
    (sinh_nonneg_iff.mpr (by linarith)) (sinh_nonneg_iff.mpr hd.le)
  have hsquare : x^2 ≤ y^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
  unfold upper
  exact min_le_min (mul_le_mul_of_nonneg_left hxy hratio) (add_le_add
    (mul_le_mul_of_nonneg_left hxy (cosh_pos d).le)
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (sinh_pos_iff.mpr hd).le))

/-- At a fixed first mean, the admissible second means form a closed interval. -/
private theorem point_iff {J d : ℝ} (hJ : 0 < J) (hd : 0 < d) (x y : ℝ) :
    (∃ t ∈ Icc d (3*d), ∃ p ∈ Icc (0 : ℝ) 1,
      x = p * (J * sinh t) ∧ y = p * (J * sinh (t+d))) ↔
    x ∈ Icc 0 (J * sinh (3*d)) ∧ responseRatio d (3*d) * x ≤ y ∧ y ≤ upper J d x := by
  have htpos {t : ℝ} (ht : t ∈ Icc d (3*d)) : 0 < t := hd.trans_le ht.1
  have hxrange {t p : ℝ} (ht : t ∈ Icc d (3*d)) (hp : p ∈ Icc (0 : ℝ) 1) :
      p * (J * sinh t) ∈ Icc 0 (J * sinh (3*d)) := by
    have h := mul_nonneg hJ.le (sinh_pos_iff.mpr (htpos ht)).le
    exact ⟨mul_nonneg hp.1 h,
      (mul_le_of_le_one_left h hp.2).trans
        (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr ht.2) hJ.le)⟩
  have hray {t p : ℝ} (ht : 0 < t) :
      responseRatio d t * (p * (J * sinh t)) = p * (J * sinh (t+d)) := by
    unfold responseRatio
    field_simp [(sinh_pos_iff.mpr ht).ne']
  have hv {t p : ℝ} (ht : t ∈ Icc d (3*d)) (hp : p ∈ Icc (0 : ℝ) 1) :
      p * (J * sinh (t+d)) ≤ upper J d (p * (J * sinh t)) := by
    have hleft := mul_le_mul_of_nonneg_right
      (slope_anti d hd hd (htpos ht) ht.1) (hxrange ht hp).1
    rw [hray (htpos ht)] at hleft
    have hmass : 0 ≤ p * J := mul_nonneg hp.1 hJ.le
    have hmass' : p * J ≤ J := mul_le_of_le_one_left hJ.le hp.2
    have hp2 : (p * J)^2 ≤ J^2 := by
      nlinarith [mul_nonneg hmass (sub_nonneg.mpr hmass')]
    have hsq : (p * J * cosh t)^2 ≤ J^2 + (p * (J * sinh t))^2 := by
      nlinarith only [hp2, (cosh_sq_sub_sinh_sq t), mul_nonneg hmass hmass,
        congrArg (fun z : ℝ => (p * J)^2 * z) (cosh_sq_sub_sinh_sq t)]
    have hsqrt := (Real.le_sqrt (mul_nonneg hmass (cosh_pos t).le)
      (by positivity : 0 ≤ J^2 + (p * (J * sinh t))^2)).2 hsq
    exact le_min hleft (by
      rw [sinh_add]
      calc
        _ = cosh d * (p * (J * sinh t)) + sinh d * (p * J * cosh t) := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hsqrt (sinh_pos_iff.mpr hd).le) _)
  constructor
  · rintro ⟨t, ht, p, hp, rfl, rfl⟩
    have hlower := mul_le_mul_of_nonneg_right
      (slope_anti d hd (htpos ht) (by linarith : 0 < 3*d) ht.2) (hxrange ht hp).1
    rw [hray (htpos ht)] at hlower
    exact ⟨hxrange ht hp, hlower, hv ht hp⟩
  · rintro ⟨hx, hlower, hupper⟩
    by_cases hx0 : x = 0
    · subst x
      have hy : y = 0 := le_antisymm (hupper.trans (by unfold upper; simp)) (by simpa using hlower)
      exact ⟨d, ⟨le_rfl, by linarith⟩, 0, ⟨le_rfl, by norm_num⟩, by simp, by simp [hy]⟩
    let w := arsinh (x / J)
    let t0 := max d w
    have hw : J * sinh w = x := by
      simp [w, sinh_arsinh, mul_div_cancel₀ _ hJ.ne']
    have hW : w ≤ 3*d := by
      apply sinh_le_sinh.mp
      apply le_of_mul_le_mul_left ?_ hJ
      simpa only [hw] using hx.2
    have ht0 : t0 ∈ Icc d (3*d) :=
      ⟨le_max_left _ _, max_le (by linarith) hW⟩
    have ht0x : x ≤ J * sinh t0 := by
      rw [← hw]
      exact mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (le_max_right _ _)) hJ.le
    have hYT : y ≤ responseRatio d t0 * x := by
      by_cases hW' : w ≤ d
      · simpa only [t0, max_eq_left hW'] using hupper.trans (min_le_left _ _)
      · have ht : t0 = w := max_eq_right (le_of_not_ge hW')
        have hwpos : 0 < w := ht ▸ htpos ht0
        have hsq : (J * cosh w)^2 = J^2+x^2 := by
          rw [← hw]
          linear_combination J^2 * (cosh_sq_sub_sinh_sq w)
        have hroot : sqrt (J^2+x^2) = J * cosh w := by
          rw [← hsq, sqrt_sq (mul_nonneg hJ.le (cosh_pos w).le)]
        have hidentity : responseRatio d w * x = cosh d * x + sinh d * sqrt (J^2+x^2) := by
          rw [hroot, ← hw]
          have h := hray (p := 1) hwpos
          rw [one_mul, one_mul] at h
          rw [h, sinh_add]
          ring
        rw [ht, hidentity]
        exact hupper.trans (min_le_right _ _)
    have hcont : ContinuousOn (fun t => responseRatio d t * x) (Icc t0 (3*d)) := by
      unfold responseRatio
      fun_prop (disch := intro t ht; exact (sinh_pos_iff.mpr (hd.trans_le (ht0.1.trans ht.1))).ne')
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' ht0.2 hcont ⟨hlower, hYT⟩
    have htd : t ∈ Icc d (3*d) := ⟨ht0.1.trans ht.1, ht.2⟩
    have hden : 0 < J * sinh t := mul_pos hJ (sinh_pos_iff.mpr (htpos htd))
    have hxle : x ≤ J * sinh t := ht0x.trans
      (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr ht.1) hJ.le)
    let p := x / (J * sinh t)
    have hpx : p * (J * sinh t) = x := div_mul_cancel₀ _ hden.ne'
    refine ⟨t, htd, p, ⟨div_nonneg hx.1 hden.le, (div_le_one hden).2 hxle⟩, hpx.symm, ?_⟩
    rw [← hray (htpos htd), hpx]
    exact hty.symm


private theorem box_iff {J d : ℝ} (hJ : 0 < J) (hd : 0 < d)
    (xl xh yl yh : ℝ) (hy : yl ≤ yh) :
    let a := max 0 xl
    let q := min (J * sinh (3*d)) xh
    (∃ t ∈ Icc d (3*d), ∃ p ∈ Icc (0 : ℝ) 1,
      p * (J * sinh t) ∈ Icc xl xh ∧ p * (J * sinh (t+d)) ∈ Icc yl yh) ↔
    a ≤ q ∧ responseRatio d (3*d) * a ≤ yh ∧ yl ≤ upper J d q := by
  dsimp only
  let a := max 0 xl
  let q := min (J * sinh (3*d)) xh
  let c := responseRatio d (3*d)
  have hzero : 0 ≤ a := le_max_left _ _
  have hc : 0 < c :=
    div_pos (sinh_pos_iff.mpr (by linarith)) (sinh_pos_iff.mpr (by linarith))
  constructor
  · rintro ⟨t, ht, p, hp, hx, hy'⟩
    let x := p * (J * sinh t)
    let y := p * (J * sinh (t+d))
    have ⟨hcap, hlow, hup⟩ := (point_iff hJ hd x y).1 ⟨t, ht, p, hp, rfl, rfl⟩
    have hax : a ≤ x := max_le hcap.1 hx.1
    have hxq : x ≤ q := le_min hcap.2 hx.2
    exact ⟨hax.trans hxq,
      (mul_le_mul_of_nonneg_left hax hc.le).trans (hlow.trans hy'.2),
      hy'.1.trans (hup.trans (upper_mono hd hcap.1 (hcap.1.trans hxq) hxq))⟩
  · rintro ⟨haq, hly, hyq⟩
    -- Choose the largest first mean whose lower endpoint does not exceed the second upper bound.
    let x := min q (yh / c)
    let y := max yl (c * x)
    have hax : a ≤ x := le_min haq ((le_div_iff₀ hc).2 (by
      rw [mul_comm]
      exact hly))
    have hx0 : 0 ≤ x := hzero.trans hax
    have hxq : x ≤ q := min_le_left _ _
    have hxc : x ≤ J * sinh (3*d) := hxq.trans (min_le_left _ _)
    have hlow : c * x ≤ upper J d x := by
      let p := x / (J * sinh (3*d))
      have hden := mul_pos hJ (sinh_pos_iff.mpr (by linarith : 0 < 3*d))
      have hp : p ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx0 hden.le, (div_le_one hden).2 hxc⟩
      have hpx : p * (J * sinh (3*d)) = x := div_mul_cancel₀ _ hden.ne'
      have hpy : p * (J * sinh (3*d+d)) = c * x := by
        unfold c responseRatio
        rw [← hpx]
        field_simp [(sinh_pos_iff.mpr (by linarith : 0 < 3*d)).ne']
      exact ((point_iff hJ hd x (c*x)).1
        ⟨3*d, ⟨by linarith, le_rfl⟩, p, hp, hpx.symm, hpy.symm⟩).2.2
    have hy' : y ≤ upper J d x := by
      apply max_le _ hlow
      rcases le_total q (yh/c) with h|h
      · simpa only [x, min_eq_left h] using hyq
      · have heq : c * x = yh := by
          rw [show x = yh/c from min_eq_right h]
          exact mul_div_cancel₀ _ hc.ne'
        exact hy.trans (heq ▸ hlow)
    have hyh : y ≤ yh := max_le hy (by
      have hxdiv : x ≤ yh/c := min_le_right _ _
      simpa [mul_comm] using (le_div_iff₀ hc).1 hxdiv)
    rcases (point_iff hJ hd x y).2 ⟨⟨hx0,hxc⟩, le_max_right _ _, hy'⟩ with
      ⟨t,ht,p,hp,hpx,hpy⟩
    refine ⟨t,ht,p,hp,?_,?_⟩
    · rw [← hpx]
      exact ⟨(le_max_right 0 xl).trans hax, hxq.trans (min_le_right _ _)⟩
    · rw [← hpy]
      exact ⟨le_max_left _ _, hyh⟩

/-- Upper second mean for the given scaled radius and first mean. -/
@[expose] def upperReadout (dx : ℝ × ℝ) : ℝ :=
  let (d, x) := dx
  let J := log 2 / sqrt 2
  min (sinh (2 * d) / sinh d * x)
    (cosh d * x + sinh d * sqrt (J ^ 2 + x ^ 2))

/-- Exact fit of the paired readout box while only the first cell is active. -/
theorem first_activation_box_iff {n : ℕ} (rate : Fin (n + 2) → ℝ)
    (b xl xh yl yh : ℝ) (hb : 0 < b) (hs : 0 < rate 0)
    (hgap : ∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0)
    (hy : yl ≤ yh) :
    let J := log 2 / sqrt 2
    let d := rate 0 * b
    let a := max 0 xl
    let q := min (J * sinh (3 * d)) xh
    let c := sinh (4 * d) / sinh (3 * d)
    (∃ u, |u| ≤ b ∧ ∃ r : Fin 2 → ℝ,
      r 0 ∈ Icc xl xh ∧ r 1 ∈ Icc yl yh ∧ Fits (firstColumns rate b u) r 0) ↔
    a ≤ q ∧ c * a ≤ yh ∧ yl ≤ upperReadout (d, q) := by
  dsimp only
  let J := log 2 / sqrt 2
  let d := rate 0 * b
  let t (u : ℝ) := rate 0 * (2 * b + u)
  have hJ : 0 < J := div_pos (log_pos (by norm_num)) (sqrt_pos.2 (by norm_num))
  have hd : 0 < d := mul_pos hs hb
  have hx (u : ℝ) (hu : |u| ≤ b) :
      firstColumns rate b u 0 0 = J * sinh (t u) := by
    simpa [J,t] using first_column rate b u hb hu hs 0
  have hz (u : ℝ) (hu : |u| ≤ b) :
      firstColumns rate b u 0 1 = J * sinh (t u + d) := by
    simpa [J,t,d] using first_column rate b u hb hu hs 1
  have hread (u : ℝ) (hu : |u| ≤ b) (p : Fin (n+2) → ℝ) (i : Fin 2) :
      weightedReadout (firstColumns rate b u) p i = p 0 * firstColumns rate b u 0 i := by
    apply Finset.sum_eq_single 0
    · intro j _ hj
      have ha : 0 < activation rate j := by
        have ha0 : 0 < activation rate 0 := div_pos log_positive hs
        linarith [hgap j hj]
      have hp : 0 < rate j := by
        by_contra! hnonpos
        exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos log_positive.le hnonpos)) ha
      rw [another_column rate b u hb hu j i hp (hgap j hj), mul_zero]
    · simp
  have bridge :
      (∃ u, |u| ≤ b ∧ ∃ r : Fin 2 → ℝ,
        r 0 ∈ Icc xl xh ∧ r 1 ∈ Icc yl yh ∧ Fits (firstColumns rate b u) r 0) ↔
      (∃ z ∈ Icc d (3*d), ∃ p ∈ Icc (0 : ℝ) 1,
        p * (J * sinh z) ∈ Icc xl xh ∧ p * (J * sinh (z+d)) ∈ Icc yl yh) := by
    constructor
    · rintro ⟨u,hu,r,hrx,hry,p,hpn,hps,hfit⟩
      have hi := abs_le.mp hu
      have htt : t u ∈ Icc d (3*d) := by
        constructor
        · exact mul_le_mul_of_nonneg_left (by linarith [hi.1]) hs.le
        · calc
            t u ≤ rate 0 * (3*b) := mul_le_mul_of_nonneg_left (by linarith [hi.2]) hs.le
            _ = 3*d := by dsimp [d]; ring
      have hmass : p 0 ∈ Icc (0 : ℝ) 1 := ⟨hpn 0, by
        rw [← hps]
        exact Finset.single_le_sum (fun j _ => hpn j) (Finset.mem_univ 0)⟩
      have hfit' (i : Fin 2) : p 0 * firstColumns rate b u 0 i = r i := by
        have h := sub_eq_zero.mp (abs_nonpos_iff.mp (hfit i))
        simpa only [hread u hu p i] using h
      refine ⟨t u, htt, p 0, hmass, ?_, ?_⟩
      · rwa [← hx u hu, hfit' 0]
      · rwa [← hz u hu, hfit' 1]
    · rintro ⟨z,hz',p,hp,hrx,hry⟩
      let u := z / rate 0 - 2 * b
      have htu : t u = z := by
        dsimp [t,u]
        field_simp
        ring
      have hdiv : z / rate 0 ∈ Icc b (3*b) := by
        constructor
        · exact (le_div_iff₀ hs).2 (by simpa [d, mul_comm] using hz'.1)
        · apply (div_le_iff₀ hs).2
          calc
            z ≤ 3*d := hz'.2
            _ = 3*b*rate 0 := by dsimp [d]; ring
      have hu : |u| ≤ b := abs_le.mpr ⟨by dsimp [u]; linarith [hdiv.1], by dsimp [u]; linarith [hdiv.2]⟩
      -- The first cell carries p, and the second cell is dormant.
      let table (j : Fin (n+2)) :=
        (if j = 0 then p else 0) + (if j = 1 then 1-p else 0)
      have htable0 : table 0 = p := by simp [table]
      have htablen (j) : 0 ≤ table j := by
        unfold table
        split_ifs <;> linarith [hp.1, hp.2]
      have htable1 : ∑ j, table j = 1 := by simp [table, Finset.sum_add_distrib]
      let r := weightedReadout (firstColumns rate b u) table
      refine ⟨u,hu,r,?_,?_,table,htablen,htable1,fun i => by simp [r]⟩
      · simpa only [r, hread u hu table 0, htable0, hx u hu, htu] using hrx
      · simpa only [r, hread u hu table 1, htable0, hz u hu, htu] using hry
  rw [bridge]
  simpa only [responseRatio, upperReadout, upper,
    show 3*d+d = 4*d by ring, show d+d = 2*d by ring] using box_iff hJ hd xl xh yl yh hy

end

end D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
