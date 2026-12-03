/- GID: D5/S3/Geometry/ProbabilityTransport/ClockMidpointTolerance
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockMidpointTolerance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp tolerance of the first-activation midpoint and its two interval certificates. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
import all D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The same two fixed response rows admit a sharp error threshold with two interval witnesses. -/

set_option autoImplicit false

public section

open Real Set
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
open D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
open scoped BigOperators

namespace D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance

noncomputable section

private theorem sinh_det (d t s : ℝ) :
    sinh s * sinh (t + d) - sinh (s + d) * sinh t = sinh d * sinh (s - t) := by
  rw [Real.sinh_sub, Real.sinh_add t d, Real.sinh_add s d]
  ring

private def first (g t : ℝ) : ℝ := g * sinh t
private def second (g d t : ℝ) : ℝ := g * sinh (t + d)
private def sumRead (g d t : ℝ) : ℝ := first g t + second g d t

private theorem sum_mono {g d : ℝ} (hg : 0 < g) : StrictMono (sumRead g d) := by
  intro t s h
  exact add_lt_add (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr h) hg)
    (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr (by linarith)) hg)

private theorem split (g d : ℝ) (hg : 0 < g) (hd : 0 < d) :
    ∃! z : ℝ, z ∈ Ioo (2 * d) (3 * d) ∧ sumRead g d z =
      cosh d * sumRead g d (2 * d) := by
  let S := sumRead g d
  have hm : StrictMono S := sum_mono hg
  have hc : 1 < cosh d := Real.one_lt_cosh.mpr hd.ne'
  have havg : (S d + S (3 * d)) / 2 = cosh d * S (2 * d) := by
    dsimp only [S, sumRead, first, second]
    have a := midpoint_sinh d (2 * d)
    have b := midpoint_sinh d (2 * d + d)
    rw [show 2 * d-d = d by ring, show 2 * d+d = 3 * d by ring] at a
    rw [show 2 * d+d-d = d+d by ring, show 2 * d+d+d = 3 * d+d by ring] at b
    linear_combination (norm := ring) g * a + g * b
  have hs : 0 < S (2 * d) := by
    apply add_pos <;> exact mul_pos hg (Real.sinh_pos_iff.mpr (by linarith))
  have hlo : S (2 * d) < cosh d * S (2 * d) := lt_mul_of_one_lt_left hs hc
  have hhi : cosh d * S (2 * d) < S (3 * d) := by
    rw [← havg]
    linarith [hm (show d < 3 * d by linarith)]
  have hcont : Continuous S := by
    unfold S sumRead first second
    fun_prop
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc (show 2 * d ≤ 3 * d by linarith)
    hcont.continuousOn (show cosh d * S (2 * d) ∈ Icc (S (2 * d)) (S (3 * d))
      from ⟨hlo.le,hhi.le⟩)
  refine ⟨z, ⟨⟨hm.lt_iff_lt.mp (heq ▸ hlo), hm.lt_iff_lt.mp (heq ▸ hhi)⟩, heq⟩, ?_⟩
  intro w hw
  exact hm.injective (hw.2.trans heq.symm)

private theorem split_gap (g d z : ℝ) (hg : 0 < g) (hd : 0 < d) (hz : 2 * d < z)
    (hsum : sumRead g d z = cosh d * sumRead g d (2 * d)) :
    0 < cosh d * second g d (2 * d) - second g d z := by
  let X := first g
  let Y := second g d
  let rx := cosh d * X (2 * d)
  let ry := cosh d * Y (2 * d)
  let m := ry - Y z
  have hsum' : X z + Y z = rx + ry := by
    change X z + Y z = cosh d * (X (2 * d) + Y (2 * d)) at hsum
    simpa [rx, ry, mul_add] using hsum
  have hdet : X z * ry - Y z * rx =
      cosh d * (g^2 * (sinh d * sinh (z - 2 * d))) := by
    dsimp [X, Y, rx, ry, first, second]
    linear_combination (norm := ring) cosh d * g^2 * sinh_det d (2 * d) z
  have hdet_pos : 0 < X z * ry - Y z * rx := by
    rw [hdet]
    exact mul_pos (Real.cosh_pos _) (mul_pos (pow_pos hg _) (mul_pos
      (Real.sinh_pos_iff.mpr hd) (Real.sinh_pos_iff.mpr (sub_pos.mpr hz))))
  have hfac : X z * ry - Y z * rx = (X z + Y z) * m := by
    dsimp [m]
    linear_combination (norm := ring) Y z * hsum'
  have hsumpos : 0 < X z + Y z := add_pos
    (mul_pos hg (Real.sinh_pos_iff.mpr (by linarith)))
    (mul_pos hg (Real.sinh_pos_iff.mpr (by linarith)))
  exact (mul_pos_iff_of_pos_left hsumpos).mp (hfac ▸ hdet_pos)

private theorem projection_core (g d z : ℝ) (hg : 0 < g) (hd : 0 < d) (hz : 2 * d < z)
    (hsum : sumRead g d z = cosh d * sumRead g d (2 * d)) :
    let X := first g
    let Y := second g d
    let rx := cosh d * X (2 * d)
    let ry := cosh d * Y (2 * d)
    let m := ry - Y z
    (0 < m ∧ X z - rx = m) ∧
    (∀ t p, d ≤ t → p ∈ Icc (0 : ℝ) 1 →
      (|p * X t - rx| ≤ m ∧ |p * Y t - ry| ≤ m ↔ t = z ∧ p = 1)) ∧
    (∀ t, d ≤ t → t ≤ z →
      0 < -(cosh d) * X t + Y t ∧
      -(cosh d) * X t + Y t ≤ -(cosh d) * X z + Y z) ∧
    (∀ t, z ≤ t → -(Y z) * X t + X z * Y t ≤ 0) := by
  dsimp only
  let X := first g
  let Y := second g d
  let rx := cosh d * X (2 * d)
  let ry := cosh d * Y (2 * d)
  let m := ry - Y z
  change (0 < m ∧ X z - rx = m) ∧ _ ∧ _ ∧ _
  have hm : 0 < m := split_gap g d z hg hd hz hsum
  have hmatch : X z + Y z = rx + ry := by
    change X z + Y z = cosh d * (X (2 * d) + Y (2 * d)) at hsum
    simpa [rx, ry, mul_add] using hsum
  have hx : X z - rx = m := by dsimp [m]; linarith
  have hypos (t : ℝ) (ht : d ≤ t) : 0 < Y t :=
    mul_pos hg (Real.sinh_pos_iff.mpr (by linarith))
  have hxpos : 0 < X z := mul_pos hg (Real.sinh_pos_iff.mpr (by linarith))
  have hyz : 0 < Y z := hypos z (by linarith)
  have hy_mono : StrictMono Y := by
    intro a b h
    exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr (by linarith : a + d < b + d)) hg
  have det (t : ℝ) : -(Y z) * X t + X z * Y t = g^2 * (sinh d * sinh (z - t)) := by
    dsimp [X, Y, first, second]
    linear_combination (norm := ring) g^2 * sinh_det d t z
  refine ⟨⟨hm,hx⟩, ?_, ?_, ?_⟩
  · intro t p ht hp
    change (|p * X t - rx| ≤ m ∧ |p * Y t - ry| ≤ m ↔ t = z ∧ p = 1)
    constructor
    · intro h
      have hy : Y z ≤ p * Y t := by linarith [(abs_le.mp h.2).1]
      have hx' : p * X t ≤ X z := by linarith [(abs_le.mp h.1).2]
      by_cases htz : t ≤ z
      · have hpy : p * Y t ≤ Y t := mul_le_of_le_one_left (hypos t ht).le hp.2
        have ht' : z ≤ t := hy_mono.le_iff_le.mp (hy.trans hpy)
        have he := le_antisymm htz ht'
        have hp1 : p = 1 := by
          subst t
          have h1 : 1 ≤ p := by
            apply le_of_not_gt
            intro hlt
            exact (not_lt_of_ge hy) (by simpa using (mul_lt_mul_of_pos_right hlt hyz))
          exact le_antisymm hp.2 h1
        exact ⟨he,hp1⟩
      · have ht' : z < t := lt_of_not_ge htz
        have hp0 : 0 < p := by
          by_contra! hn
          exact (not_lt_of_ge (hy.trans (mul_nonpos_of_nonpos_of_nonneg hn
            (hypos t ht).le))) hyz
        have hdets : -(Y z) * X t + X z * Y t < 0 := by
          rw [det]
          exact mul_neg_of_pos_of_neg (pow_pos hg _)
            (mul_neg_of_pos_of_neg (Real.sinh_pos_iff.mpr hd)
              (Real.sinh_neg_iff.mpr (sub_neg.mpr ht')))
        have hbad := mul_neg_of_pos_of_neg hp0 hdets
        have h1 := mul_le_mul_of_nonneg_left hy hxpos.le
        have h2 := mul_le_mul_of_nonneg_left hx' hyz.le
        nlinarith only [hbad,h1,h2]
    · rintro ⟨rfl,rfl⟩
      have he : Y t - ry = -m := by dsimp [m]; ring
      simp [hx, he, abs_of_pos hm]
  · intro t ht ht'
    change 0 < -(cosh d) * X t + Y t ∧
      -(cosh d) * X t + Y t ≤ -(cosh d) * X z + Y z
    have hs (a : ℝ) : -(cosh d) * X a + Y a = g * sinh d * cosh a := by
      dsimp [X, Y, first, second]
      rw [Real.sinh_add]
      ring
    rw [hs,hs]
    have hgs := mul_pos hg (Real.sinh_pos_iff.mpr hd)
    have ht0 : 0 ≤ t := hd.le.trans ht
    have hz0 : 0 ≤ z := ht0.trans ht'
    exact ⟨mul_pos hgs (Real.cosh_pos _), mul_le_mul_of_nonneg_left
      (Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg ht0, abs_of_nonneg hz0] using ht')) hgs.le⟩
  · intro t ht
    change -(Y z) * X t + X z * Y t ≤ 0
    rw [det]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (Real.sinh_nonneg_iff.mpr hd.le)
        (Real.sinh_nonpos_iff.mpr (sub_nonpos.mpr ht)))

/-- The unique sum-matching offset attains the least coordinate tolerance, using full first-cell
mass. Below that tolerance a fixed signed witness on each side excludes the whole window. -/
theorem endpoint_midpoint_sharp_tolerance {n : ℕ} (rate : Fin (n + 1) → ℝ)
    (b : ℝ) (hb : 0 < b) (hr : 0 < rate 0)
    (hgap : ∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0) :
    let a := firstColumns rate b
    let r := endpointMidpoint rate b
    ∃ uStar ∈ Ioo 0 b,
      (∀ u, |u| ≤ b → (a u 0 0 + a u 0 1 = r 0 + r 1 ↔ u = uStar)) ∧
      let ε := r 1 - a uStar 0 1
      0 < ε ∧
      (∀ u, |u| ≤ b → ∀ p : Fin (n + 1) → ℝ,
        (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
        ((∀ k, |weightedReadout (a u) p k - r k| ≤ ε) ↔ u = uStar ∧ p 0 = 1)) ∧
      (∀ τ : ℝ, (∃ u, |u| ≤ b ∧ Fits (a u) r τ) ↔ ε ≤ τ) ∧
      ∃ wL wR : Fin 2 → ℝ,
        wL 0 < 0 ∧ 0 < wL 1 ∧ wR 0 < 0 ∧ 0 < wR 1 ∧
        ∀ τ ∈ Ico 0 ε,
          (∀ u ∈ Icc (-b) uStar, Separates (a u) r wL τ) ∧
          (∀ u ∈ Icc uStar b, Separates (a u) r wR τ) := by
  dsimp only
  let a := firstColumns rate b
  let r := endpointMidpoint rate b
  let g := log 2 / sqrt 2
  let d := rate 0 * b
  let t (u : ℝ) := rate 0 * (2 * b + u)
  let X := first g
  let Y := second g d
  have hg : 0 < g := gain_positive
  have hd : 0 < d := mul_pos hr hb
  have hmon : StrictMono t := fun u v huv =>
    mul_lt_mul_of_pos_left (by linarith) hr
  have htm : t (-b) = d := by dsimp [t, d]; ring
  have htp : t b = 3 * d := by dsimp [t, d]; ring
  have ht0 : t 0 = 2 * d := by dsimp [t, d]; ring
  have hx (u : ℝ) (hu : |u| ≤ b) : a u 0 0 = X (t u) := by
    simpa [a,X,first,g,t] using first_column rate b u hb hu hr 0
  have hy (u : ℝ) (hu : |u| ≤ b) : a u 0 1 = Y (t u) := by
    simpa [a,Y,second,g,t,d] using first_column rate b u hb hu hr 1
  have hrx : r 0 = cosh d * X (2 * d) := by
    change (a (-b) 0 0 + a b 0 0) / 2 = _
    rw [hx _ (by simp [abs_of_pos hb]), hx _ (by simp [abs_of_pos hb]), htm, htp]
    dsimp [X, first]
    have he := midpoint_sinh d (2 * d)
    rw [show 2 * d-d=d by ring, show 2 * d+d=3 * d by ring] at he
    linear_combination (norm := ring) g * he
  have hry : r 1 = cosh d * Y (2 * d) := by
    change (a (-b) 0 1 + a b 0 1) / 2 = _
    rw [hy _ (by simp [abs_of_pos hb]), hy _ (by simp [abs_of_pos hb]), htm, htp]
    dsimp [Y, second]
    have he := midpoint_sinh d (2 * d + d)
    rw [show 2 * d+d-d=d+d by ring, show 2 * d+d+d=3 * d+d by ring] at he
    linear_combination (norm := ring) g * he
  obtain ⟨z, hz, _⟩ := split g d hg hd
  let uStar := z / rate 0 - 2 * b
  have hstar : t uStar = z := by
    dsimp [t, uStar]
    field_simp
    ring
  have hstar_mem : uStar ∈ Ioo 0 b := by
    refine ⟨hmon.lt_iff_lt.mp ?_,hmon.lt_iff_lt.mp ?_⟩
    · rw [hstar,ht0]; exact hz.1.1
    · rw [hstar,htp]; exact hz.1.2
  have huStar : |uStar| ≤ b := abs_le.mpr ⟨by linarith [hstar_mem.1],hstar_mem.2.le⟩
  have hph (u : ℝ) (hu : |u| ≤ b) : d ≤ t u := by
    rw [← htm]; exact hmon.monotone (abs_le.mp hu).1
  have hpos (j : Fin (n + 1)) (hj : j ≠ 0) : 0 < rate j := by
    have hzero : 0 < activation rate 0 := div_pos log_positive hr
    have hact : 0 < activation rate j := by linarith [hgap j hj]
    by_contra! hnonpos
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos log_positive.le hnonpos)) hact
  have hinactive (u : ℝ) (hu : |u| ≤ b) (j : Fin (n + 1)) (hj : j ≠ 0) (k : Fin 2) :
      a u j k = 0 := another_column rate b u hb hu j k (hpos j hj) (hgap j hj)
  have hmass (u : ℝ) (hu : |u| ≤ b) (p : Fin (n + 1) → ℝ) (k : Fin 2) :
      weightedReadout (a u) p k = p 0 * a u 0 k := by
    apply Finset.sum_eq_single 0
    · intro j _ hj; rw [hinactive u hu j hj, mul_zero]
    · simp
  obtain ⟨⟨hm,hxerr⟩, hfit, hleft, hright⟩ := projection_core g d z hg hd hz.1.1 hz.2
  change 0 < cosh d * Y (2 * d) - Y z at hm
  let ε := r 1 - a uStar 0 1
  have heq : ε = cosh d * Y (2 * d) - Y z := by
    dsimp [ε]
    rw [hry,hy _ huStar,hstar]
  have hepos : 0 < ε := heq ▸ hm
  have hex : a uStar 0 0 - r 0 = ε := by
    rw [hx _ huStar,hstar,hrx,heq]
    exact hxerr
  refine ⟨uStar,hstar_mem,?_,hepos,?_,?_,?_⟩
  · intro u hu
    change a u 0 0 + a u 0 1 = r 0 + r 1 ↔ _
    rw [hx _ hu,hy _ hu,hrx,hry]
    rw [← mul_add]
    change sumRead g d (t u) = cosh d * sumRead g d (2 * d) ↔ _
    rw [← hz.2, ← hstar, (sum_mono hg).injective.eq_iff, hmon.injective.eq_iff]
  · intro u hu p hp hpsum
    have hp1 : p 0 ≤ 1 := by
      rw [← hpsum]
      exact Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ 0)
    have h := hfit (t u) (p 0) (hph u hu) ⟨hp 0,hp1⟩
    change (|p 0 * X (t u) - cosh d * X (2 * d)| ≤ _ ∧
      |p 0 * Y (t u) - cosh d * Y (2 * d)| ≤ _ ↔ t u = z ∧ p 0 = 1) at h
    change (∀ k, |weightedReadout (a u) p k - r k| ≤ ε) ↔ _
    simp only [Fin.forall_fin_two, hmass u hu p, hx _ hu, hy _ hu, hrx, hry, heq]
    rw [← hstar, hmon.injective.eq_iff] at h
    simpa only [hstar] using h
  · intro τ
    change (∃ u, |u| ≤ b ∧ Fits (a u) r τ) ↔ ε ≤ τ
    constructor
    · rintro ⟨u,hu,p,hp,hpsum,ht⟩
      by_contra! hn
      have hp1 : p 0 ≤ 1 := by
        rw [← hpsum]
        exact Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ 0)
      have hu_eq := (hfit (t u) (p 0) (hph u hu) ⟨hp 0,hp1⟩).mp (by
        have H₀ := (ht 0).trans hn.le
        have H₁ := (ht 1).trans hn.le
        rw [hmass u hu p,hx _ hu,hrx,heq] at H₀
        rw [hmass u hu p,hy _ hu,hry,heq] at H₁
        exact ⟨H₀,H₁⟩)
      have hue : u = uStar := hmon.injective (hu_eq.1.trans hstar.symm)
      have hc := ht 0
      rw [hmass u hu p, hu_eq.2, one_mul, hue, hex, abs_of_pos hepos] at hc
      exact hn.not_ge hc
    · intro h
      let p : Fin (n + 1) → ℝ := Pi.single 0 1
      have hp (j : Fin (n + 1)) : 0 ≤ p j := by
        simp [p,Pi.single_apply]; split <;> norm_num
      have hpsum : ∑ j, p j = 1 := by simp [p, Pi.single_apply]
      refine ⟨uStar,huStar,p,hp,hpsum,fun k => ?_⟩
      rw [hmass uStar huStar p, show p 0 = 1 by simp [p], one_mul]
      fin_cases k
      · change |a uStar 0 0 - r 0| ≤ τ
        rwa [hex,abs_of_pos hepos]
      · change |a uStar 0 1 - r 1| ≤ τ
        rw [show a uStar 0 1 - r 1 = -ε by dsimp [ε]; ring,abs_neg,abs_of_pos hepos]
        exact h
  · let xStar := X z
    let yStar := Y z
    let wL : Fin 2 → ℝ := ![-(cosh d),1]
    let wR : Fin 2 → ℝ := ![-yStar,xStar]
    have hxStar : 0 < xStar := mul_pos hg (Real.sinh_pos_iff.mpr (by linarith [hz.1.1]))
    have hyStar : 0 < yStar := mul_pos hg (Real.sinh_pos_iff.mpr (by linarith [hz.1.1]))
    have hstarx : a uStar 0 0 = xStar := by rw [hx _ huStar,hstar]
    have hstary : a uStar 0 1 = yStar := by rw [hy _ huStar,hstar]
    have hLnorm : weightNorm wL = cosh d + 1 := by
      simp [weightNorm,wL,Fin.sum_univ_two,abs_of_pos (Real.cosh_pos d)]
    have hRnorm : weightNorm wR = yStar + xStar := by
      simp [weightNorm,wR,Fin.sum_univ_two,abs_of_pos hxStar,abs_of_pos hyStar]
    have hLgap : pairing wL r - pairing wL (a uStar 0) = ε * weightNorm wL := by
      rw [hLnorm]
      simp [pairing,wL,Fin.sum_univ_two]
      have ex := hex
      have ey : r 1 - a uStar 0 1 = ε := rfl
      nlinarith only [ex,ey,congrArg (fun s => cosh d * s) ex]
    have hRgap : pairing wR r = ε * weightNorm wR := by
      rw [hRnorm]
      simp [pairing,wR,Fin.sum_univ_two]
      have ex : xStar - r 0 = ε := hstarx ▸ hex
      have ey : r 1 - yStar = ε := hstary ▸ (show r 1 - a uStar 0 1 = ε by rfl)
      linear_combination (norm := ring) yStar * ex + xStar * ey
    refine ⟨wL,wR,?_,?_,?_,?_,?_⟩
    · simpa [wL] using neg_neg_of_pos (Real.cosh_pos d)
    · norm_num [wL]
    · simpa [wR] using neg_neg_of_pos hyStar
    · simpa [wR] using hxStar
    · intro τ hτ
      constructor
      · intro u hu j
        have hu' : |u| ≤ b := abs_le.mpr ⟨hu.1, hu.2.trans hstar_mem.2.le⟩
        have htu : t u ≤ z := (hmon.monotone hu.2).trans_eq hstar
        have hl := hleft (t u) (hph u hu') htu
        have hcol : pairing wL (a u j) ≤ pairing wL (a uStar 0) := by
          by_cases hj : j = 0
          · rw [hj]
            simpa [pairing,wL,Fin.sum_univ_two, hx _ hu',hy _ hu',hstarx,hstary,xStar,yStar] using hl.2
          · have h0 : pairing wL (a u j) = 0 := by
              simp [pairing, hinactive u hu' j hj]
            rw [h0]
            simpa [pairing,wL,Fin.sum_univ_two,hstarx,hstary,xStar,yStar] using (hl.1.le.trans hl.2)
        have hgap' := mul_lt_mul_of_pos_right hτ.2 (show 0 < weightNorm wL by
          rw [hLnorm]; linarith [Real.cosh_pos d])
        have H := (add_le_add_right hcol (τ * weightNorm wL)).trans_lt
          (add_lt_add_left hgap' (pairing wL (a uStar 0)))
        change pairing wL (a u j) + τ * weightNorm wL < pairing wL r
        linarith only [H,hLgap]
      · intro u hu j
        have hu' : |u| ≤ b := abs_le.mpr ⟨(abs_le.mp huStar).1.trans hu.1,hu.2⟩
        have htu : z ≤ t u := hstar ▸ hmon.monotone hu.1
        have hcol : pairing wR (a u j) ≤ 0 := by
          by_cases hj : j = 0
          · rw [hj]
            simpa [pairing,wR,Fin.sum_univ_two, hx _ hu',hy _ hu',xStar,yStar] using hright (t u) htu
          · simp [pairing,hinactive u hu' j hj]
        have hgap' := mul_lt_mul_of_pos_right hτ.2 (show 0 < weightNorm wR by
          rw [hRnorm]; exact add_pos hyStar hxStar)
        change pairing wR (a u j) + τ * weightNorm wR < pairing wR r
        linarith only [hcol,hgap',hRgap]

end

end D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance
