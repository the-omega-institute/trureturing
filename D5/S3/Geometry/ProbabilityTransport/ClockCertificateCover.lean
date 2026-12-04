/- GID: D5/S3/Geometry/ProbabilityTransport/ClockCertificateCover
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockCertificateCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two closed intervals suffice for strict first-activation exclusion. -/

module
public import D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
import all D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A split at the observed first-coordinate cap yields two uniform signed certificates. -/

set_option autoImplicit false

public section

open Real Set
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation (pairing)
open D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox

namespace D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover

/-- The offset at which the full-mass first coordinate reaches the upper observed bound,
clipped to the allowed window. -/
@[expose] noncomputable def splitAt (J d x : ℝ) : ℝ :=
  min (3 * d) (max d (arsinh (x / J)))

private theorem coordinates (J d t p : ℝ) :
    (p • response J d t) 0 = p * (J * sinh t) ∧
    (p • response J d t) 1 = p * (J * sinh (t+d)) := by
  simp [response]

private theorem dot_coordinates (w x : Fin 2 → ℝ) :
    pairing w x = w 0 * x 0 + w 1 * x 1 := by
  simp [pairing, Fin.sum_univ_two]

/-- A rectangle missing the attainable means has a strict signed certificate on each of the
two closed offset intervals cut at the specified first-coordinate bound. -/
theorem disjoint_box_has_two_interval_certificates (J d : ℝ) (hJ : 0 < J) (hd : 0 < d)
    (l u : Fin 2 → ℝ) (hlu : l ≤ u) (hn : Disjoint (Icc l u) (attainable J d)) :
    let t₀ := splitAt J d (u 0)
    t₀ ∈ Icc d (3 * d) ∧ ∃ wEarly wLate : Fin 2 → ℝ,
      (∀ t ∈ Icc d t₀, ∀ p ∈ Icc (0 : ℝ) 1,
        ∀ r ∈ Icc l u, pairing wEarly (p • response J d t) < pairing wEarly r) ∧
      (∀ t ∈ Icc t₀ (3 * d), ∀ p ∈ Icc (0 : ℝ) 1,
        ∀ r ∈ Icc l u, pairing wLate (p • response J d t) < pairing wLate r) := by
  let X (t : ℝ) := J * sinh t
  let Y (t : ℝ) := J * sinh (t + d)
  let c (t : ℝ) := responseRatio d t
  let a := max 0 (l 0)
  let q := min (X (3*d)) (u 0)
  have hd₃ : d ≤ 3*d := by linarith
  have hd₃pos : 0 < 3*d := hd.trans_le hd₃
  have hX {t : ℝ} (ht : 0 < t) : 0 < X t := mul_pos hJ (sinh_pos_iff.mpr ht)
  have hY {t : ℝ} (ht : 0 < t) : 0 < Y t :=
    mul_pos hJ (sinh_pos_iff.mpr (add_pos ht hd))
  have hc {t : ℝ} (ht : 0 < t) : 0 < c t :=
    div_pos (sinh_pos_iff.mpr (add_pos ht hd)) (sinh_pos_iff.mpr ht)
  have hray {t : ℝ} (ht : 0 < t) (p : ℝ) : c t * (p * X t) = p * Y t := by
    dsimp [c, X, Y, responseRatio]
    field_simp [(sinh_pos_iff.mpr ht).ne']
  have hmaxX {t : ℝ} (ht : t ≤ 3*d) : X t ≤ X (3*d) :=
    mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr ht) hJ.le
  let certifies (w : Fin 2 → ℝ) (t : ℝ) : Prop :=
    ∀ p ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc l u,
      pairing w (p • response J d t) < pairing w r
  let cut := splitAt J d (u 0)
  change cut ∈ Icc d (3*d) ∧ ∃ wEarly wLate,
    (∀ t ∈ Icc d cut, certifies wEarly t) ∧
    (∀ t ∈ Icc cut (3*d), certifies wLate t)
  have hcut : cut ∈ Icc d (3*d) :=
    ⟨le_min hd₃ (le_max_left _ _), min_le_left _ _⟩
  refine ⟨hcut, ?_⟩
  have single (w : Fin 2 → ℝ) (hw : ∀ t ∈ Icc d (3*d), certifies w t) :
      ∃ wEarly wLate,
        (∀ t ∈ Icc d cut, certifies wEarly t) ∧
        (∀ t ∈ Icc cut (3*d), certifies wLate t) :=
    ⟨w, w, fun t ht => hw t ⟨ht.1, ht.2.trans hcut.2⟩,
      fun t ht => hw t ⟨hcut.1.trans ht.1, ht.2⟩⟩
  have vertical {k t : ℝ} (ht : 0 < t) (hyt : Y t ≤ k) (hk : k < l 1) :
      certifies ![0,1] t := by
    intro p hp r hr
    rw [dot_coordinates, dot_coordinates, (coordinates J d t p).1, (coordinates J d t p).2]
    change 0 * (p * X t) + 1 * (p * Y t) < 0 * r 0 + 1 * r 1
    simpa using (mul_le_of_le_one_left (hY ht).le hp.2).trans_lt (hyt.trans_lt (hk.trans_le (hr.1 1)))
  have slope_upper {t₀ t : ℝ} (ht₀ : 0 < t₀) (hle : t₀ ≤ t)
      (hbound : c t₀ * u 0 < l 1) : certifies ![-c t₀,1] t := by
    intro p hp r hr
    have ht := ht₀.trans_le hle
    have hanti : c t ≤ c t₀ := slope_anti d hd ht₀ ht hle
    have ha := mul_le_mul_of_nonneg_right hanti (mul_nonneg hp.1 (hX ht).le)
    rw [hray ht p] at ha
    have hr' := mul_le_mul_of_nonneg_left (hr.2 0) (hc ht₀).le
    rw [dot_coordinates, dot_coordinates, (coordinates J d t p).1,
      (coordinates J d t p).2]
    change -c t₀ * (p * X t) + 1 * (p * Y t) < -c t₀ * r 0 + 1 * r 1
    linarith only [ha, hr', hbound, hr.1 1]
  have hNo : ¬ (a ≤ q ∧ c (3*d) * a ≤ u 1 ∧ l 1 ≤ upper J d q) := by
    intro h
    obtain ⟨t, ht, p, hp, hx, hy⟩ :=
      (box_iff hJ hd (l 0) (u 0) (l 1) (u 1) (hlu 1)).mpr h
    have hdis := Set.disjoint_left.mp hn
    refine hdis ?_ (show p • response J d t ∈ attainable J d from ⟨t,ht,p,hp,rfl⟩)
    constructor <;> intro i <;> fin_cases i
    · simpa [response] using hx.1
    · simpa [response] using hy.1
    · simpa [response] using hx.2
    · simpa [response] using hy.2
  by_cases ha : a ≤ q
  · by_cases hlow : c (3*d) * a ≤ u 1
    · have htop : upper J d q < l 1 := lt_of_not_ge fun h => hNo ⟨ha,hlow,h⟩
      have hu₀ : 0 ≤ u 0 := (le_max_left (0 : ℝ) (l 0)).trans (ha.trans (min_le_right _ _))
      rcases le_total (X (3*d)) (u 0) with hend|hend
      · have hupper : Y (3*d) ≤ upper J d (X (3*d)) :=
          ((point_iff hJ hd (X (3*d)) (Y (3*d))).mp
            ⟨3*d, ⟨hd₃, le_rfl⟩, 1, by simp, by simp [X], by simp [Y]⟩).2.2
        have hbelow : Y (3*d) < l 1 := hupper.trans_lt (min_eq_left hend ▸ htop)
        exact single ![0,1] fun t ht =>
          vertical (hd.trans_le ht.1)
            (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (add_le_add_left ht.2 d)) hJ.le) hbelow
      · have htop' : upper J d (u 0) < l 1 := min_eq_right hend ▸ htop
        rcases le_total (u 0) (X d) with hstart|hstart
        · let p := u 0 / X d
          have hp : p ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hu₀ (hX hd).le, (div_le_one (hX hd)).mpr hstart⟩
          have hpx : p * X d = u 0 := div_mul_cancel₀ _ (hX hd).ne'
          have hpy : c d * u 0 = p * Y d := by rw [← hpx, hray hd p]
          have hyu : c d * u 0 ≤ upper J d (u 0) :=
            ((point_iff hJ hd (u 0) (c d * u 0)).mp
              ⟨d,⟨le_rfl,hd₃⟩,p,hp,hpx.symm,hpy⟩).2.2
          exact single ![-c d,1] fun t ht => slope_upper hd ht.1 (hyu.trans_lt htop')
        · let t₀ := arsinh (u 0 / J)
          have hX₀ : X t₀ = u 0 := by simp [X, t₀, mul_div_cancel₀ _ hJ.ne']
          have ht₀ : t₀ ∈ Icc d (3*d) := by
            constructor
            · apply sinh_le_sinh.mp
              apply le_of_mul_le_mul_left ?_ hJ
              simpa only [← hX₀] using hstart
            · apply sinh_le_sinh.mp
              apply le_of_mul_le_mul_left ?_ hJ
              change X t₀ ≤ X (3*d)
              rwa [hX₀]
          have ht₀p := hd.trans_le ht₀.1
          have hY₀ : Y t₀ < l 1 :=
            (((point_iff hJ hd (u 0) (Y t₀)).mp
              ⟨t₀,ht₀,1,by simp,by simpa only [one_mul] using hX₀.symm,by simp [Y]⟩).2.2).trans_lt htop'
          have hc₀ : c t₀ * u 0 < l 1 := by
            rw [← hX₀, ← one_mul (X t₀), hray ht₀p 1, one_mul]
            exact hY₀
          have hcut_eq : cut = t₀ := by
            change min (3*d) (max d t₀) = t₀
            rw [max_eq_right ht₀.1, min_eq_right ht₀.2]
          rw [hcut_eq]
          exact ⟨![0,1],![-c t₀,1],
            fun t ht => vertical (hd.trans_le ht.1)
              (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (add_le_add_left ht.2 d)) hJ.le) hY₀,
            fun t ht => slope_upper ht₀p ht.1 hc₀⟩
    · have hbad := lt_of_not_ge hlow
      rcases le_total (l 0) 0 with hl|hl
      · have hu₁ : u 1 < 0 := by simpa only [a, max_eq_left hl, mul_zero] using hbad
        apply single ![0,-1]
        intro t ht p hp r hr
        have hnonneg := mul_nonneg hp.1 (hY (hd.trans_le ht.1)).le
        rw [dot_coordinates, dot_coordinates, (coordinates J d t p).1,
          (coordinates J d t p).2]
        change 0 * (p * X t) + (-1) * (p * Y t) < 0 * r 0 + (-1) * r 1
        linarith only [hnonneg, hu₁, hr.2 1]
      · obtain hbad' : u 1 < c (3*d) * l 0 := max_eq_right hl ▸ hbad
        apply single ![c (3*d),-1]
        intro t ht p hp r hr
        have htp := hd.trans_le ht.1
        have hanti : c (3*d) ≤ c t := slope_anti d hd htp hd₃pos ht.2
        have ha' := mul_le_mul_of_nonneg_right hanti (mul_nonneg hp.1 (hX htp).le)
        rw [hray htp p] at ha'
        have hr' := mul_le_mul_of_nonneg_left (hr.1 0) (hc hd₃pos).le
        rw [dot_coordinates, dot_coordinates, (coordinates J d t p).1,
          (coordinates J d t p).2]
        change c (3*d) * (p * X t) + (-1) * (p * Y t) < c (3*d) * r 0 + (-1) * r 1
        linarith only [ha', hbad', hr', hr.2 1]
  · by_cases hu₀ : 0 ≤ u 0
    · have hbad : X (3*d) < l 0 := by
        by_contra! hb
        exact ha (le_min (max_le (hX hd₃pos).le hb) (max_le hu₀ (hlu 0)))
      apply single ![1,0]
      intro t ht p hp r hr
      have hxt := (mul_le_of_le_one_left (hX (hd.trans_le ht.1)).le hp.2).trans (hmaxX ht.2)
      rw [dot_coordinates, dot_coordinates, (coordinates J d t p).1,
        (coordinates J d t p).2]
      change 1 * (p * X t) + 0 * (p * Y t) < 1 * r 0 + 0 * r 1
      simpa using hxt.trans_lt (hbad.trans_le (hr.1 0))
    · apply single ![-1,0]
      intro t ht p hp r hr
      have hh := mul_nonneg hp.1 (hX (hd.trans_le ht.1)).le
      rw [dot_coordinates, dot_coordinates, (coordinates J d t p).1,
        (coordinates J d t p).2]
      change (-1) * (p * X t) + 0 * (p * Y t) < (-1) * r 0 + 0 * r 1
      linarith only [hh, lt_of_not_ge hu₀, hr.2 0]

end D5.S3.Geometry.ProbabilityTransport.ClockCertificateCover
