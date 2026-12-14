/- GID: D5/S3/Quantum/Gauge/ConstantSU2Plaquette
   generality: G
   mirror-B: D5/B/S3/Quantum/Gauge/ConstantSU2Plaquette
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Inverse, range, interior omission fibers and stability for constant SU(2) plaquettes. -/

import D5.S3.Quantum.Dynamics.TwoPulseOrder
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Recovery from three constant SU(2) plaquettes -/

namespace D5.S3.Quantum.Gauge.ConstantSU2Plaquette

open Quaternion
open D5.S3.Quantum.Dynamics.TwoPulseOrder

noncomputable section

/-- Positive-edge axes and their quaternion angles on the full rectangle. -/
structure Edges where
  u : ℍ[ℝ]
  v : ℍ[ℝ]
  a : ℝ
  b : ℝ

/-- The full deficit and the deficits after halving the first and second edges. -/
structure Readings where
  full : ℝ
  halfFirst : ℝ
  halfSecond : ℝ

/-- Squared sine of the angle between the two unit axes. -/
def Edges.kappa (e : Edges) : ℝ := 1 - axisDot e.u e.v ^ 2

/-- The oriented rotor for the convention with positive edges `A` and `B`. -/
def rotor (u v : ℍ[ℝ]) (a b : ℝ) : ℍ[ℝ] :=
  let A := pulse u (2 * a)
  let B := pulse v (2 * b)
  B⁻¹ * A⁻¹ * B * A

/-- The three losses of normalized trace for a constant pair of edges. -/
def measure (e : Edges) : Readings :=
  ⟨1 - (rotor e.u e.v e.a e.b).re,
   1 - (rotor e.u e.v (e.a / 2) e.b).re,
   1 - (rotor e.u e.v e.a (e.b / 2)).re⟩

def Edges.UnitAxes (e : Edges) : Prop := IsUnitPure e.u ∧ IsUnitPure e.v

def Edges.Positive (e : Edges) : Prop :=
  e.UnitAxes ∧ 0 < e.a ∧ e.a < Real.pi ∧ 0 < e.b ∧ e.b < Real.pi ∧ 0 < e.kappa

def Edges.Short (e : Edges) : Prop :=
  e.UnitAxes ∧ 0 ≤ e.a ∧ e.a ≤ Real.pi / 2 ∧ 0 ≤ e.b ∧ e.b ≤ Real.pi / 2

def Readings.cosFirst (r : Readings) : ℝ := r.full / (2 * r.halfFirst) - 1

def Readings.cosSecond (r : Readings) : ℝ := r.full / (2 * r.halfSecond) - 1

/-- The full deficit for perpendicular axes at the given cosines. -/
def fullFactor (x y : ℝ) : ℝ := 2 * (1 - x ^ 2) * (1 - y ^ 2)

def recover (r : Readings) : ℝ × ℝ × ℝ :=
  (r.cosFirst, r.cosSecond, r.full / fullFactor r.cosFirst r.cosSecond)

def PositiveImage (r : Readings) : Prop :=
  0 < r.full ∧ 0 < r.halfFirst ∧ 0 < r.halfSecond ∧
    -1 < r.cosFirst ∧ r.cosFirst < 1 ∧ -1 < r.cosSecond ∧ r.cosSecond < 1 ∧
    r.full ≤ fullFactor r.cosFirst r.cosSecond

def PositiveShortImage (r : Readings) : Prop :=
  PositiveImage r ∧ 0 ≤ r.cosFirst ∧ 0 ≤ r.cosSecond

private theorem rotor_eq_inverse {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (a b : ℝ) : rotor u v a b = (relative u v (2 * a) (2 * b))⁻¹ := by
  have hA := pulse_unit hu.normSq_im (2 * a)
  have hB := pulse_unit hv.normSq_im (2 * b)
  simp [rotor, Quaternion.inv_def, hA, hB, relative, mul_assoc]

private theorem deficit {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v) (a b : ℝ) :
    1 - (rotor u v a b).re =
      2 * (1 - axisDot u v ^ 2) * Real.sin a ^ 2 * Real.sin b ^ 2 := by
  rw [rotor_eq_inverse hu hv]
  have hA := pulse_unit hu.normSq_im (2 * a)
  have hB := pulse_unit hv.normSq_im (2 * b)
  have hC : normSq (relative u v (2 * a) (2 * b)) = 1 := by
    simp [relative, map_mul, hA, hB]
  rw [Quaternion.inv_def, hC, inv_one, one_smul, Quaternion.re_star]
  rw [(order_geometry hu.normSq_im hv.normSq_im (2 * a) (2 * b)).2.2.1]
  have angle (t : ℝ) : 2 * t / 2 = t := by ring
  simp only [orderParameter, areaFactor, angle]
  ring

private def scalarReadings (x y k : ℝ) : Readings :=
  ⟨k * fullFactor x y, k * (1 - x) * (1 - y ^ 2), k * (1 - x ^ 2) * (1 - y)⟩

private theorem measure_eq {e : Edges} (he : e.UnitAxes) :
    measure e = scalarReadings (Real.cos e.a) (Real.cos e.b) e.kappa := by
  have half (t : ℝ) : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  simp only [measure, deficit he.1 he.2, scalarReadings, Edges.kappa, half, fullFactor,
    Real.sin_sq, Readings.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private theorem cos_range {a : ℝ} (ha : 0 < a) (hπ : a < Real.pi) :
    -1 < Real.cos a ∧ Real.cos a < 1 := by
  constructor
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi ha.le (le_refl _) hπ
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl _) hπ.le ha

private theorem factor_pos {x y : ℝ} (hx : -1 < x) (hx' : x < 1)
    (hy : -1 < y) (hy' : y < 1) : 0 < fullFactor x y := by
  have hx₂ := mul_pos (sub_pos.mpr hx') (by linarith : 0 < 1 + x)
  have hy₂ := mul_pos (sub_pos.mpr hy') (by linarith : 0 < 1 + y)
  unfold fullFactor
  exact mul_pos (mul_pos two_pos (by nlinarith)) (by nlinarith)

private theorem scalar_inverse {x y k : ℝ} (hx : -1 < x) (hx' : x < 1)
    (hy : -1 < y) (hy' : y < 1) (hk : 0 < k) :
    recover (scalarReadings x y k) = (x, y, k) := by
  have hx₂ : 0 < 1 - x ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hx') (by linarith : 0 < 1 + x)]
  have hy₂ : 0 < 1 - y ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hy') (by linarith : 0 < 1 + y)]
  have hx₀ := (sub_pos.mpr hx').ne'
  have hy₀ := (sub_pos.mpr hy').ne'
  have h₁ : (scalarReadings x y k).cosFirst = x := by
    dsimp [Readings.cosFirst, scalarReadings, fullFactor]
    field_simp [hk.ne', hx₀, hy₂.ne']
    ring
  have h₂ : (scalarReadings x y k).cosSecond = y := by
    dsimp [Readings.cosSecond, scalarReadings, fullFactor]
    field_simp [hk.ne', hy₀, hx₂.ne']
    ring
  unfold recover
  rw [h₁, h₂]
  simp [scalarReadings, (factor_pos hx hx' hy hy').ne']

/-- Recover both ordered edge cosines and the axis parameter from the three readings. -/
theorem inverse_readings (e : Edges) (he : e.Positive) :
    recover (measure e) = (Real.cos e.a, Real.cos e.b, e.kappa) := by
  obtain ⟨hu, ha, haπ, hb, hbπ, hk⟩ := he
  obtain ⟨hx, hx'⟩ := cos_range ha haπ
  obtain ⟨hy, hy'⟩ := cos_range hb hbπ
  rw [measure_eq hu]
  exact scalar_inverse hx hx' hy hy' hk

private theorem short_cos {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.pi / 2) :
    0 ≤ Real.cos a :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ha'

private theorem kappa_le_one (e : Edges) : e.kappa ≤ 1 := by
  unfold Edges.kappa
  linarith [sq_nonneg (axisDot e.u e.v)]

private theorem realized_positive {e : Edges} (he : e.Positive) : PositiveImage (measure e) := by
  have hinv := inverse_readings e he
  obtain ⟨hu, ha, haπ, hb, hbπ, hk⟩ := he
  obtain ⟨hx, hx'⟩ := cos_range ha haπ
  obtain ⟨hy, hy'⟩ := cos_range hb hbπ
  have hD := factor_pos hx hx' hy hy'
  have h₁ := congrArg Prod.fst hinv
  have h₂ := congrArg (fun t => t.2.1) hinv
  change (measure e).cosFirst = Real.cos e.a at h₁
  change (measure e).cosSecond = Real.cos e.b at h₂
  refine ⟨?_, ?_, ?_, h₁.symm ▸ hx, h₁.symm ▸ hx',
    h₂.symm ▸ hy, h₂.symm ▸ hy', ?_⟩
  · rw [measure_eq hu]
    exact mul_pos hk hD
  · rw [measure_eq hu]
    exact mul_pos (mul_pos hk (sub_pos.mpr hx')) (by
      nlinarith [mul_pos (sub_pos.mpr hy') (by linarith : 0 < 1 + Real.cos e.b)])
  · rw [measure_eq hu]
    exact mul_pos (mul_pos hk (by
      nlinarith [mul_pos (sub_pos.mpr hx') (by linarith : 0 < 1 + Real.cos e.a)]))
      (sub_pos.mpr hy')
  · rw [h₁, h₂, measure_eq hu]
    exact mul_le_of_le_one_left hD.le (kappa_le_one e)

private theorem scalar_roundtrip {r : Readings} (hr : PositiveImage r) :
    scalarReadings r.cosFirst r.cosSecond (recover r).2.2 = r := by
  obtain ⟨hR, hP, hQ, hx, hx', hy, hy', _⟩ := hr
  have hD := factor_pos hx hx' hy hy'
  have h₁ : 2 * r.halfFirst * (1 + r.cosFirst) = r.full := by
    unfold Readings.cosFirst
    field_simp [hP.ne']
    ring
  have h₂ : 2 * r.halfSecond * (1 + r.cosSecond) = r.full := by
    unfold Readings.cosSecond
    field_simp [hQ.ne']
    ring
  have hfull : (scalarReadings r.cosFirst r.cosSecond (recover r).2.2).full = r.full :=
    div_mul_cancel₀ _ hD.ne'
  have hhalfFirst : (scalarReadings r.cosFirst r.cosSecond (recover r).2.2).halfFirst =
      r.halfFirst := by
    change r.full / fullFactor r.cosFirst r.cosSecond * (1 - r.cosFirst) *
      (1 - r.cosSecond ^ 2) = r.halfFirst
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hD.ne']
    unfold fullFactor
    linear_combination -(1 - r.cosFirst) * (1 - r.cosSecond ^ 2) * h₁
  have hhalfSecond : (scalarReadings r.cosFirst r.cosSecond (recover r).2.2).halfSecond =
      r.halfSecond := by
    change r.full / fullFactor r.cosFirst r.cosSecond * (1 - r.cosFirst ^ 2) *
      (1 - r.cosSecond) = r.halfSecond
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hD.ne']
    unfold fullFactor
    linear_combination -(1 - r.cosFirst ^ 2) * (1 - r.cosSecond) * h₂
  cases r
  unfold scalarReadings
  exact (Readings.mk.injEq ..).mpr ⟨hfull, hhalfFirst, hhalfSecond⟩

private theorem realize {r : Readings} (hr : PositiveImage r) :
    ∃ e : Edges, e.Positive ∧ measure e = r ∧
      e.a = Real.arccos r.cosFirst ∧ e.b = Real.arccos r.cosSecond := by
  have hround := scalar_roundtrip hr
  obtain ⟨hR, _, _, hx, hx', hy, hy', hRD⟩ := hr
  let k := (recover r).2.2
  have hD := factor_pos hx hx' hy hy'
  have hk : 0 < k := div_pos hR hD
  have hk₁ : k ≤ 1 := (div_le_one hD).2 hRD
  let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let v : ℍ[ℝ] := ⟨0, Real.sqrt (1 - k), Real.sqrt k, 0⟩
  let e : Edges := ⟨u, v, Real.arccos r.cosFirst, Real.arccos r.cosSecond⟩
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hk₁)
  have hunit : e.UnitAxes := by
    refine ⟨⟨rfl, by norm_num [e, u, normSq_def']⟩, rfl, ?_⟩
    simp [e, v, normSq_def', hsq, Real.sq_sqrt hk.le]
  have hκ : e.kappa = k := by simp [e, u, v, Edges.kappa, axisDot, hsq]
  have ha : Real.cos e.a = r.cosFirst := Real.cos_arccos hx.le hx'.le
  have hb : Real.cos e.b = r.cosSecond := Real.cos_arccos hy.le hy'.le
  refine ⟨e, ⟨hunit, Real.arccos_pos.mpr hx', Real.arccos_lt_pi.mpr hx,
    Real.arccos_pos.mpr hy', Real.arccos_lt_pi.mpr hy, hκ.symm ▸ hk⟩, ?_, rfl, rfl⟩
  rw [measure_eq hunit, ha, hb, hκ]
  exact hround

/-- The positive image is exact, with both principal arccos angles attained. -/
theorem positive_image (r : Readings) :
    PositiveImage r ↔ ∃ e : Edges, e.Positive ∧ measure e = r ∧
      e.a = Real.arccos r.cosFirst ∧ e.b = Real.arccos r.cosSecond := by
  refine ⟨realize, ?_⟩
  rintro ⟨e, he, rfl, _, _⟩
  exact realized_positive he

private theorem sin_eq_zero_short {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.pi / 2) :
    Real.sin a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ha (Ne.symm hne))
    (by linarith [Real.pi_pos])).ne' h

/-- On the short branch blindness is equivalent to a zero edge angle or zero axis parameter. -/
theorem blind_iff (e : Edges) (he : e.Short) :
    measure e = ⟨0, 0, 0⟩ ↔ e.a = 0 ∨ e.b = 0 ∨ e.kappa = 0 := by
  obtain ⟨hu, ha, ha', hb, hb'⟩ := he
  constructor
  · intro h
    have hR := congrArg Readings.full h
    change 1 - (rotor e.u e.v e.a e.b).re = 0 at hR
    rw [deficit hu.1 hu.2] at hR
    change 2 * e.kappa * Real.sin e.a ^ 2 * Real.sin e.b ^ 2 = 0 at hR
    simpa [mul_eq_zero, sin_eq_zero_short ha ha', sin_eq_zero_short hb hb',
      or_comm, or_left_comm] using hR
  · rw [measure_eq hu]
    rintro (ha₀ | hb₀ | hk₀)
    · simp [scalarReadings, fullFactor, ha₀]
    · simp [scalarReadings, fullFactor, hb₀]
    · simp [scalarReadings, hk₀]

/-- The short branch has precisely the nonnegative-cosine part of the positive image and zero. -/
theorem short_image (r : Readings) :
    (r = ⟨0, 0, 0⟩ ∨ PositiveShortImage r) ↔ ∃ e : Edges, e.Short ∧ measure e = r := by
  constructor
  · rintro (rfl | ⟨hr, hx, hy⟩)
    · let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
      let e : Edges := ⟨u, u, 0, 0⟩
      have hu : IsUnitPure u := ⟨rfl, by norm_num [u, normSq_def']⟩
      have he : e.Short := ⟨⟨hu, hu⟩, le_rfl, by dsimp [e]; positivity,
        le_rfl, by dsimp [e]; positivity⟩
      exact ⟨e, he, (blind_iff e he).2 (Or.inl rfl)⟩
    · obtain ⟨e, he, hm, ha, hb⟩ := (positive_image r).1 hr
      exact ⟨e, ⟨he.1, he.2.1.le, ha ▸ Real.arccos_le_pi_div_two.mpr hx,
        he.2.2.2.1.le, hb ▸ Real.arccos_le_pi_div_two.mpr hy⟩, hm⟩
  · rintro ⟨e, hs, rfl⟩
    classical
    by_cases hz : measure e = ⟨0, 0, 0⟩
    · exact Or.inl hz
    have nz := mt (blind_iff e hs).2 hz
    obtain ⟨hu, ha, ha', hb, hb'⟩ := hs
    have ha₀ : 0 < e.a := lt_of_le_of_ne ha fun h => nz (Or.inl h.symm)
    have hb₀ : 0 < e.b := lt_of_le_of_ne hb fun h => nz (Or.inr (Or.inl h.symm))
    have haπ : e.a < Real.pi := by linarith [Real.pi_pos]
    have hbπ : e.b < Real.pi := by linarith [Real.pi_pos]
    have hk : 0 < e.kappa := by
      have h := (order_geometry hu.1.normSq_im hu.2.normSq_im (2 * e.a) (2 * e.b)).1
      have hsin : 0 < Real.sin e.a ^ 2 * Real.sin e.b ^ 2 :=
        mul_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ha₀ haπ))
          (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hb₀ hbπ))
      change 0 ≤ areaFactor (2 * e.a) (2 * e.b) * e.kappa at h
      have hh : areaFactor (2 * e.a) (2 * e.b) = Real.sin e.a ^ 2 * Real.sin e.b ^ 2 := by
        simp [areaFactor, mul_comm (2 : ℝ)]
      rw [hh] at h
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h hsin) fun h => nz (Or.inr (Or.inr h.symm))
    have he : e.Positive := ⟨hu, ha₀, haπ, hb₀, hbπ, hk⟩
    have h := inverse_readings e he
    have h₁ : (measure e).cosFirst = Real.cos e.a := congrArg Prod.fst h
    have h₂ : (measure e).cosSecond = Real.cos e.b := congrArg (fun t => t.2.1) h
    exact Or.inr ⟨realized_positive he, h₁.symm ▸ short_cos ha ha',
      h₂.symm ▸ short_cos hb hb'⟩

/-- The strict image inequalities for an interior short-branch triple. -/
def InteriorShortImage (r : Readings) : Prop :=
  0 < r.full ∧ 0 < r.halfFirst ∧ 0 < r.halfSecond ∧
    0 < r.cosFirst ∧ r.cosFirst < 1 ∧ 0 < r.cosSecond ∧ r.cosSecond < 1 ∧
    r.full < fullFactor r.cosFirst r.cosSecond

private theorem InteriorShortImage.toPositiveShortImage {r : Readings} (hr : InteriorShortImage r) :
    PositiveShortImage r := by
  obtain ⟨hR, hP, hQ, hx, hx', hy, hy', hD⟩ := hr
  exact ⟨⟨hR, hP, hQ, by linarith, hx', by linarith, hy', hD.le⟩, hx.le, hy.le⟩

/-- A common open interval of displacements realizes each one-coordinate fiber at an interior
triple. Every nonzero displacement changes the recovered parameters. -/
def ShortOmissionFibers (measurement : Edges → Readings) : Prop :=
  ∀ r : Readings, InteriorShortImage r →
    ∃ δ > (0 : ℝ), ∀ t : ℝ, |t| < δ →
      let attains := fun s => (∃ e : Edges, e.Short ∧ measurement e = s) ∧
        (t ≠ 0 → recover s ≠ recover r)
      attains ⟨r.full + t, r.halfFirst, r.halfSecond⟩ ∧
        attains ⟨r.full, r.halfFirst + t, r.halfSecond⟩ ∧
        attains ⟨r.full, r.halfFirst, r.halfSecond + t⟩

open Filter Topology in
private theorem eventually_interior {f : ℝ → Readings} (h : InteriorShortImage (f 0))
    (hR : ContinuousAt (fun t => (f t).full) 0)
    (hP : ContinuousAt (fun t => (f t).halfFirst) 0)
    (hQ : ContinuousAt (fun t => (f t).halfSecond) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), InteriorShortImage (f t) := by
  obtain ⟨hR₀, hP₀, hQ₀, hx₀, hx₁, hy₀, hy₁, hD₀⟩ := h
  have hx : ContinuousAt (fun t => (f t).cosFirst) 0 :=
    (hR.div (continuousAt_const.mul hP) (mul_ne_zero two_ne_zero hP₀.ne')).sub continuousAt_const
  have hy : ContinuousAt (fun t => (f t).cosSecond) 0 :=
    (hR.div (continuousAt_const.mul hQ) (mul_ne_zero two_ne_zero hQ₀.ne')).sub continuousAt_const
  have hD : ContinuousAt (fun t => fullFactor (f t).cosFirst (f t).cosSecond) 0 :=
    (continuousAt_const.mul (continuousAt_const.sub (hx.pow 2))).mul
      (continuousAt_const.sub (hy.pow 2))
  filter_upwards [continuousAt_const.eventually_lt hR hR₀,
    continuousAt_const.eventually_lt hP hP₀, continuousAt_const.eventually_lt hQ hQ₀,
    continuousAt_const.eventually_lt hx hx₀, hx.eventually_lt continuousAt_const hx₁,
    continuousAt_const.eventually_lt hy hy₀, hy.eventually_lt continuousAt_const hy₁,
    hR.eventually_lt hD hD₀] with _ hR hP hQ hx hx' hy hy' hD
  exact ⟨hR, hP, hQ, hx, hx', hy, hy', hD⟩

/-- At every interior short-branch triple each omitted reading varies over an open interval. -/
theorem omission_fibers : ShortOmissionFibers measure := by
  intro r hr
  let full (t : ℝ) : Readings := ⟨r.full + t, r.halfFirst, r.halfSecond⟩
  let first (t : ℝ) : Readings := ⟨r.full, r.halfFirst + t, r.halfSecond⟩
  let second (t : ℝ) : Readings := ⟨r.full, r.halfFirst, r.halfSecond + t⟩
  have hadd (x : ℝ) : ContinuousAt (fun t : ℝ => x + t) 0 :=
    continuousAt_const.add continuousAt_id
  have hfull : InteriorShortImage (full 0) := by simpa [full] using hr
  have hfirst : InteriorShortImage (first 0) := by simpa [first] using hr
  have hsecond : InteriorShortImage (second 0) := by simpa [second] using hr
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((eventually_interior hfull (hadd _) continuousAt_const continuousAt_const).and
      ((eventually_interior hfirst continuousAt_const (hadd _) continuousAt_const).and
        (eventually_interior hsecond continuousAt_const continuousAt_const (hadd _))))
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨hf, hp, hq⟩ := hball (show t ∈ Metric.ball 0 δ by simpa [Metric.mem_ball, Real.dist_eq])
  have attains (s : Readings) (hs : InteriorShortImage s) (hne : t ≠ 0 → s ≠ r) :
      (∃ e : Edges, e.Short ∧ measure e = s) ∧ (t ≠ 0 → recover s ≠ recover r) := by
    have hs' := hs.toPositiveShortImage
    refine ⟨(short_image s).1 (Or.inr hs'), fun ht heq => hne ht ?_⟩
    calc
      s = scalarReadings (recover s).1 (recover s).2.1 (recover s).2.2 :=
        (scalar_roundtrip hs'.1).symm
      _ = scalarReadings (recover r).1 (recover r).2.1 (recover r).2.2 := by rw [heq]
      _ = r := scalar_roundtrip hr.toPositiveShortImage.1
  refine ⟨attains (full t) hf ?_, attains (first t) hp ?_, attains (second t) hq ?_⟩
  · intro ht heq
    exact ht (add_left_cancel (by simpa [full] using congrArg Readings.full heq :
      r.full + t = r.full + 0))
  · intro ht heq
    exact ht (add_left_cancel (by simpa [first] using congrArg Readings.halfFirst heq :
      r.halfFirst + t = r.halfFirst + 0))
  · intro ht heq
    exact ht (add_left_cancel (by simpa [second] using congrArg Readings.halfSecond heq :
      r.halfSecond + t = r.halfSecond + 0))

/-- Maximum absolute reading error. -/
def Readings.error (r s : Readings) : ℝ :=
  max |r.full - s.full| (max |r.halfFirst - s.halfFirst| |r.halfSecond - s.halfSecond|)

/-- Conditional inverse stability in the maximum reading error. -/
def StableOnShort (inverse : Readings → ℝ × ℝ × ℝ) : Prop :=
  ∀ r s : Readings, PositiveShortImage r → PositiveShortImage s →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ max r.full s.full →
      |(inverse r).1 - (inverse s).1| ≤ (10 / ρ) * r.error s ∧
      |(inverse r).2.1 - (inverse s).2.1| ≤ (10 / ρ) * r.error s ∧
      |(inverse r).2.2 - (inverse s).2.2| ≤ (1 / ρ + 40 / ρ ^ 2) * r.error s

private theorem cosine_error {R S P Q x y ρ ε : ℝ}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hP : 0 < P) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 2 * P * (1 + x) = R) (hs : 2 * Q * (1 + y) = S)
    (hfull : |R - S| ≤ ε) (hhalf : |P - Q| ≤ ε) :
    |x - y| ≤ (10 / ρ) * ε := by
  have hε := (abs_nonneg _).trans hfull
  have hden : ρ ≤ 4 * P := by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hx')]
  have heq : 2 * P * (x - y) = (R - S) - 2 * (1 + y) * (P - Q) := by
    linear_combination hr - hs
  have hmul : 2 * (1 + y) * |P - Q| ≤ 4 * ε :=
    mul_le_mul (by linarith) hhalf (abs_nonneg _) (by norm_num)
  have hbound : 2 * P * |x - y| ≤ 5 * ε := by
    rw [← abs_of_pos (mul_pos two_pos hP), ← abs_mul, heq]
    calc
      _ ≤ |R - S| + |2 * (1 + y) * (P - Q)| := abs_sub _ _
      _ ≤ 5 * ε := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 + y))]
        linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  nlinarith [mul_le_mul_of_nonneg_right hden (abs_nonneg (x - y))]

private theorem fullFactor_error {x y X Y δ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hX : X ∈ Set.Icc (0 : ℝ) 1) (hY : Y ∈ Set.Icc (0 : ℝ) 1)
    (hdx : |X - x| ≤ δ) (hdy : |Y - y| ≤ δ) :
    |fullFactor X Y - fullFactor x y| ≤ 4 * δ := by
  let u := fun t : ℝ => x + t * (X - x)
  let v := fun t : ℝ => y + t * (Y - y)
  let g := fun t => fullFactor (u t) (v t)
  let d := fun t => -4 * u t * (1 - v t ^ 2) * (X - x) -
    4 * v t * (1 - u t ^ 2) * (Y - y)
  have hd (t : ℝ) : HasDerivAt g (d t) t := by
    have hu : HasDerivAt u (X - x) t := by
      simpa [u] using ((hasDerivAt_id t).mul_const (X - x)).const_add x
    have hv : HasDerivAt v (Y - y) t := by
      simpa [v] using ((hasDerivAt_id t).mul_const (Y - y)).const_add y
    convert (((hu.pow 2).const_sub 1).const_mul 2).mul ((hv.pow 2).const_sub 1) using 1
    · funext z
      simp only [g, fullFactor, Pi.mul_apply, Pi.pow_apply]
    · simp only [d, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      ring
  have hseg {a b t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
      (ht : t ∈ Set.Icc (0 : ℝ) 1) : a + t * (b - a) ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    obtain ⟨ht, ht'⟩ := ht
    exact ⟨by nlinarith [mul_nonneg ht hb, mul_nonneg (sub_nonneg.mpr ht') ha],
      by nlinarith [mul_nonneg ht (sub_nonneg.mpr hb'),
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha')]⟩
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖d t‖ ≤ 4 * δ := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    obtain ⟨hu, hu'⟩ := hseg hx hX ht'
    obtain ⟨hv, hv'⟩ := hseg hy hY ht'
    change 0 ≤ u t at hu
    change u t ≤ 1 at hu'
    change 0 ≤ v t at hv
    change v t ≤ 1 at hv'
    have hu₂ : 0 ≤ 1 - u t ^ 2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
    have hv₂ : 0 ≤ 1 - v t ^ 2 := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv')]
    have huv : 0 ≤ 1 - u t * v t := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hv')]
    have hgrad : u t * (1 - v t ^ 2) + v t * (1 - u t ^ 2) ≤ 1 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv')) huv,
        sq_nonneg (u t * v t)]
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |(-4 * u t * (1 - v t ^ 2)) * (X - x)| +
          |(4 * v t * (1 - u t ^ 2)) * (Y - y)| := abs_sub _ _
      _ = 4 * u t * (1 - v t ^ 2) * |X - x| +
          4 * v t * (1 - u t ^ 2) * |Y - y| := by
        rw [abs_mul, abs_mul (4 * v t * (1 - u t ^ 2)),
          abs_of_nonpos (by nlinarith only [mul_nonneg hu hv₂] : -4 * u t * (1 - v t ^ 2) ≤ 0),
          abs_of_nonneg (by nlinarith only [mul_nonneg hv hu₂] : 0 ≤ 4 * v t * (1 - u t ^ 2))]
        ring
      _ ≤ 4 * (u t * (1 - v t ^ 2) + v t * (1 - u t ^ 2)) * δ := by
        linarith [mul_le_mul_of_nonneg_left hdx
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu) hv₂),
          mul_le_mul_of_nonneg_left hdy
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hv) hu₂)]
      _ ≤ 4 * δ := by
        nlinarith [mul_le_mul_of_nonneg_right hgrad ((abs_nonneg _).trans hdx)]
  simpa [g, u, v, Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hd t).hasDerivWithinAt) hbound

private theorem inverse_stable_one_side (r s : Readings)
    (hr : PositiveShortImage r) (hs : PositiveShortImage s)
    (ρ : ℝ) (hρ : 0 < ρ) (hrρ : ρ ≤ r.full) :
    |(recover r).1 - (recover s).1| ≤ (10 / ρ) * r.error s ∧
    |(recover r).2.1 - (recover s).2.1| ≤ (10 / ρ) * r.error s ∧
    |(recover r).2.2 - (recover s).2.2| ≤ (1 / ρ + 40 / ρ ^ 2) * r.error s := by
  let ε := r.error s
  have hR : |r.full - s.full| ≤ ε := le_max_left _ _
  have hP : |r.halfFirst - s.halfFirst| ≤ ε := (le_max_left _ _).trans (le_max_right _ _)
  have hQ : |r.halfSecond - s.halfSecond| ≤ ε := (le_max_right _ _).trans (le_max_right _ _)
  have hf (t : Readings) (ht : PositiveImage t) : 2 * t.halfFirst * (1 + t.cosFirst) = t.full := by
    unfold Readings.cosFirst
    field_simp [ht.2.1.ne']
    ring
  have hg (t : Readings) (ht : PositiveImage t) :
      2 * t.halfSecond * (1 + t.cosSecond) = t.full := by
    unfold Readings.cosSecond
    field_simp [ht.2.2.1.ne']
    ring
  have hx := cosine_error hρ hrρ hr.1.2.1 hr.1.2.2.2.2.1.le
    hs.2.1 hs.1.2.2.2.2.1.le (hf r hr.1) (hf s hs.1) hR hP
  have hy := cosine_error hρ hrρ hr.1.2.2.1 hr.1.2.2.2.2.2.2.1.le
    hs.2.2 hs.1.2.2.2.2.2.2.1.le (hg r hr.1) (hg s hs.1) hR hQ
  refine ⟨hx, hy, ?_⟩
  let D := fullFactor r.cosFirst r.cosSecond
  let E := fullFactor s.cosFirst s.cosSecond
  have hD := hrρ.trans hr.1.2.2.2.2.2.2.2
  have hD₀ : 0 < D := hρ.trans_le hD
  have hE₀ : 0 < E := hs.1.1.trans_le hs.1.2.2.2.2.2.2.2
  have hδ : |D - E| ≤ 4 * ((10 / ρ) * ε) := fullFactor_error
    ⟨hs.2.1, hs.1.2.2.2.2.1.le⟩ ⟨hs.2.2, hs.1.2.2.2.2.2.2.1.le⟩
    ⟨hr.2.1, hr.1.2.2.2.2.1.le⟩ ⟨hr.2.2, hr.1.2.2.2.2.2.2.1.le⟩ hx hy
  have hκ : 0 ≤ s.full / E := div_nonneg hs.1.1.le hE₀.le
  have hκ' : s.full / E ≤ 1 := (div_le_one hE₀).2 hs.1.2.2.2.2.2.2.2
  have hsum : 0 ≤ ε + 4 * ((10 / ρ) * ε) := by
    have := (abs_nonneg _).trans hR
    positivity
  change |r.full / D - s.full / E| ≤ _
  calc
    _ = |((r.full - s.full) - (s.full / E) * (D - E)) / D| := by
      congr 1
      field_simp
      ring
    _ ≤ (ε + 4 * ((10 / ρ) * ε)) / D := by
      rw [abs_div, abs_of_pos hD₀]
      apply div_le_div_of_nonneg_right _ hD₀.le
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add hR ((mul_le_of_le_one_left (abs_nonneg _) hκ').trans hδ)
    _ ≤ (ε + 4 * ((10 / ρ) * ε)) / ρ := div_le_div_of_nonneg_left hsum hρ hD
    _ = (1 / ρ + 40 / ρ ^ 2) * ε := by ring

/-- The inverse bounds hold with separation of the larger full reading. -/
theorem inverse_stable : StableOnShort recover := by
  intro r s hr hs ρ hρ hmax
  rcases le_total s.full r.full with h | h
  · exact inverse_stable_one_side r s hr hs ρ hρ ((max_eq_left h) ▸ hmax)
  · have hsym : s.error r = r.error s := by
      unfold Readings.error
      rw [abs_sub_comm s.full, abs_sub_comm s.halfFirst, abs_sub_comm s.halfSecond]
    obtain ⟨hx, hy, hk⟩ := inverse_stable_one_side s r hs hr ρ hρ ((max_eq_right h) ▸ hmax)
    rw [hsym, abs_sub_comm (recover s).1] at hx
    rw [hsym, abs_sub_comm (recover s).2.1] at hy
    rw [hsym, abs_sub_comm (recover s).2.2] at hk
    exact ⟨hx, hy, hk⟩

end

end D5.S3.Quantum.Gauge.ConstantSU2Plaquette
