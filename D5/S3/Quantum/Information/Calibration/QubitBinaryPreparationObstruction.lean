/- GID: D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction
   mirror-E: none(waiver:registration-template-not-established)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.claim; result=D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.result; claim=D5/S3/Quantum/Information/Calibration/QubitBinaryPreparationObstruction.claim
   digest: Binary preparation calibration on the closed qubit Bloch ball does not determine its Euclidean trace metric. -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic

/-! Binary calibration and an explicit countermetric at the affine closed-Bloch-ball interface. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction

open Set
open scoped InnerProductSpace

abbrev Bloch := EuclideanSpace ℝ (Fin 3)

/-- The polynomial feature used in the binary-calibrated countermetric. -/
def feature (x : Bloch) : ℝ := (2 - ‖x‖ ^ 2) * x 0 * x 1 / Real.sqrt 3

private def certificate (u : ℝ) : ℝ :=
  -16 * u ^ 5 + 88 * u ^ 4 - 185 * u ^ 3 + 176 * u ^ 2 - 73 * u + 12

private theorem certificate_nonneg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ certificate u := by
  rcases le_total u (1 / 2) with h | h
  · have h0 : 0 ≤ 2 * u := by linarith [hu.1]
    have h1 : 0 ≤ 1 - 2 * u := by linarith
    have he : certificate u =
        12 * (1 - 2*u)^5 + (47/2 : ℝ) * (2*u) * (1-2*u)^4 +
        18 * (2*u)^2 * (1-2*u)^3 + (79/8 : ℝ) * (2*u)^3 * (1-2*u)^2 +
        (21/4 : ℝ) * (2*u)^4 * (1-2*u) + (11/8 : ℝ) * (2*u)^5 := by
      unfold certificate
      ring
    rw [he]
    positivity
  · have h0 : 0 ≤ 2 * u - 1 := by linarith
    have h1 : 0 ≤ 2 - 2 * u := by linarith [hu.2]
    have he : certificate u =
        (11/8 : ℝ) * (2-2*u)^5 + (17/2 : ℝ) * (2*u-1) * (2-2*u)^4 +
        (183/8 : ℝ) * (2*u-1)^2 * (2-2*u)^3 +
        (101/4 : ℝ) * (2*u-1)^3 * (2-2*u)^2 +
        12 * (2*u-1)^4 * (2-2*u) + 2 * (2*u-1)^5 := by
      unfold certificate
      ring
    rw [he]
    positivity

private theorem polynomial_bound (u t : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1-u+t) * u * ((2-u)^2 - (4-3*u)*t) ≤ 3/4 := by
  have hk : 0 < 4 - 3*u := by linarith [hu.2]
  have hp := certificate_nonneg u hu
  have hs : 0 ≤ u * (2*(4-3*u)*t-u*(3-2*u))^2 := mul_nonneg hu.1 (sq_nonneg _)
  have he : 4*(4-3*u)*(3/4 - (1-u+t)*u*((2-u)^2-(4-3*u)*t)) =
      certificate u + u*(2*(4-3*u)*t-u*(3-2*u))^2 := by
    unfold certificate
    ring
  have hn : 0 ≤ 4*(4-3*u)*(3/4 - (1-u+t)*u*((2-u)^2-(4-3*u)*t)) := by
    rw [he]
    exact add_nonneg hp hs
  nlinarith only [hn, hk]

private def numerator (x v : Bloch) : ℝ :=
  (2-‖x‖^2)*(x 0*v 1+x 1*v 0) - 2*⟪x,v⟫_ℝ*x 0*x 1

private theorem numerator_sq_bound (x v : Bloch) (hv : ‖v‖ = 1) :
    numerator x v ^ 2 ≤ ‖x‖^2 * ((2-‖x‖^2)^2 - (4-3*‖x‖^2)*⟪x,v⟫_ℝ^2) := by
  let Qx : Bloch := WithLp.toLp 2 ![x 1, x 0, 0]
  let w : Bloch := (2-‖x‖^2) • v - ⟪x,v⟫_ℝ • x
  have hQ : ‖Qx‖^2 ≤ ‖x‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [Qx]
    nlinarith only [sq_nonneg (x 2)]
  have hW : ‖w‖^2 = (2-‖x‖^2)^2 - (4-3*‖x‖^2)*⟪x,v⟫_ℝ^2 := by
    simp only [w, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hv, mul_one, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm v x]
    ring
  have he : ⟪Qx,w⟫_ℝ = numerator x v := by
    simp [Qx, w, numerator, PiLp.inner_apply, Fin.sum_univ_three,
      inner_sub_right, inner_smul_right]
    ring
  have hcs := real_inner_mul_inner_self_le Qx w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he] at hcs
  calc numerator x v ^ 2 ≤ ‖Qx‖^2 * ‖w‖^2 := by nlinarith only [hcs]
    _ ≤ ‖x‖^2 * ‖w‖^2 := mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
    _ = _ := by rw [hW]

private theorem chord_derivative_sq (x v : Bloch) (hx : ‖x‖ ≤ 1) (hv : ‖v‖ = 1) :
    (1-‖x‖^2+⟪x,v⟫_ℝ^2) * (numerator x v / Real.sqrt 3)^2 ≤ 1/4 := by
  have hu : ‖x‖^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [norm_nonneg x]⟩
  have hR : 0 ≤ 1-‖x‖^2+⟪x,v⟫_ℝ^2 := by nlinarith [sq_nonneg ⟪x,v⟫_ℝ, hu.2]
  have h := mul_le_mul_of_nonneg_left (numerator_sq_bound x v hv) hR
  have hp := polynomial_bound (‖x‖^2) (⟪x,v⟫_ℝ^2) hu
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith only [h, hp]

private theorem feature_hasDerivAt (a d : Bloch) (t : ℝ) :
    HasDerivAt (fun s : ℝ => feature (a+s•d))
      (numerator (a+t•d) d / Real.sqrt 3) t := by
  have hline : HasDerivAt (fun s : ℝ => a+s•d) d t := by
    simpa only [one_smul] using! ((hasDerivAt_id t).smul_const d).const_add a
  have hcoord (i : Fin 3) : HasDerivAt (fun s : ℝ => (a+s•d) i) (d i) t := by
    change HasDerivAt (fun s : ℝ => a i+s*d i) (d i) t
    simpa only [one_mul] using! ((hasDerivAt_id t).mul_const (d i)).const_add (a i)
  have hn := hline.inner ℝ hline
  have h := (((hasDerivAt_const t (2 : ℝ)).sub hn).mul (hcoord 0)).mul (hcoord 1)
  convert h.div_const (Real.sqrt 3) using 1
  · simp only [feature, real_inner_self_eq_norm_sq, Pi.mul_apply, Pi.sub_apply]
  · simp only [numerator, real_inner_comm d (a+t•d), real_inner_self_eq_norm_sq,
      Pi.mul_apply, Pi.sub_apply]
    ring

private theorem line_mem_ball (a b : Bloch) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖a+t•(b-a)‖ ≤ 1 := by
  have he : a+t•(b-a) = (1-t)•a+t•b := by module
  rw [he]
  calc ‖(1-t)•a+t•b‖ ≤ ‖(1-t)•a‖+‖t•b‖ := norm_add_le _ _
    _ = (1-t)*‖a‖+t*‖b‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
    _ ≤ (1-t)*1+t*1 := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb ht.1)
    _ = 1 := by ring

private theorem chord_length_sq (x v : Bloch) (hv : ‖v‖ = 1) (s t : ℝ)
    (hs : ‖x + s • v‖ ≤ 1) (ht : ‖x + t • v‖ ≤ 1) :
    (t-s)^2 ≤ 4*(1-‖x‖^2+⟪x,v⟫_ℝ^2) := by
  have hs2 : ‖x + s • v‖^2 ≤ 1 := by nlinarith [norm_nonneg (x+s•v)]
  have ht2 : ‖x + t • v‖^2 ≤ 1 := by nlinarith [norm_nonneg (x+t•v)]
  simp only [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    sq_abs, hv, mul_one] at hs2 ht2
  nlinarith only [hs2, ht2, sq_nonneg (2*⟪x,v⟫_ℝ+s+t)]

private theorem binary_derivative_bound (a b : Bloch) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |numerator (a+t•(b-a)) (b-a) / Real.sqrt 3| ≤ 1 := by
  by_cases hd : b-a = 0
  · simp [hd, numerator]
  let L := ‖b-a‖
  have hL : 0 < L := norm_pos_iff.mpr hd
  let v : Bloch := L⁻¹ • (b-a)
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, L, hd]
  have hdv : b-a = L•v := by simp [v, smul_smul, ne_of_gt hL]
  let x := a+t•(b-a)
  have hx : ‖x‖ ≤ 1 := line_mem_ball a b ha hb t ht
  have hsa : x+(-t*L)•v = a := by rw [mul_smul, ← hdv]; dsimp [x]; module
  have htb : x+((1-t)*L)•v = b := by rw [mul_smul, ← hdv]; dsimp [x]; module
  have hlen := chord_length_sq x v hv (-t*L) ((1-t)*L) (hsa ▸ ha) (htb ▸ hb)
  have hlen' : L^2 ≤ 4*(1-‖x‖^2+⟪x,v⟫_ℝ^2) := by
    convert hlen using 1; ring
  have hder := chord_derivative_sq x v hx hv
  have hmul := mul_le_mul_of_nonneg_right hlen' (sq_nonneg (numerator x v / Real.sqrt 3))
  have hn : numerator x (b-a) / Real.sqrt 3 = L*(numerator x v / Real.sqrt 3) := by
    rw [hdv]
    simp [numerator, inner_smul_right]
    ring
  change |numerator x (b-a) / Real.sqrt 3| ≤ 1
  rw [hn]
  have hsq : (L*(numerator x v / Real.sqrt 3))^2 ≤ 1 := by
    nlinarith only [hmul, hder]
  nlinarith only [hsq, sq_abs (L*(numerator x v / Real.sqrt 3)),
    abs_nonneg (L*(numerator x v / Real.sqrt 3))]

/-- Exact binary reverse calibration of the polynomial feature on the unit Bloch ball. -/
theorem binary_feature_bound (a b : Bloch) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    |feature ((1-p)•a+p•b)-feature ((1-q)•a+q•b)| ≤ |p-q| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => (feature_hasDerivAt a (b-a) t).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using binary_derivative_bound a b ha hb t ht)
    (convex_Icc (0 : ℝ) 1) hq hp
  have he (t : ℝ) : a+t•(b-a) = (1-t)•a+t•b := by module
  simpa only [he, Real.norm_eq_abs, one_mul] using h

/-- Closed unit Bloch ball, with its existing Euclidean carrier. -/
abbrev Ball := {x : Bloch // ‖x‖ ≤ 1}

/-- The affine interface: all ambient affine maps preserving the closed Bloch ball.
No identification with the set of completely positive maps is asserted. -/
abbrev BallMap := {T : Bloch →ᵃ[ℝ] Bloch // ∀ x : Bloch, ‖x‖ ≤ 1 → ‖T x‖ ≤ 1}

private def identityMap : BallMap := ⟨AffineMap.id ℝ Bloch, fun _ hx => hx⟩

private def composeMap (T S : BallMap) : BallMap :=
  ⟨T.val.comp S.val, fun x hx => T.property _ (S.property x hx)⟩

/-- An affine map at the closed-ball interface acts on physical points. -/
def act (T : BallMap) (x : Ball) : Ball := ⟨T.val x.val, T.property x.val x.property⟩

/-- The Bloch expression for qubit trace distance. -/
def traceDistance (x y : Ball) : ℝ := ‖x.val-y.val‖/2

/-- Binary preparation with probability t on the second state. -/
def mix (a b : Ball) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Ball :=
  ⟨a.val+t•(b.val-a.val), line_mem_ball _ _ a.property b.property t ht⟩

private def probeDistance (T : BallMap) (x y : Ball) : ℝ :=
  max (traceDistance (act T x) (act T y)) |feature (T.val x.val)-feature (T.val y.val)|

/-- Supremum over the affine semigroup of the trace distance and feature gap.
Including the trace term inside the supremum makes composition closure explicit. -/
def counterDistance (x y : Ball) : ℝ := sSup (Set.range fun T : BallMap => probeDistance T x y)

private theorem probes_nonempty (x y : Ball) :
    (Set.range fun T : BallMap => probeDistance T x y).Nonempty :=
  ⟨probeDistance identityMap x y, ⟨identityMap, rfl⟩⟩

private theorem trace_le_one (x y : Ball) : traceDistance x y ≤ 1 := by
  have h := norm_sub_le x.val y.val
  dsimp [traceDistance]
  linarith [x.property, y.property]

private theorem probe_le_one (T : BallMap) (x y : Ball) : probeDistance T x y ≤ 1 := by
  apply max_le (trace_le_one _ _)
  simpa using binary_feature_bound (T.val y.val) (T.val x.val)
    (T.property _ y.property) (T.property _ x.property) 1 0 (by norm_num) (by norm_num)

private theorem probes_bounded (x y : Ball) :
    BddAbove (Set.range fun T : BallMap => probeDistance T x y) :=
  ⟨1, by rintro _ ⟨T,rfl⟩; exact probe_le_one T x y⟩

private theorem probe_le_counter (T : BallMap) (x y : Ball) :
    probeDistance T x y ≤ counterDistance x y := le_csSup (probes_bounded x y) ⟨T,rfl⟩

private theorem trace_le_counter (x y : Ball) : traceDistance x y ≤ counterDistance x y :=
  (le_max_left _ _).trans (probe_le_counter identityMap x y)

private theorem counter_self (x : Ball) : counterDistance x x = 0 := by
  apply le_antisymm
  · apply csSup_le (probes_nonempty x x)
    rintro _ ⟨T,rfl⟩
    simp [probeDistance, traceDistance, act]
  · exact (by simp [traceDistance] : (0 : ℝ) ≤ traceDistance x x).trans (trace_le_counter x x)

private theorem counter_symm (x y : Ball) : counterDistance x y = counterDistance y x := by
  unfold counterDistance
  have he : (fun T : BallMap => probeDistance T x y) = (fun T : BallMap => probeDistance T y x) := by
    funext T
    simp only [probeDistance, traceDistance, norm_sub_rev, abs_sub_comm]
  rw [he]

private theorem probe_triangle (T : BallMap) (x y z : Ball) :
    probeDistance T x z ≤ probeDistance T x y+probeDistance T y z := by
  apply max_le
  · have h := norm_sub_le_norm_sub_add_norm_sub (T.val x.val) (T.val y.val) (T.val z.val)
    have hx := le_max_left (traceDistance (act T x) (act T y))
      |feature (T.val x.val)-feature (T.val y.val)|
    have hy := le_max_left (traceDistance (act T y) (act T z))
      |feature (T.val y.val)-feature (T.val z.val)|
    dsimp [probeDistance, traceDistance, act] at *
    linarith
  · exact (abs_sub_le (feature (T.val x.val)) (feature (T.val y.val)) (feature (T.val z.val))).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

private theorem counter_triangle (x y z : Ball) :
    counterDistance x z ≤ counterDistance x y+counterDistance y z := by
  apply csSup_le (probes_nonempty x z)
  rintro _ ⟨T,rfl⟩
  exact (probe_triangle T x y z).trans (add_le_add (probe_le_counter T x y) (probe_le_counter T y z))

private theorem counter_separates (x y : Ball) (h : counterDistance x y = 0) : x = y := by
  have hl := trace_le_counter x y
  rw [h] at hl
  have hn : ‖x.val-y.val‖ = 0 := by dsimp [traceDistance] at hl; linarith [norm_nonneg (x.val-y.val)]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))

/-- The constructed distance is an actual metric on the closed unit Bloch ball. -/
@[instance_reducible] def counterMetric : MetricSpace Ball where
  dist := counterDistance
  dist_self := counter_self
  dist_comm := counter_symm
  dist_triangle := counter_triangle
  eq_of_dist_eq_zero := fun {x y} => counter_separates x y

private theorem affine_mix (T : BallMap) (a b : Ball) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    T.val (mix a b t ht).val = (1-t)•(T.val a.val)+t•(T.val b.val) := by
  change T.val (a.val+t•(b.val-a.val)) = _
  rw [add_comm a.val, ← vadd_eq_add, T.val.map_vadd, T.val.linear.map_smul]
  change t • T.val.linear (b.val -ᵥ a.val) +ᵥ T.val a.val = _
  rw [T.val.linear_apply_vsub]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

private theorem probe_binary (T : BallMap) (a b : Ball) (p q : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    probeDistance T (mix a b p hp) (mix a b q hq) ≤ |p-q| := by
  apply max_le
  · dsimp [traceDistance, act]
    rw [affine_mix, affine_mix]
    have he : (1-p)•T.val a.val+p•T.val b.val-((1-q)•T.val a.val+q•T.val b.val) =
        (p-q)•(T.val b.val-T.val a.val) := by module
    rw [he, norm_smul, Real.norm_eq_abs]
    have h := norm_sub_le (T.val b.val) (T.val a.val)
    have hb := T.property _ b.property
    have ha := T.property _ a.property
    have h2 : ‖T.val b.val-T.val a.val‖ ≤ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (p-q))]
  · rw [affine_mix, affine_mix]
    exact binary_feature_bound _ _ (T.property _ a.property) (T.property _ b.property) p q hp hq

/-- Binary preparation is calibrated exactly by classical binary total variation as an upper bound. -/
theorem counter_binary (a b : Ball) (p q : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    counterDistance (mix a b p hp) (mix a b q hq) ≤ |p-q| := by
  apply csSup_le (probes_nonempty _ _)
  rintro _ ⟨T,rfl⟩
  exact probe_binary T a b p q hp hq

/-- Data processing holds under every affine endomorphism preserving the closed ball. -/
theorem counter_data_processing (S : BallMap) (x y : Ball) :
    counterDistance (act S x) (act S y) ≤ counterDistance x y := by
  apply csSup_le (probes_nonempty _ _)
  rintro _ ⟨T,rfl⟩
  exact probe_le_counter (composeMap T S) x y

/-- Preparations from antipodal pure endpoints attain classical binary total variation. -/
theorem diameter_calibration (a b : Ball) (hab : ‖b.val - a.val‖ = 2) (p q : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    counterDistance (mix a b p hp) (mix a b q hq) = |p-q| := by
  apply le_antisymm (counter_binary a b p q hp hq)
  have he : traceDistance (mix a b p hp) (mix a b q hq) = |p-q| := by
    dsimp [traceDistance, mix]
    rw [show a.val+p•(b.val-a.val)-(a.val+q•(b.val-a.val)) =
      (p-q)•(b.val-a.val) by module, norm_smul, Real.norm_eq_abs, hab]
    ring
  rw [← he]
  exact trace_le_counter _ _

/-- First exact witness: the Bloch vector (3/4,0,0). -/
def witnessLeft : Ball := ⟨WithLp.toLp 2 ![(3/4 : ℝ),0,0], by
  have h : ‖(WithLp.toLp 2 ![(3/4 : ℝ),0,0] : Bloch)‖^2 = 9/16 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(3/4 : ℝ),0,0] : Bloch)]⟩

/-- Second exact witness: the Bloch vector (3/4,1/8,0). -/
def witnessRight : Ball := ⟨WithLp.toLp 2 ![(3/4 : ℝ),(1/8 : ℝ),0], by
  have h : ‖(WithLp.toLp 2 ![(3/4 : ℝ),(1/8 : ℝ),0] : Bloch)‖^2 = 37/64 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(3/4 : ℝ),(1/8 : ℝ),0] : Bloch)]⟩

/-- Exact strict gap, witnessed by the identity affine map. -/
theorem strict_witness :
    traceDistance witnessLeft witnessRight = 1/16 ∧
    273/(2048*Real.sqrt 3) ≤ counterDistance witnessLeft witnessRight ∧
    (1/16 : ℝ) < 273/(2048*Real.sqrt 3) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖witnessLeft.val-witnessRight.val‖^2 = 1/64 := by
    norm_num [witnessLeft, witnessRight, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hd : traceDistance witnessLeft witnessRight = 1/16 := by
    dsimp [traceDistance]
    nlinarith [norm_nonneg (witnessLeft.val-witnessRight.val)]
  have hfeature : |feature witnessLeft.val-feature witnessRight.val| = 273/(2048*Real.sqrt 3) := by
    norm_num [feature, witnessLeft, witnessRight, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, abs_mul, abs_div, abs_of_pos hs]
    ring
  refine ⟨hd, ?_, ?_⟩
  · rw [← hfeature]
    exact (le_max_right _ _).trans (probe_le_counter identityMap witnessLeft witnessRight)
  · apply (lt_div_iff₀ (by positivity : 0 < 2048*Real.sqrt 3)).mpr
    nlinarith only [hs2, hs]

/-- Uniqueness under metric laws, forward trace domination, binary preparation,
same-ball affine data processing and exact commuting-diameter calibration. -/
def claim : Prop := ∀ m : MetricSpace Ball,
  (∀ x y : Ball, traceDistance x y ≤ m.dist x y) →
  (∀ (a b : Ball) (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1),
    m.dist (mix a b p hp) (mix a b q hq) ≤ |p-q|) →
  (∀ (T : BallMap) (x y : Ball), m.dist (act T x) (act T y) ≤ m.dist x y) →
  (∀ (a b : Ball), ‖b.val - a.val‖ = 2 →
    ∀ (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1),
      m.dist (mix a b p hp) (mix a b q hq) = |p-q|) →
  ∀ x y : Ball, m.dist x y = traceDistance x y

/-- Two preparation labels do not force trace-distance uniqueness, even with
data processing under every ball-preserving affine endomorphism. -/
theorem result : ¬ claim := by
  intro h
  have he := h counterMetric trace_le_counter counter_binary counter_data_processing
    diameter_calibration witnessLeft witnessRight
  change counterDistance witnessLeft witnessRight = traceDistance witnessLeft witnessRight at he
  rcases strict_witness with ⟨hd,hl,hs⟩
  linarith

#print axioms result
#print axioms binary_feature_bound

end D5.S3.Quantum.Information.Calibration.QubitBinaryPreparationObstruction
