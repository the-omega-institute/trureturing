/- GID: D5/S3/Geometry/UnitQuaternions/PinnedSpinLinkAction
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PinnedSpinLinkAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp fixed five-face spin-link minimum and equality up to independent signs. -/

import D5.S3.Geometry.UnitQuaternions.UnitQuaternionMetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import D5.S3.Geometry.UnitQuaternions.ProjectiveArc.ShortArcWeightedSplit

/-! Omega original.

Sharp fixed five-face spin-link minimum and equality up to independent signs.
-/

set_option autoImplicit false

open scoped Quaternion InnerProductSpace

namespace D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction

open Omega.Geometry.UnitQuaternion (norm_coe ofUnit)
open PositiveWeightComparison (action defect defect_projectiveAngle projectiveAngle)

noncomputable section

local notation "U" => unitary ℍ[ℝ]

/-- The graph convention for traversing path i and then the inverse of path j. -/
def faceDefect (p q : U) : ℝ := 1 - (((q⁻¹ * p : U) : ℍ[ℝ]).re) ^ 2

theorem orderedLoop_re (p q : U) :
    (((q⁻¹ * p : U) : ℍ[ℝ]).re) = ⟪(p : ℍ[ℝ]), (q : ℍ[ℝ])⟫_ℝ := by
  rw [Quaternion.inner_def, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  simp only [Quaternion.re_mul]
  ring

theorem faceDefect_eq_defect (p q : U) :
    faceDefect p q = defect (projectiveAngle (p : ℍ[ℝ]) (q : ℍ[ℝ])) := by
  rw [faceDefect, orderedLoop_re, defect_projectiveAngle (norm_coe p) (norm_coe q)]

/-- The five accepted faces in f01, f02, f12, f13, f24 order. -/
def fixedAction (A B u v w : U) : ℝ :=
  (faceDefect u v + faceDefect u w) + (425 / 336 : ℝ) * faceDefect v w +
    ((625 / 429 : ℝ) * faceDefect v A + faceDefect w B)

theorem fixedAction_eq_action (A B u v w : U) :
    fixedAction A B u v w =
      action 1 1 (425 / 336) (625 / 429) 1
        (A : ℍ[ℝ]) (B : ℍ[ℝ]) (u : ℍ[ℝ]) (v : ℍ[ℝ]) (w : ℍ[ℝ]) := by
  simp only [fixedAction, action, faceDefect_eq_defect, one_mul]
  rw [PositiveWeightComparison.projectiveAngle_comm (u : ℍ[ℝ]) (v : ℍ[ℝ]),
    PositiveWeightComparison.projectiveAngle_comm (v : ℍ[ℝ]) (A : ℍ[ℝ])]

/-- The oriented plane spanned by the quaternion identity and a fixed imaginary unit. -/
def planeUnit (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : U :=
  ofUnit ⟨x, 0, y, 0⟩ (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self]
    simpa [Quaternion.normSq_def, pow_two] using h)

theorem faceDefect_planeUnit (s t x y : ℝ) (h₁ : s ^ 2 + t ^ 2 = 1)
    (h₂ : x ^ 2 + y ^ 2 = 1) :
    faceDefect (planeUnit s t h₁) (planeUnit x y h₂) = 1 - (s * x + t * y) ^ 2 := by
  rw [faceDefect, orderedLoop_re]
  simp [planeUnit, Quaternion.inner_def]

def pinA : U := planeUnit (3 / 5) (4 / 5) (by norm_num)
def pinB : U := planeUnit (-3 / 5) (4 / 5) (by norm_num)

def witnessU : U := planeUnit (Real.sqrt (1 / 50)) (7 * Real.sqrt (1 / 50)) (by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 50 by norm_num)
  nlinarith)
def witnessV : U := planeUnit (7 / 25) (24 / 25) (by norm_num)
def witnessW : U := planeUnit 0 1 (by norm_num)

theorem fixedAction3432_witness_faceDefects :
    faceDefect witnessU witnessV = 1 / 50 ∧
    faceDefect witnessU witnessW = 1 / 50 ∧
    faceDefect witnessV witnessW = 49 / 625 ∧
    faceDefect witnessV pinA = 1936 / 15625 ∧
    faceDefect witnessW pinB = 9 / 25 := by
  unfold pinA pinB witnessU witnessV witnessW
  simp only [faceDefect_planeUnit]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 50 by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf at h ⊢ <;> linarith

theorem fixedAction3432_witness_value :
    fixedAction pinA pinB witnessU witnessV witnessW = 10603 / 15600 := by
  obtain ⟨h01, h02, h12, h13, h24⟩ := fixedAction3432_witness_faceDefects
  norm_num [fixedAction, h01, h02, h12, h13, h24]

theorem fixedAction3432_coincident_value :
    fixedAction pinA pinB pinA pinA pinA = 576 / 625 := by
  unfold fixedAction pinA pinB
  norm_num [faceDefect_planeUnit]

/-- Equality of physical rotation representatives in the unit-quaternion model. -/
def sameRotation (q r : U) : Prop :=
  (q : ℍ[ℝ]) = (r : ℍ[ℝ]) ∨ (q : ℍ[ℝ]) = -(r : ℍ[ℝ])

/-- Apply the short-arc comparison to the fixed loop action. -/
private theorem fixedAction3432_at_middle_angle {d : ℝ} (hd₀ : 0 < d)
    (hdδ : d < Real.arccos (7 / 25)) :
    let δ := Real.arccos (7 / 25)
    let F : ℍ[ℝ] := (planeUnit (-4 / 5) (3 / 5) (by norm_num) : ℍ[ℝ])
    let q := PositiveWeightComparison.pinArc (pinA : ℍ[ℝ]) F
    let x := PositiveWeightComparison.splitAngle (625 / 429) 1 (δ - d)
    let s := PositiveWeightComparison.splitAngle 1 1 d
    let E := PositiveWeightComparison.splitMinimum 1 1 d + (425 / 336 : ℝ) * defect d +
      PositiveWeightComparison.splitMinimum (625 / 429) 1 (δ - d)
    ∀ u v w : U, projectiveAngle (v : ℍ[ℝ]) (w : ℍ[ℝ]) = d →
      E ≤ fixedAction pinA pinB u v w ∧
        (fixedAction pinA pinB u v w = E ↔
          ((v : ℍ[ℝ]) = q x ∨ (v : ℍ[ℝ]) = -q x) ∧
          ((u : ℍ[ℝ]) = q (x + s) ∨ (u : ℍ[ℝ]) = -q (x + s)) ∧
          ((w : ℍ[ℝ]) = q (x + d) ∨ (w : ℍ[ℝ]) = -q (x + d))) := by
  let I : ℍ[ℝ] := 1
  let J : ℍ[ℝ] := witnessW
  have hI : ‖I‖ = 1 := norm_one
  have hJ : ‖J‖ = 1 := norm_coe witnessW
  have hIJ : ⟪I, J⟫_ℝ = 0 := by simp [I, J, witnessW, planeUnit, Quaternion.inner_def]
  have hA : (3 / 5 : ℝ) • I + (4 / 5 : ℝ) • J = (pinA : ℍ[ℝ]) := by
    ext <;> norm_num [I, J, witnessW, planeUnit, pinA]
  have hB : (-3 / 5 : ℝ) • I + (4 / 5 : ℝ) • J = (pinB : ℍ[ℝ]) := by
    ext <;> norm_num [I, J, witnessW, planeUnit, pinB]
  have hF : (-4 / 5 : ℝ) • I + (3 / 5 : ℝ) • J =
      ((planeUnit (-4 / 5) (3 / 5) (by norm_num) : U) : ℍ[ℝ]) := by
    ext <;> norm_num [I, J, witnessW, planeUnit]
  have h := PositiveWeightComparison.fixed_middle_short_arc_split_3432
    hI hJ hIJ hd₀ hdδ (a := 1) (b := 1) (η := 425 / 336) (l := 625 / 429) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h ⊢
  rw [hA, hB, hF] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
  intro u v w hd
  rw [fixedAction_eq_action]
  exact h u v w (norm_coe u) (norm_coe v) (norm_coe w) hd

open PositiveWeightComparison (pinArc splitAmplitude splitAngle splitCost splitMinimum)

def pinSeparation : ℝ := Real.arccos (7 / 25)
def optimalSeparation : ℝ := Real.arccos (24 / 25)

/-- The least action on an ordered pin arc at fixed middle separation. -/
def reducedAction (d : ℝ) : ℝ :=
  splitMinimum 1 1 d + (425 / 336 : ℝ) * defect d +
    splitMinimum (625 / 429) 1 (pinSeparation - d)

theorem optimalSeparation_pos : 0 < optimalSeparation :=
  Real.arccos_pos.mpr (by norm_num)

theorem optimalSeparation_lt_pinSeparation : optimalSeparation < pinSeparation :=
  Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

theorem pinSeparation_lt_half_pi : pinSeparation < Real.pi / 2 :=
  Real.arccos_lt_pi_div_two.mpr (by norm_num)

private theorem reducedAction_continuous : Continuous reducedAction := by
  unfold reducedAction splitMinimum splitAmplitude defect
  fun_prop

private theorem sin_optimalSeparation : Real.sin optimalSeparation = 7 / 25 := by
  rw [optimalSeparation, Real.sin_arccos, ← Real.sqrt_sq (show (0 : ℝ) ≤ 7 / 25 by norm_num)]
  congr 1
  norm_num

private theorem cos_optimalSeparation : Real.cos optimalSeparation = 24 / 25 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private theorem sin_pinSeparation : Real.sin pinSeparation = 24 / 25 := by
  rw [pinSeparation, Real.sin_arccos, ← Real.sqrt_sq (show (0 : ℝ) ≤ 24 / 25 by norm_num)]
  congr 1
  norm_num

private theorem cos_pinSeparation : Real.cos pinSeparation = 7 / 25 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private theorem sin_outer_optimum : Real.sin (pinSeparation - optimalSeparation) = 527 / 625 := by
  rw [Real.sin_sub, sin_pinSeparation, cos_optimalSeparation,
    cos_pinSeparation, sin_optimalSeparation]
  norm_num

private theorem cos_outer_optimum : Real.cos (pinSeparation - optimalSeparation) = 336 / 625 := by
  rw [Real.cos_sub, sin_pinSeparation, cos_optimalSeparation,
    cos_pinSeparation, sin_optimalSeparation]
  norm_num

private theorem innerAmplitude_optimum : splitAmplitude 1 1 optimalSeparation = 48 / 25 := by
  rw [splitAmplitude, sin_optimalSeparation,
    ← Real.sqrt_sq (show (0 : ℝ) ≤ 48 / 25 by norm_num)]
  congr 1
  norm_num

private theorem outerAmplitude_optimum :
    splitAmplitude (625 / 429) 1 (pinSeparation - optimalSeparation) = 14756 / 10725 := by
  rw [splitAmplitude, sin_outer_optimum,
    ← Real.sqrt_sq (show (0 : ℝ) ≤ 14756 / 10725 by norm_num)]
  congr 1
  norm_num

theorem reducedAction_optimum : reducedAction optimalSeparation = 10603 / 15600 := by
  norm_num [reducedAction, splitMinimum, defect, sin_optimalSeparation,
    innerAmplitude_optimum, outerAmplitude_optimum]

/-- Strict derivative signs on the two open halves give a strict comparison
    on the whole closed pin interval, including both endpoints. -/
theorem reducedAction_lt_of_signs
    (left : ∀ d ∈ Set.Ioo 0 optimalSeparation, deriv reducedAction d < 0)
    (right : ∀ d ∈ Set.Ioo optimalSeparation pinSeparation, 0 < deriv reducedAction d)
    {d : ℝ} (hd₀ : 0 ≤ d) (hdδ : d ≤ pinSeparation) (hne : d ≠ optimalSeparation) :
    reducedAction optimalSeparation < reducedAction d := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) optimalSeparation)
        reducedAction_continuous.continuousOn (by simpa only [interior_Icc] using left)
    exact h ⟨hd₀, hlt.le⟩ ⟨optimalSeparation_pos.le, le_rfl⟩ hlt
  · have h := strictMonoOn_of_deriv_pos (convex_Icc optimalSeparation pinSeparation)
        reducedAction_continuous.continuousOn (by simpa only [interior_Icc] using right)
    exact h ⟨le_rfl, optimalSeparation_lt_pinSeparation.le⟩ ⟨hgt.le, hdδ⟩ hgt

/-- The three independent path lifts at the free edges of the fixed graph. -/
structure PathLifts where
  u : U
  v : U
  w : U

def fixedAction3432 (s : PathLifts) : ℝ := fixedAction pinA pinB s.u s.v s.w

def middleSeparation (s : PathLifts) : ℝ := projectiveAngle (s.v : ℍ[ℝ]) (s.w : ℍ[ℝ])

private theorem witness_middleSeparation :
    middleSeparation ⟨witnessU, witnessV, witnessW⟩ = optimalSeparation := by
  unfold middleSeparation projectiveAngle optimalSeparation
  congr 1
  norm_num [witnessV, witnessW, planeUnit, Quaternion.inner_def]

private theorem sameRotation_action_eq {s t : PathLifts}
    (hu : sameRotation s.u t.u) (hv : sameRotation s.v t.v) (hw : sameRotation s.w t.w) :
    fixedAction3432 s = fixedAction3432 t := by
  simp only [fixedAction3432, fixedAction_eq_action, action]
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw <;>
    simp only [hu, hv, hw, PositiveWeightComparison.projectiveAngle_neg_left,
      PositiveWeightComparison.projectiveAngle_neg_right]

private theorem fixedAction3432_at_optimalSeparation (s : PathLifts)
    (hd : middleSeparation s = optimalSeparation) :
    (10603 / 15600 : ℝ) ≤ fixedAction3432 s ∧
      (fixedAction3432 s = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW) := by
  have slice := fixedAction3432_at_middle_angle optimalSeparation_pos
    optimalSeparation_lt_pinSeparation
  dsimp only at slice
  have hs := slice s.u s.v s.w hd
  have hw := slice witnessU witnessV witnessW witness_middleSeparation
  change reducedAction optimalSeparation ≤ fixedAction3432 s ∧
    (fixedAction3432 s = reducedAction optimalSeparation ↔ _) at hs
  change _ ∧ (fixedAction pinA pinB witnessU witnessV witnessW =
    reducedAction optimalSeparation ↔ _) at hw
  rw [reducedAction_optimum] at hs hw
  have ⟨hvW, huW, hwW⟩ := hw.2.mp fixedAction3432_witness_value
  have signed_trans {p q : U} {x : ℍ[ℝ]}
      (hp : (p : ℍ[ℝ]) = x ∨ (p : ℍ[ℝ]) = -x)
      (hq : (q : ℍ[ℝ]) = x ∨ (q : ℍ[ℝ]) = -x) : sameRotation p q := by
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [sameRotation, hp, hq]
  refine ⟨hs.1, ⟨fun h => ?_, fun ⟨hu, hv, hw⟩ => ?_⟩⟩
  · obtain ⟨hv, hu, hw⟩ := hs.2.mp h
    exact ⟨signed_trans hu huW, signed_trans hv hvW, signed_trans hw hwW⟩
  · exact (sameRotation_action_eq (s := s) (t := ⟨witnessU, witnessV, witnessW⟩)
      hu hv hw).trans fixedAction3432_witness_value

private theorem splitMinimum_le_splitCost_closed {h k L s : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hs : 0 ≤ s) (hsL : s ≤ L) (hL : L < Real.pi / 2) :
    splitMinimum h k L ≤ splitCost h k L s := by
  have hL₀ := hs.trans hsL
  rcases hL₀.eq_or_lt with hzero | hpos
  · have hs' : s = 0 := le_antisymm (hsL.trans hzero.ge) hs
    subst L
    subst s
    simp [splitMinimum, splitAmplitude, splitCost, defect, Real.sqrt_sq (add_nonneg hh.le hk.le)]
  · obtain ⟨_, _, hval, hstrict⟩ :=
      PositiveWeightComparison.weighted_angle_minimum hh hk hpos hL
    by_cases heq : s = splitAngle h k L
    · rw [heq, hval]
    · rw [← hval]
      exact (hstrict s hs hsL heq).le

private theorem reducedAction_le (s : PathLifts) (hdδ : middleSeparation s ≤ pinSeparation) :
    reducedAction (middleSeparation s) ≤ fixedAction3432 s := by
  let δ := pinSeparation
  let d := middleSeparation s
  let F : U := planeUnit (-4 / 5) (3 / 5) (by norm_num)
  let q := pinArc (pinA : ℍ[ℝ]) (F : ℍ[ℝ])
  have hδ₀ : 0 ≤ δ := (optimalSeparation_pos.trans optimalSeparation_lt_pinSeparation).le
  have hδ := pinSeparation_lt_half_pi
  have horth : ⟪(pinA : ℍ[ℝ]), (F : ℍ[ℝ])⟫_ℝ = 0 := by
    norm_num [pinA, F, planeUnit, Quaternion.inner_def]
  have hzero : q 0 = (pinA : ℍ[ℝ]) := by simp [q, pinArc]
  have hend : q δ = (pinB : ℍ[ℝ]) := by
    ext <;> norm_num [q, δ, F, pinArc, pinA, pinB, planeUnit, sin_pinSeparation, cos_pinSeparation]
  obtain ⟨v, u, w, hv, hvu, huw, hw, hmid, hcost, _⟩ :=
    PositiveWeightComparison.action_pinArc_comparison (norm_coe pinA) (norm_coe F) horth
      (norm_coe s.u) (norm_coe s.v) (norm_coe s.w) hδ₀ hδ.le
      (a := 1) (b := 1) (η := 425 / 336) (l := 625 / 429) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change w - v = min (middleSeparation s) pinSeparation at hmid
  rw [min_eq_left hdδ] at hmid
  change w - v = d at hmid
  let E := action 1 1 (425 / 336) (625 / 429) 1
    (q 0) (q δ) (q u) (q v) (q w)
  have hdist {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ δ) :
      projectiveAngle (q p) (q t) = t - p :=
    PositiveWeightComparison.projectiveAngle_pinArc (norm_coe pinA) (norm_coe F) horth
      hpt (by linarith)
  have hE : E = splitCost 1 1 d (u - v) + (425 / 336 : ℝ) * defect d +
      splitCost (625 / 429) 1 (δ - d) v := by
    unfold E action
    rw [hdist hv hvu (huw.trans hw), hdist (hv.trans hvu) huw hw,
      hdist hv (hvu.trans huw) hw, hdist le_rfl hv ((hvu.trans huw).trans hw),
      hdist (hv.trans (hvu.trans huw)) hw le_rfl, hmid, splitCost, splitCost, sub_zero,
      show d - (u - v) = w - u by linarith, show δ - d - v = δ - w by linarith]
  have hbound : reducedAction d ≤ E := by
    have hdle : d ≤ δ := hdδ
    have hd₀ : 0 ≤ d := Real.arccos_nonneg _
    change δ < Real.pi / 2 at hδ
    rw [hE, reducedAction]
    change splitMinimum 1 1 d + (425 / 336 : ℝ) * defect d +
      splitMinimum (625 / 429) 1 (δ - d) ≤ _
    have hinner := splitMinimum_le_splitCost_closed
      (h := 1) (k := 1) (L := d) (s := u - v)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    have houter := splitMinimum_le_splitCost_closed
      (h := 625 / 429) (k := 1) (L := δ - d)
      (by norm_num) (by norm_num) hv (by linarith) (by linarith)
    linarith only [hinner, houter]
  have heq : fixedAction3432 s =
      action 1 1 (425 / 336) (625 / 429) 1 (q 0) (q δ) s.u s.v s.w := by
    rw [hzero, hend]
    exact fixedAction_eq_action pinA pinB s.u s.v s.w
  rw [heq]
  exact hbound.trans hcost

/-- The fixed action on the closed acute pin interval, from the two strict
    scalar derivative bounds. Equality allows independent signs on the three lifts. -/
private theorem fixedAction3432_acute_minimum_of_signs
    (left : ∀ d ∈ Set.Ioo 0 optimalSeparation, deriv reducedAction d < 0)
    (right : ∀ d ∈ Set.Ioo optimalSeparation pinSeparation, 0 < deriv reducedAction d)
    (s : PathLifts) (hs : middleSeparation s ≤ pinSeparation) :
    let value := fixedAction3432 s
    (10603 / 15600 : ℝ) ≤ value ∧
      (value = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW) := by
  by_cases hd : middleSeparation s = optimalSeparation
  · exact fixedAction3432_at_optimalSeparation s hd
  · have hclosed := reducedAction_le s hs
    have hstrict := reducedAction_lt_of_signs left right
      (Real.arccos_nonneg _) hs hd
    rw [reducedAction_optimum] at hstrict
    have hlt := hstrict.trans_le hclosed
    refine ⟨hlt.le, ⟨fun h => (hlt.ne h.symm).elim, fun ⟨hu, hv, hw⟩ => ?_⟩⟩
    exact (sameRotation_action_eq (s := s) (t := ⟨witnessU, witnessV, witnessW⟩)
      hu hv hw).trans fixedAction3432_witness_value

private theorem amplitude_rad_pos {h k t : ℝ} (hh : 0 < h) (hk : 0 < k)
    (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < (h + k) ^ 2 - 4 * h * k * Real.sin t ^ 2 := by
  have hcos := Real.cos_pos_of_mem_Ioo ht
  have heq : (h + k) ^ 2 - 4 * h * k * Real.sin t ^ 2 =
      (h - k) ^ 2 + 4 * h * k * Real.cos t ^ 2 := by
    nlinarith [congrArg (fun z : ℝ => 4 * h * k * z) (Real.sin_sq_add_cos_sq t)]
  rw [heq]
  positivity

private theorem splitMinimum_hasDerivAt {h k t : ℝ} (hh : 0 < h) (hk : 0 < k)
    (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (splitMinimum h k) (h * k * Real.sin (2 * t) / splitAmplitude h k t) t := by
  have hr := amplitude_rad_pos hh hk ht
  have hrad := (((Real.hasDerivAt_sin t).pow 2).const_mul (4 * h * k)).const_sub ((h + k)^2)
  change HasDerivAt (fun x : ℝ => (h + k)^2 - 4 * h * k * Real.sin x ^ 2) _ t at hrad
  have hroot := (Real.hasDerivAt_sqrt hr.ne').comp t hrad
  unfold splitMinimum splitAmplitude
  convert (hroot.const_sub (h + k)).div_const 2 using 1
  · rfl
  · rw [Real.sin_two_mul]
    ring

private def derivativeRatio (d : ℝ) : ℝ :=
  (Real.sin (2 * d) / Real.sin (2 * (pinSeparation - d))) *
    (splitAmplitude (625 / 429) 1 (pinSeparation - d) / (625 / 429)) *
      (1 / splitAmplitude 1 1 d + 425 / 336)

private theorem doubled_sin_pos {t : ℝ} (ht₀ : 0 < t) (ht : t < Real.pi / 2) :
    0 < Real.sin (2 * t) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private theorem derivative_factorization {d : ℝ} (hd : d ∈ Set.Ioo 0 pinSeparation) :
    0 < (625 / 429 : ℝ) * Real.sin (2 * (pinSeparation - d)) /
      splitAmplitude (625 / 429) 1 (pinSeparation - d) ∧
    deriv reducedAction d =
      ((625 / 429 : ℝ) * Real.sin (2 * (pinSeparation - d)) /
        splitAmplitude (625 / 429) 1 (pinSeparation - d)) * (derivativeRatio d - 1) := by
  have hδ := pinSeparation_lt_half_pi
  have hd₀ : 0 < d := hd.1
  have hdδ : d < pinSeparation := hd.2
  have hdin : d ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hD : pinSeparation - d ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hQ : 0 < splitAmplitude (625 / 429) 1 (pinSeparation - d) :=
    Real.sqrt_pos.2 (amplitude_rad_pos (by norm_num) zero_lt_one hD)
  have hsin := doubled_sin_pos (sub_pos.mpr hdδ) hD.2
  refine ⟨by positivity, ?_⟩
  have hi := splitMinimum_hasDerivAt zero_lt_one zero_lt_one hdin
  have hm := ((Real.hasDerivAt_sin d).pow 2).const_mul (425 / 336 : ℝ)
  have ho := (splitMinimum_hasDerivAt (by norm_num : (0 : ℝ) < 625 / 429) zero_lt_one hD).comp
    d ((hasDerivAt_id d).const_sub pinSeparation)
  have h := (hi.add hm).add ho
  change HasDerivAt reducedAction _ d at h
  rw [h.deriv, derivativeRatio, Real.sin_two_mul d]
  simp only [one_mul]
  field_simp [hsin.ne', hQ.ne']
  ring

private theorem derivativeRatio_optimum : derivativeRatio optimalSeparation = 1 := by
  norm_num [derivativeRatio, Real.sin_two_mul, sin_optimalSeparation, cos_optimalSeparation,
    sin_outer_optimum, cos_outer_optimum, outerAmplitude_optimum, innerAmplitude_optimum]

private theorem amplitude_antitone {h k x y : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    splitAmplitude h k y ≤ splitAmplitude h k x := by
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy hxy
  have hsq := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hx
    (by linarith [Real.pi_pos])) hs 2
  exact Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left hsq (by positivity)) _)

private theorem derivativeRatio_strictMono :
    StrictMonoOn derivativeRatio (Set.Ioo 0 pinSeparation) := by
  intro x hx y hy hxy
  have hx₀ : 0 < x := hx.1
  have hy₀ : 0 < y := hy.1
  have hxδ : x < pinSeparation := hx.2
  have hyδ : y < pinSeparation := hy.2
  have hδ := pinSeparation_lt_half_pi
  have hδ₀ := optimalSeparation_pos.trans optimalSeparation_lt_pinSeparation
  have xs := doubled_sin_pos hx₀ (hxδ.trans hδ)
  have ys := doubled_sin_pos hy₀ (hyδ.trans hδ)
  have xDs := doubled_sin_pos (sub_pos.mpr hxδ) (by linarith [hx₀])
  have yDs := doubled_sin_pos (sub_pos.mpr hyδ) (by linarith [hy₀])
  have hdiff :
      Real.sin (2 * y) * Real.sin (2 * (pinSeparation - x)) -
        Real.sin (2 * x) * Real.sin (2 * (pinSeparation - y)) =
      Real.sin (2 * pinSeparation) * Real.sin (2 * (y - x)) := by
    rw [show 2 * (pinSeparation - x) = 2 * pinSeparation - 2 * x by ring,
      show 2 * (pinSeparation - y) = 2 * pinSeparation - 2 * y by ring,
      show 2 * (y - x) = 2 * y - 2 * x by ring]
    simp only [Real.sin_sub]
    ring
  have hratio : Real.sin (2 * x) / Real.sin (2 * (pinSeparation - x)) <
      Real.sin (2 * y) / Real.sin (2 * (pinSeparation - y)) := by
    rw [div_lt_div_iff₀ xDs yDs]
    have hprod := mul_pos (doubled_sin_pos hδ₀ hδ)
      (doubled_sin_pos (sub_pos.mpr hxy) (by linarith [hx₀]))
    linarith only [hdiff, hprod]
  have houter := amplitude_antitone (by norm_num : (0 : ℝ) < 625 / 429) zero_lt_one
    (sub_nonneg.mpr hyδ.le) (show pinSeparation - y ≤ pinSeparation - x by linarith)
    (show pinSeparation - x ≤ Real.pi / 2 by linarith [hx₀])
  have hinner := amplitude_antitone zero_lt_one zero_lt_one hx₀.le hxy.le (hyδ.trans hδ).le
  have hQa : 0 < splitAmplitude (625 / 429) 1 (pinSeparation - x) := Real.sqrt_pos.2
    (amplitude_rad_pos (by norm_num) zero_lt_one ⟨by linarith, by linarith⟩)
  have hQx : 0 < splitAmplitude 1 1 x := Real.sqrt_pos.2
    (amplitude_rad_pos zero_lt_one zero_lt_one ⟨by linarith, by linarith⟩)
  have hQy : 0 < splitAmplitude 1 1 y := Real.sqrt_pos.2
    (amplitude_rad_pos zero_lt_one zero_lt_one ⟨by linarith, by linarith⟩)
  unfold derivativeRatio
  apply mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
  · exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hratio
      (div_le_div_of_nonneg_right houter (by norm_num))
      (div_pos hQa (by norm_num)) (div_nonneg ys.le yDs.le)
  · exact add_le_add (one_div_le_one_div_of_le hQy hinner) le_rfl
  · positivity
  · exact mul_nonneg (div_nonneg ys.le yDs.le) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))

private theorem reducedAction_deriv_signs :
    (∀ d ∈ Set.Ioo 0 optimalSeparation, deriv reducedAction d < 0) ∧
    (∀ d ∈ Set.Ioo optimalSeparation pinSeparation, 0 < deriv reducedAction d) := by
  have hopt : optimalSeparation ∈ Set.Ioo 0 pinSeparation :=
    ⟨optimalSeparation_pos, optimalSeparation_lt_pinSeparation⟩
  constructor
  · intro d hd
    have hd' : d ∈ Set.Ioo 0 pinSeparation := ⟨hd.1, hd.2.trans hopt.2⟩
    obtain ⟨hpos, heq⟩ := derivative_factorization hd'
    have hlt := derivativeRatio_strictMono hd' hopt hd.2
    rw [derivativeRatio_optimum] at hlt
    rw [heq]
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)
  · intro d hd
    have hd' : d ∈ Set.Ioo 0 pinSeparation := ⟨hopt.1.trans hd.1, hd.2⟩
    obtain ⟨hpos, heq⟩ := derivative_factorization hd'
    have hlt := derivativeRatio_strictMono hopt hd' hd.1
    rw [derivativeRatio_optimum] at hlt
    rw [heq]
    exact mul_pos hpos (sub_pos.mpr hlt)

/-- On the closed acute pin interval the actual fixed action attains
    its sharp minimum at the three witness lifts, up to independent signs. -/
theorem fixedAction3432_acute_minimum (s : PathLifts) (hs : middleSeparation s ≤ pinSeparation) :
    let value := fixedAction3432 s
    (10603 / 15600 : ℝ) ≤ value ∧
      (value = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW) :=
  fixedAction3432_acute_minimum_of_signs reducedAction_deriv_signs.1 reducedAction_deriv_signs.2 s hs

private theorem faceDefect_nonneg (p q : U) : 0 ≤ faceDefect p q := by
  rw [faceDefect_eq_defect, defect]
  exact sq_nonneg _

private theorem fixedAction3432_gt_minimum_of_pinSeparation_lt (s : PathLifts)
    (h : pinSeparation < middleSeparation s) : (10603 / 15600 : ℝ) < fixedAction3432 s := by
  let z : ℝ := ⟪(s.v : ℍ[ℝ]), (s.w : ℍ[ℝ])⟫_ℝ
  have hz : |z| < (7 / 25 : ℝ) := by
    by_contra! hle
    have hangle : Real.arccos |z| ≤ Real.arccos (7 / 25) := Real.arccos_le_arccos hle
    exact (not_le_of_gt h) hangle
  have hsquare : z ^ 2 < (7 / 25 : ℝ) ^ 2 := by
    rw [← sq_abs z]
    exact (sq_lt_sq₀ (abs_nonneg z) (by norm_num)).2 hz
  have hmiddle : (576 / 625 : ℝ) < faceDefect s.v s.w := by
    rw [faceDefect, orderedLoop_re]
    change (576 / 625 : ℝ) < 1 - z ^ 2
    norm_num at hsquare ⊢
    linarith
  have hweighted : (204 / 175 : ℝ) < (425 / 336 : ℝ) * faceDefect s.v s.w := by
    calc
      (204 / 175 : ℝ) = (425 / 336 : ℝ) * (576 / 625) := by norm_num
      _ < (425 / 336 : ℝ) * faceDefect s.v s.w :=
        mul_lt_mul_of_pos_left hmiddle (by norm_num)
  have hpin : 0 ≤ (625 / 429 : ℝ) * faceDefect s.v pinA :=
    mul_nonneg (by norm_num) (faceDefect_nonneg _ _)
  unfold fixedAction3432 fixedAction
  linarith [faceDefect_nonneg s.u s.v, faceDefect_nonneg s.u s.w,
    faceDefect_nonneg s.w pinB]

/-- The fixed five-face action attains its global minimum exactly at the three
    witness lifts, up to independent signs. -/
theorem fixedAction3432_global_minimum (s : PathLifts) :
    let value := fixedAction3432 s
    (10603 / 15600 : ℝ) ≤ value ∧
      (value = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW) := by
  rcases le_or_gt (middleSeparation s) pinSeparation with h | h
  · exact fixedAction3432_acute_minimum s h
  · have hgt := fixedAction3432_gt_minimum_of_pinSeparation_lt s h
    refine ⟨hgt.le, (iff_false_intro hgt.ne').trans ?_⟩
    refine (iff_false_intro ?_).symm
    rintro ⟨hu, hv, hw⟩
    rcases hv with hv | hv <;> rcases hw with hw | hw
    all_goals
      have heq : middleSeparation s = optimalSeparation := by
        unfold middleSeparation projectiveAngle optimalSeparation
        rw [hv, hw]
        repeat first | rw [inner_neg_left] | rw [inner_neg_right] | rw [abs_neg]
        rw [Quaternion.inner_def]
        norm_num [witnessV, witnessW, planeUnit, Omega.Geometry.UnitQuaternion.ofUnit]
      apply not_le_of_gt h
      rw [heq]
      exact optimalSeparation_lt_pinSeparation.le

end
end D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
