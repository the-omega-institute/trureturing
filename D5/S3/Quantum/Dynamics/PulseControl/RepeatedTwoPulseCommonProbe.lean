/- GID: D5/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/PulseControl/RepeatedTwoPulseCommonProbe
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Common optimal pure probes, minimal horizon tests, and the pair criterion. -/

import D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
import Mathlib.LinearAlgebra.CrossProduct

/-! # Common optimal pure probes for repeated two-pulse orders -/

namespace D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe

open Quaternion TwoPulseOrder RepeatedTwoPulseOrder
open scoped Matrix

noncomputable section

/-- Attainment of the model's sharp squared chord at a specified horizon. -/
def OptimalAt (P Q : ℍ[ℝ]) (n : ℕ) (x : ℍ[ℝ]) : Prop :=
  outputChordSq (P ^ n) (Q ^ n) x = maximalChordSq P Q n

private def normal (P Q : ℍ[ℝ]) (n : ℕ) : ℍ[ℝ] := (star (P ^ n) * Q ^ n).im

private theorem optimal_iff {u v x : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) (hx : IsUnitPure x) (n : ℕ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    OptimalAt P Q n x ↔ axisDot (normal P Q n) x = 0 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, ⟨y, hy, hymax⟩, hpoint, _⟩ :=
    repeated_order_geometry hu hv α β n
  have hgreatest : IsGreatest (outputChordSq _ _ '' {z | IsUnitPure z}) _ :=
    ⟨⟨y, hy, hymax⟩, by rintro _ ⟨z, hz, rfl⟩; exact (hpoint z hz).2.1⟩
  unfold OptimalAt maximalChordSq
  rw [hgreatest.csSup_eq]
  exact (hpoint x hx).2.2.1

private theorem pulse_norm {u : ℍ[ℝ]} (hu : IsUnitPure u) (α : ℝ) :
    normSq (pulse u α) = 1 :=
  pulse_unit (by simpa [normSq_def', hu.1] using hu.2) α

private theorem pulse_products {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    normSq P = 1 ∧ normSq Q = 1 ∧ Q.re = P.re := by
  dsimp only
  exact ⟨by rw [map_mul, pulse_norm hu, pulse_norm hv, one_mul],
    by rw [map_mul, pulse_norm hu, pulse_norm hv, one_mul],
    (repeated_order_phase hu hv α β 0).1⟩

private def coeff (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let (c, s) := coeff a n
    (a * c - (1 - a ^ 2) * s, c + a * s)

private theorem power_eq {P : ℍ[ℝ]} (hP : normSq P = 1) (n : ℕ) :
    P ^ n = ((coeff P.re n).1 : ℍ[ℝ]) + (coeff P.re n).2 • P.im := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [coeff]
    have hnorm := hP
    rw [normSq_def'] at hnorm
    apply Quaternion.ext
    · simp [re_coe, imI_coe, imJ_coe, imK_coe, -Quaternion.coe_pow]
      linear_combination -(coeff P.re n).2 * hnorm
    · simp [re_coe, imI_coe, imJ_coe, imK_coe, -Quaternion.coe_pow]
      ring
    · simp [re_coe, imI_coe, imJ_coe, imK_coe, -Quaternion.coe_pow]
      ring
    · simp [re_coe, imI_coe, imJ_coe, imK_coe, -Quaternion.coe_pow]
      ring

private theorem normal_eq {P Q : ℍ[ℝ]} (hP : normSq P = 1) (hQ : normSq Q = 1)
    (ha : Q.re = P.re) (n : ℕ) :
    let (c, s) := coeff P.re n
    normal P Q n = (c * s) • (Q.im - P.im) - s ^ 2 • (P.im * Q.im).im := by
  dsimp only
  rw [normal, power_eq hP, power_eq hQ, ha]
  ext <;> simp [re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

private theorem dot_smul (a : ℝ) (p x : ℍ[ℝ]) : axisDot (a • p) x = a * axisDot p x := by
  simp [axisDot]
  ring

private theorem dot_sub (p q x : ℍ[ℝ]) :
    axisDot (p - q) x = axisDot p x - axisDot q x := by
  simp [axisDot]
  ring

private theorem dot_comm (p x : ℍ[ℝ]) : axisDot p x = axisDot x p := by
  simp [axisDot]
  ring

private theorem dot_normal {P Q : ℍ[ℝ]} (hP : normSq P = 1) (hQ : normSq Q = 1)
    (ha : Q.re = P.re) (n : ℕ) (x : ℍ[ℝ]) :
    let (c, s) := coeff P.re n
    axisDot (normal P Q n) x =
      (c * s) * axisDot (Q.im - P.im) x - s ^ 2 * axisDot (P.im * Q.im).im x := by
  dsimp only
  rw [normal_eq hP hQ ha, dot_sub, dot_smul, dot_smul]

private theorem coeff_zero_mul (n : ℕ) : (coeff 0 n).1 * (coeff 0 n).2 = 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    simp only [coeff, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul,
      zero_sub, add_zero]
    rw [neg_mul, mul_comm _ (coeff 0 n).1, ih, neg_zero]

private theorem normals_iff {P Q : ℍ[ℝ]} (hP : normSq P = 1) (hQ : normSq Q = 1)
    (ha : Q.re = P.re) (x : ℍ[ℝ]) :
    (axisDot (normal P Q 1) x = 0 ∧ axisDot (normal P Q 2) x = 0) ↔
      (axisDot (P.re • (Q.im - P.im)) x = 0 ∧ axisDot (P.im * Q.im).im x = 0) := by
  rw [dot_normal hP hQ ha, dot_normal hP hQ ha, dot_smul]
  simp only [coeff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have he : P.re * axisDot (Q.im - P.im) x = 0 := by
      linear_combination 2 * P.re ^ 2 * h₁ - h₂ / 2
    exact ⟨he, by linear_combination he - h₁⟩
  · rintro ⟨hd, hh⟩
    constructor
    · linear_combination hd - hh
    · linear_combination (4 * P.re ^ 2 - 2) * hd - 4 * P.re ^ 2 * hh

private theorem dot_normal_zero {P Q x : ℍ[ℝ]} (hP : normSq P = 1) (hQ : normSq Q = 1)
    (ha : Q.re = P.re) (hd : axisDot (P.re • (Q.im - P.im)) x = 0)
    (hh : axisDot (P.im * Q.im).im x = 0) (n : ℕ) :
    axisDot (normal P Q n) x = 0 := by
  rw [dot_normal hP hQ ha, hh, mul_zero, sub_zero]
  rw [dot_smul, mul_eq_zero] at hd
  rcases hd with hz | hz
  · rw [hz, coeff_zero_mul, zero_mul]
  · rw [hz, mul_zero]

/-- Two tests certify optimality at all natural horizons. The two linear constraints
are expressed in the native coordinates of the two pulse products. -/
theorem common_probe_iff {u v x : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) (hx : IsUnitPure x) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let orthogonal := axisDot (P.re • (Q.im - P.im)) x = 0 ∧
      axisDot (P.im * Q.im).im x = 0
    ((∀ n, OptimalAt P Q n x) ↔ orthogonal) ∧
      ((OptimalAt P Q 1 x ∧ OptimalAt P Q 2 x) ↔ orthogonal) := by
  dsimp only
  obtain ⟨hP, hQ, ha⟩ := pulse_products hu hv α β
  have htwo := normals_iff hP hQ ha x
  refine ⟨?_, ?_⟩
  · simp only [optimal_iff hu hv α β hx]
    exact ⟨fun h => htwo.mp ⟨h 1, h 2⟩,
      fun h => dot_normal_zero hP hQ ha h.1 h.2⟩
  · simpa only [optimal_iff hu hv α β hx] using htwo

private def coords (p : ℍ[ℝ]) : Fin 3 → ℝ := ![p.imI, p.imJ, p.imK]

private theorem pure_ext {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (h : coords p = coords q) : p = q :=
  Quaternion.ext (a := p) (b := q) (hp.trans hq.symm) (congrFun h 0) (congrFun h 1) (congrFun h 2)

private theorem coords_dot (p q : ℍ[ℝ]) : coords p ⬝ᵥ coords q = axisDot p q := by
  simp [coords, axisDot, add_assoc]

private theorem coords_sub (p q : ℍ[ℝ]) : coords (p - q) = coords p - coords q := by
  ext i
  fin_cases i <;> rfl

private theorem coords_smul (r : ℝ) (p : ℍ[ℝ]) : coords (r • p) = r • coords p := by
  ext i
  fin_cases i <;> rfl

private def cross (p q : ℍ[ℝ]) : ℍ[ℝ] := (p.im * q.im).im

private theorem coords_cross (p q : ℍ[ℝ]) : coords (cross p q) = coords p ⨯₃ coords q := by
  ext i
  fin_cases i <;> simp [coords, cross, cross_apply, sub_eq_add_neg, add_comm]

private theorem dot_cross_left (p q : ℍ[ℝ]) : axisDot p (cross p q) = 0 := by
  rw [← coords_dot, coords_cross, dot_self_cross]

private theorem dot_cross_right (p q : ℍ[ℝ]) : axisDot q (cross p q) = 0 := by
  rw [← coords_dot, coords_cross, dot_cross_self]

private theorem cross_cross_right (p q x : ℍ[ℝ]) :
    cross (cross p q) x = axisDot p x • q.im - axisDot q x • p.im := by
  refine pure_ext (p := cross (cross p q) x) (re_im _) (by simp) ?_
  rw [coords_cross, coords_cross, cross_cross_eq_smul_sub_smul, coords_dot, coords_dot,
    coords_sub, coords_smul, coords_smul]
  rfl

private theorem cross_cross_left (p q x : ℍ[ℝ]) :
    cross p (cross q x) = axisDot p x • q.im - axisDot p q • x.im := by
  refine pure_ext (p := cross p (cross q x)) (re_im _) (by simp) ?_
  rw [coords_cross, coords_cross, cross_cross_eq_smul_sub_smul', coords_dot, coords_dot,
    coords_sub, coords_smul, coords_smul, dot_comm q p]
  rfl

private theorem cross_smul_left (r : ℝ) (p q : ℍ[ℝ]) :
    cross (r • p) q = r • cross p q := by
  refine pure_ext (p := cross (r • p) q) (re_im _) (by simp [cross]) ?_
  rw [coords_cross, coords_smul, coords_smul, coords_cross, map_smul]
  rfl

private theorem dot_self {p : ℍ[ℝ]} (hp : p.re = 0) : axisDot p p = normSq p := by
  simp [axisDot, normSq_def', hp, sq]

private theorem im_eq {p : ℍ[ℝ]} (hp : p.re = 0) : p.im = p := by
  simpa [hp] using p.re_add_im

private theorem im_norm (P : ℍ[ℝ]) (hP : normSq P = 1) :
    normSq P.im = 1 - P.re ^ 2 := by
  simp only [normSq_def', re_im, imI_im, imJ_im, imK_im] at hP ⊢
  linear_combination hP

private theorem difference_sum_perp {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (hn : normSq p = normSq q) : axisDot (q - p) (p + q) = 0 := by
  simp only [normSq_def', hp, hq, axisDot, imI_sub, imJ_sub, imK_sub, imI_add, imJ_add,
    imK_add, zero_pow (by decide : 2 ≠ 0), zero_add] at hn ⊢
  linear_combination -hn

private theorem cross_difference_sum (p q : ℍ[ℝ]) :
    cross (q - p) (p + q) = (-2 : ℝ) • cross p q := by
  ext <;> simp [cross] <;> ring

private theorem plane_normal {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (hn : normSq p = normSq q) :
    cross (cross p q) (q - p) = (-(normSq (q - p) / 2)) • (p + q) := by
  let d := q - p
  let z := p + q
  have hd : d.re = 0 := by simp [d, hp, hq]
  have hz : z.re = 0 := by simp [z, hp, hq]
  have h := cross_cross_right d z d
  rw [dot_self hd, ← dot_comm d z, difference_sum_perp hp hq hn, zero_smul,
    sub_zero, im_eq hz] at h
  change cross (cross d z) d = normSq d • z at h
  rw [show cross d z = (-2 : ℝ) • cross p q from cross_difference_sum p q,
    cross_smul_left] at h
  calc
    cross (cross p q) d = (-2 : ℝ)⁻¹ • ((-2 : ℝ) • cross (cross p q) d) := by
      rw [smul_smul, inv_mul_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0), one_smul]
    _ = (-(normSq d / 2)) • z := by
      rw [h, smul_smul]
      congr 1
      ring

private theorem cross_of_eq_or_neg {p q : ℍ[ℝ]} (h : p = q ∨ p = -q) :
    cross p q = 0 := by
  rcases h with rfl | rfl <;> ext <;> simp [cross] <;> ring

private theorem eq_or_neg_of_cross_zero {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (hn : normSq p = normSq q) (hh : cross p q = 0) : p = q ∨ p = -q := by
  by_cases h : p = 0
  · left
    exact h.trans (normSq_eq_zero.mp (by simpa [h] using hn.symm)).symm
  have hnp := normSq_eq_zero.not.mpr h
  have hvec := cross_cross_right p q p
  rw [hh, show cross 0 p = 0 by simp [cross], dot_self hp, im_eq hp, im_eq hq,
    eq_comm, sub_eq_zero] at hvec
  let k := axisDot q p / normSq p
  have hqk : q = k • p := by
    dsimp only [k]
    rw [div_eq_inv_mul, ← smul_smul, ← hvec, smul_smul, inv_mul_cancel₀ hnp, one_smul]
  have hk : k ^ 2 = 1 := by
    have he := hn
    rw [hqk, normSq_smul] at he
    exact (mul_left_inj' hnp).mp (show k ^ 2 * normSq p = 1 * normSq p by simpa using he.symm)
  rcases eq_or_eq_neg_of_sq_eq_sq k 1 (by simpa using hk) with hk | hk
  · left
    simpa [hk] using hqk.symm
  · right
    rw [hqk, hk, neg_smul, one_smul, neg_neg]

private theorem normSq_pos {p : ℍ[ℝ]} (hp : p ≠ 0) : 0 < normSq p :=
  lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_eq_zero.not.mpr hp))

private def unitDirection (z : ℍ[ℝ]) : ℍ[ℝ] := (Real.sqrt (normSq z))⁻¹ • z

private theorem unitDirection_unit {z : ℍ[ℝ]} (hz : z.re = 0) (hne : z ≠ 0) :
    IsUnitPure (unitDirection z) := by
  refine ⟨by simp [unitDirection, hz], ?_⟩
  rw [unitDirection, normSq_smul, inv_pow, Real.sq_sqrt normSq_nonneg,
    inv_mul_cancel₀ (normSq_pos hne).ne']

private theorem unit_neg {x : ℍ[ℝ]} (hx : IsUnitPure x) : IsUnitPure (-x) := by
  exact ⟨by simp [hx.1], by simpa [normSq_neg] using hx.2⟩

private theorem dot_normal_one {P Q : ℍ[ℝ]} (hP : normSq P = 1) (hQ : normSq Q = 1)
    (ha : Q.re = P.re) (x : ℍ[ℝ]) :
    axisDot (normal P Q 1) x =
      axisDot (P.re • (Q.im - P.im)) x - axisDot (cross P.im Q.im) x := by
  rw [dot_normal hP hQ ha, dot_smul]
  simp [coeff, cross]

private theorem cross_ne_imp_sum_ne {p q : ℍ[ℝ]} (hh : cross p q ≠ 0) : p + q ≠ 0 :=
  fun hz => hh (cross_of_eq_or_neg (Or.inr (eq_neg_of_add_eq_zero_left hz)))

private theorem two_normals_iff_pair {p q x : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (hn : normSq p = normSq q) (hh : cross p q ≠ 0) (hx : IsUnitPure x) :
    (axisDot (q - p) x = 0 ∧ axisDot (cross p q) x = 0) ↔
      (x = unitDirection (p + q) ∨ x = -unitDirection (p + q)) := by
  let d := q - p
  let h := cross p q
  let z := p + q
  have hd : d ≠ 0 := fun hd => hh (cross_of_eq_or_neg (Or.inl (sub_eq_zero.mp hd).symm))
  have hz := cross_ne_imp_sum_ne hh
  have hzpure : z.re = 0 := by simp [z, hp, hq]
  have hzorth : axisDot h z = 0 := by
    have he := dot_cross_left h d
    rw [plane_normal hp hq hn, dot_comm h, dot_smul, dot_comm z] at he
    exact (mul_eq_zero.mp he).resolve_left (by linarith [normSq_pos hd])
  have hzd : axisDot d z = 0 := difference_sum_perp hp hq hn
  constructor
  · rintro ⟨hx₁, hx₂⟩
    have he := cross_cross_right h d x
    rw [hx₁, hx₂, zero_smul, zero_smul, sub_zero, plane_normal hp hq hn,
      cross_smul_left] at he
    have hcross : cross z x = 0 :=
      (smul_eq_zero.mp he).resolve_left (by linarith [normSq_pos hd])
    have he := cross_cross_left z z x
    rw [hcross, show cross z 0 = 0 by simp [cross], dot_self hzpure, im_eq hzpure,
      im_eq hx.1, eq_comm, sub_eq_zero] at he
    let k := axisDot z x / normSq z
    have hnorm := (normSq_pos hz).ne'
    have hxk : x = k • z := by
      dsimp only [k]
      rw [div_eq_inv_mul, ← smul_smul, he, smul_smul, inv_mul_cancel₀ hnorm, one_smul]
    have hk : k ^ 2 = ((Real.sqrt (normSq z))⁻¹) ^ 2 := by
      apply (mul_left_inj' hnorm).mp
      rw [inv_pow, Real.sq_sqrt normSq_nonneg, inv_mul_cancel₀ hnorm]
      rw [← normSq_smul, ← hxk]
      exact hx.2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk with hk | hk
    · exact Or.inl (by rw [hxk, hk, unitDirection])
    · exact Or.inr (by rw [hxk, hk, neg_smul, unitDirection])
  · have hunit (w : ℍ[ℝ]) (hw : axisDot w z = 0) :
        axisDot w (unitDirection z) = 0 := by
      rw [dot_comm, unitDirection, dot_smul, dot_comm z, hw, mul_zero]
    have hpos := And.intro (hunit d hzd) (hunit h hzorth)
    rintro (rfl | rfl)
    · exact hpos
    · rw [← neg_one_smul ℝ (unitDirection z)]
      constructor <;> rw [dot_comm, dot_smul, dot_comm (unitDirection z)]
      · rw [hpos.1, mul_zero]
      · rw [hpos.2, mul_zero]

private theorem dot_normalize (w z : ℍ[ℝ]) :
    axisDot w (unitDirection z) = (Real.sqrt (normSq z))⁻¹ * axisDot w z := by
  rw [dot_comm w, unitDirection, dot_smul, dot_comm z]

private theorem dot_neg_right (w z : ℍ[ℝ]) : axisDot w (-z) = -axisDot w z := by
  rw [dot_comm w, ← neg_one_smul ℝ z, dot_smul, dot_comm z, neg_one_mul]

private theorem single_normal_counterexample {w z : ℍ[ℝ]} (hz : z.re = 0)
    (hzne : z ≠ 0) (hwz : axisDot w z = 0) :
    ∃ x, IsUnitPure x ∧ axisDot w x = 0 ∧
      x ≠ unitDirection z ∧ x ≠ -unitDirection z := by
  have hpos : axisDot z (unitDirection z) ≠ 0 := by
    rw [dot_normalize, dot_self hz]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (normSq_pos hzne)).ne')
      (normSq_pos hzne).ne'
  have finish {x : ℍ[ℝ]} (hx : IsUnitPure x) (hwx : axisDot w x = 0)
      (hzx : axisDot z x = 0) :
      ∃ x, IsUnitPure x ∧ axisDot w x = 0 ∧
        x ≠ unitDirection z ∧ x ≠ -unitDirection z := by
    refine ⟨x, hx, hwx, fun he => hpos (he ▸ hzx), ?_⟩
    intro he
    rw [he, dot_neg_right, neg_eq_zero] at hzx
    exact hpos hzx
  by_cases hw : w.im = 0
  · obtain ⟨x, hx, hzx⟩ := perpendicular_unit z
    exact finish hx (by simpa [axisDot] using congrArg (fun t => axisDot t x) hw) hzx
  have hcross : cross w z ≠ 0 := by
    intro hc
    have he := cross_cross_right w z z
    rw [hc, show cross 0 z = 0 by simp [cross], hwz, zero_smul, zero_sub,
      dot_self hz, eq_comm, neg_eq_zero] at he
    exact hw ((smul_eq_zero.mp he).resolve_left (normSq_pos hzne).ne')
  refine finish (x := unitDirection (cross w z)) (unitDirection_unit (re_im _) hcross) ?_ ?_
  · rw [dot_normalize, dot_cross_left, mul_zero]
  · rw [dot_normalize, dot_cross_right, mul_zero]

/-- The common equality set always exists. Its three cases have minimum test counts
zero, one and two, respectively. In the two-point case every single horizon admits
a unit pure probe that fails the all-horizon test. -/
theorem common_probe_classification {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let p := P.im
    let q := Q.im
    let h := (p * q).im
    let w := (star (P ^ (1 : ℕ)) * Q ^ (1 : ℕ)).im
    let common : Set ℍ[ℝ] := {x | IsUnitPure x ∧ ∀ n, OptimalAt P Q n x}
    let sphereCase := p = q ∨ (a = 0 ∧ p = -q)
    let z := (Real.sqrt (normSq (p + q)))⁻¹ • (p + q)
    common.Nonempty ∧
    (sphereCase ↔ common = {x | IsUnitPure x}) ∧
    (¬sphereCase → (a = 0 ∨ h = 0) →
      w ≠ 0 ∧ common = {x | IsUnitPure x ∧ axisDot w x = 0} ∧
      (∀ x, IsUnitPure x → (x ∈ common ↔ OptimalAt P Q 1 x)) ∧
      ∃ x, IsUnitPure x ∧ x ∉ common) ∧
    (a ≠ 0 → h ≠ 0 →
      p + q ≠ 0 ∧ common = {z, -z} ∧ z ≠ -z ∧
      ∀ n, ∃ x, IsUnitPure x ∧ OptimalAt P Q n x ∧ x ∉ common) := by
  let P := pulse v β * pulse u α
  let Q := pulse u α * pulse v β
  let a := P.re
  let p := P.im
  let q := Q.im
  let h := (p * q).im
  let w := normal P Q 1
  let common : Set ℍ[ℝ] := {x | IsUnitPure x ∧ ∀ n, OptimalAt P Q n x}
  let sphereCase := p = q ∨ (a = 0 ∧ p = -q)
  let z := unitDirection (p + q)
  change common.Nonempty ∧ (sphereCase ↔ common = {x | IsUnitPure x}) ∧
    (¬sphereCase → (a = 0 ∨ h = 0) →
      w ≠ 0 ∧ common = {x | IsUnitPure x ∧ axisDot w x = 0} ∧
      (∀ x, IsUnitPure x → (x ∈ common ↔ OptimalAt P Q 1 x)) ∧
      ∃ x, IsUnitPure x ∧ x ∉ common) ∧
    (a ≠ 0 → h ≠ 0 → p + q ≠ 0 ∧ common = {z, -z} ∧ z ≠ -z ∧
      ∀ n, ∃ x, IsUnitPure x ∧ OptimalAt P Q n x ∧ x ∉ common)
  obtain ⟨hP, hQ, ha⟩ := pulse_products hu hv α β
  have hn : normSq p = normSq q := by rw [im_norm P hP, im_norm Q hQ, ha]
  have hcross : h = cross p q := rfl
  have hmem {x : ℍ[ℝ]} (hx : IsUnitPure x) :
      x ∈ common ↔ axisDot (a • (q - p)) x = 0 ∧ axisDot h x = 0 :=
    (and_iff_right hx).trans (common_probe_iff hu hv α β hx).1
  have hzero : sphereCase ↔ a • (q - p) = 0 ∧ h = 0 := by
    constructor
    · rintro (he | ⟨ha₀, he⟩)
      · exact ⟨by rw [he, sub_self, smul_zero],
          hcross.trans (cross_of_eq_or_neg (Or.inl he))⟩
      · exact ⟨by rw [ha₀, zero_smul], hcross.trans (cross_of_eq_or_neg (Or.inr he))⟩
    · rintro ⟨hd, hh⟩
      rcases smul_eq_zero.mp hd with ha₀ | hd
      · rcases eq_or_neg_of_cross_zero (re_im P) (re_im Q) hn hh with he | he
        · exact Or.inl he
        · exact Or.inr ⟨ha₀, he⟩
      · exact Or.inl (sub_eq_zero.mp hd).symm
  have hsphere (hs : sphereCase) : common = {x | IsUnitPure x} := by
    obtain ⟨hd, hh⟩ := hzero.mp hs
    ext x
    exact ⟨fun hx => hx.1, fun hx => (hmem hx).2 (by simp [hd, hh, axisDot])⟩
  have hcircle (hs : ¬sphereCase) (hr : a = 0 ∨ h = 0) :
      w ≠ 0 ∧ common = {x | IsUnitPure x ∧ axisDot w x = 0} ∧
      (∀ x, IsUnitPure x → (x ∈ common ↔ OptimalAt P Q 1 x)) ∧
      ∃ x, IsUnitPure x ∧ x ∉ common := by
    have hdoteq (x : ℍ[ℝ]) :
        axisDot w x = axisDot (a • (q - p)) x - axisDot h x :=
      dot_normal_one hP hQ ha x
    have horth (x : ℍ[ℝ]) :
        (axisDot (a • (q - p)) x = 0 ∧ axisDot h x = 0) ↔ axisDot w x = 0 := by
      rw [hdoteq x]
      rcases hr with ha₀ | hh
      · have hd : axisDot (a • (q - p)) x = 0 := by rw [dot_smul, ha₀, zero_mul]
        simp only [hd, true_and, zero_sub, neg_eq_zero]
      · have hz : axisDot h x = 0 := by simp [hh, axisDot]
        simp only [hz, and_true, sub_zero]
    have hset : common = {x | IsUnitPure x ∧ axisDot w x = 0} := by
      ext x
      exact ⟨fun hx => ⟨hx.1, (horth x).mp ((hmem hx.1).mp hx)⟩,
        fun ⟨hx, hw⟩ => (hmem hx).mpr ((horth x).mpr hw)⟩
    have hw : w ≠ 0 := by
      intro hw
      apply hs
      apply hzero.mpr
      have hvanish (x : ℍ[ℝ]) := (horth x).mpr (show axisDot w x = 0 by simp [hw, axisDot])
      exact ⟨normSq_eq_zero.mp (by
        rw [← dot_self (p := a • (q - p)) (by simp [p, q])]
        exact (hvanish _).1),
        normSq_eq_zero.mp (by rw [← dot_self (re_im _)]; exact (hvanish h).2)⟩
    let x := unitDirection w
    have hx : IsUnitPure x := unitDirection_unit (re_im _) hw
    refine ⟨hw, hset, fun y hy => ((hmem hy).trans (horth y)).trans
      (optimal_iff hu hv α β hy 1).symm, x, hx, ?_⟩
    rw [hset]
    intro hx'
    have he : axisDot w x = 0 := hx'.2
    rw [dot_normalize, dot_self (p := w) (re_im _)] at he
    exact (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (normSq_pos hw)).ne')
      (normSq_pos hw).ne') he
  have hpair (ha₀ : a ≠ 0) (hh : h ≠ 0) :
      p + q ≠ 0 ∧ common = {z, -z} ∧ z ≠ -z ∧
      ∀ n, ∃ x, IsUnitPure x ∧ OptimalAt P Q n x ∧ x ∉ common := by
    have hsum : p + q ≠ 0 := cross_ne_imp_sum_ne (hcross ▸ hh)
    have hsumPure : (p + q).re = 0 := by simp [p, q]
    have hz := unitDirection_unit hsumPure hsum
    have hpair_iff {x : ℍ[ℝ]} (hx : IsUnitPure x) : x ∈ common ↔ x = z ∨ x = -z := by
      rw [hmem hx, dot_smul, mul_eq_zero, or_iff_right ha₀]
      exact two_normals_iff_pair (re_im P) (re_im Q) hn hh hx
    have hset : common = {z, -z} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hx => (hpair_iff hx.1).mp hx, fun hx => ?_⟩
      rcases hx with rfl | rfl
      · exact (hpair_iff hz).mpr (Or.inl rfl)
      · exact (hpair_iff (unit_neg hz)).mpr (Or.inr rfl)
    have hzOpp : z ≠ -z := by
      intro he
      have hnorm := congrArg (axisDot z) he
      rw [dot_neg_right, dot_self hz.1, hz.2] at hnorm
      linarith
    refine ⟨hsum, hset, hzOpp, fun n => ?_⟩
    have hmax := ((hpair_iff hz).mpr (Or.inl rfl)).2 n
    have hnz := (optimal_iff hu hv α β hz n).mp hmax
    rw [dot_normalize, mul_eq_zero] at hnz
    have hnperp := hnz.resolve_left (inv_ne_zero (Real.sqrt_pos.2 (normSq_pos hsum)).ne')
    obtain ⟨x, hx, hxn, h₁, h₂⟩ := single_normal_counterexample hsumPure hsum hnperp
    refine ⟨x, hx, (optimal_iff hu hv α β hx n).mpr hxn, ?_⟩
    rw [hpair_iff hx]
    exact not_or.mpr ⟨h₁, h₂⟩
  refine ⟨?_, ⟨hsphere, ?_⟩, hcircle, hpair⟩
  · by_cases hs : sphereCase
    · rw [hsphere hs]
      obtain ⟨x, hx, _⟩ := perpendicular_unit (0 : ℍ[ℝ])
      exact ⟨x, hx⟩
    · by_cases hr : a = 0 ∨ h = 0
      · rw [(hcircle hs hr).2.1]
        exact perpendicular_unit w
      · push Not at hr
        rw [(hpair hr.1 hr.2).2.1]
        exact ⟨z, by simp⟩
  · intro he
    by_contra hs
    by_cases hr : a = 0 ∨ h = 0
    · obtain ⟨x, hx, hnot⟩ := (hcircle hs hr).2.2.2
      exact hnot (he.symm ▸ hx)
    · push Not at hr
      obtain ⟨x, hx, _, hnot⟩ := (hpair hr.1 hr.2).2.2.2 1
      exact hnot (he.symm ▸ hx)

private theorem coeff_norm (a : ℝ) (n : ℕ) :
    (coeff a n).1 ^ 2 + (1 - a ^ 2) * (coeff a n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    simp only [coeff]
    linear_combination ih

private theorem coeff_add (a : ℝ) (m k : ℕ) :
    coeff a (m + k) =
      ((coeff a m).1 * (coeff a k).1 - (1 - a ^ 2) * (coeff a m).2 * (coeff a k).2,
        (coeff a m).1 * (coeff a k).2 + (coeff a m).2 * (coeff a k).1) := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    change coeff a (m + k + 1) = _
    rw [coeff, ih]
    simp only [coeff, Prod.mk.injEq]
    constructor <;> ring

/-- The rows are the coefficients of the horizon normals in the ordered columns
`q - p` and `(p * q).im`. -/
private theorem horizon_determinant (a : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    let (cₘ, sₘ) := coeff a m
    let (cₙ, sₙ) := coeff a n
    (cₘ * sₘ) * (-sₙ ^ 2) - (-sₘ ^ 2) * (cₙ * sₙ) =
      -sₘ * sₙ * (coeff a (n - m)).2 := by
  dsimp only
  have h := coeff_add a m (n - m)
  rw [Nat.add_sub_of_le hmn] at h
  have hs : (coeff a m).1 * (coeff a n).2 - (coeff a m).2 * (coeff a n).1 =
      (coeff a (n - m)).2 := by
    rw [h]
    linear_combination (coeff a (n - m)).2 * coeff_norm a m
  linear_combination -(coeff a m).2 * (coeff a n).2 * hs

private theorem dot_tests_of_det_ne_zero {b₁ b₂ c₁ c₂ d h : ℝ}
    (hne : b₁ * c₂ - c₁ * b₂ ≠ 0)
    (hm : b₁ * d + c₁ * h = 0) (hn : b₂ * d + c₂ * h = 0) : d = 0 ∧ h = 0 := by
  have hd : (b₁ * c₂ - c₁ * b₂) * d = 0 := by linear_combination c₂ * hm - c₁ * hn
  have hh : (b₁ * c₂ - c₁ * b₂) * h = 0 := by linear_combination b₁ * hn - b₂ * hm
  exact ⟨(mul_eq_zero.mp hd).resolve_left hne, (mul_eq_zero.mp hh).resolve_left hne⟩

private theorem dot_tests_of_det_zero {b₁ b₂ c₁ c₂ : ℝ}
    (he : b₁ * c₂ - c₁ * b₂ = 0) :
    (∀ d h : ℝ, b₁ * d + c₁ * h = 0 → b₂ * d + c₂ * h = 0) ∨
    (∀ d h : ℝ, b₂ * d + c₂ * h = 0 → b₁ * d + c₁ * h = 0) := by
  by_cases hb : b₁ = 0
  · by_cases hc : c₁ = 0
    · exact Or.inr (by simp [hb, hc])
    left
    intro d h hm
    have hb₂ : b₂ = 0 := by
      rw [hb, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at he
      exact he.resolve_left hc
    rw [hb, zero_mul, zero_add] at hm
    rw [hb₂, zero_mul, zero_add, (mul_eq_zero.mp hm).resolve_left hc, mul_zero]
  · left
    intro d h hm
    have hz : b₁ * (b₂ * d + c₂ * h) = 0 := by linear_combination b₂ * hm + h * he
    exact (mul_eq_zero.mp hz).resolve_left hb

/-- In the two-point case, two chosen horizons certify all horizons exactly when
the imaginary powers at both horizons and at their difference are nonzero. -/
theorem pair_certifies_iff {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    P.re ≠ 0 → (P.im * Q.im).im ≠ 0 →
    ((∀ x, IsUnitPure x → OptimalAt P Q m x → OptimalAt P Q n x →
        ∀ k, OptimalAt P Q k x) ↔
      (P ^ m).im ≠ 0 ∧ (P ^ n).im ≠ 0 ∧ (P ^ (n - m)).im ≠ 0) := by
  let P := pulse v β * pulse u α
  let Q := pulse u α * pulse v β
  change P.re ≠ 0 → (P.im * Q.im).im ≠ 0 → _
  intro ha₀ hh
  obtain ⟨hP, hQ, ha⟩ := pulse_products hu hv α β
  have hp : P.im ≠ 0 := fun he => hh (by simp [he])
  have h_im (k : ℕ) : (P ^ k).im ≠ 0 ↔ (coeff P.re k).2 ≠ 0 := by
    rw [power_eq hP, im_add, im_coe, zero_add, im_smul, im_idem]
    change (coeff P.re k).2 • P.im ≠ 0 ↔ _
    simp only [ne_eq, smul_eq_zero, hp, or_false]
  rw [h_im, h_im, h_im]
  let b (k : ℕ) := (coeff P.re k).1 * (coeff P.re k).2
  let c (k : ℕ) := -(coeff P.re k).2 ^ 2
  have hdet : b m * c n - c m * b n =
      -(coeff P.re m).2 * (coeff P.re n).2 * (coeff P.re (n - m)).2 :=
    horizon_determinant P.re hmn
  have hdet_iff : b m * c n - c m * b n ≠ 0 ↔
      (coeff P.re m).2 ≠ 0 ∧ (coeff P.re n).2 ≠ 0 ∧ (coeff P.re (n - m)).2 ≠ 0 := by
    rw [hdet]
    simp only [ne_eq, mul_eq_zero, neg_eq_zero, not_or, and_assoc]
  have htest {x : ℍ[ℝ]} (hx : IsUnitPure x) (k : ℕ) :
      OptimalAt P Q k x ↔
        b k * axisDot (Q.im - P.im) x + c k * axisDot (P.im * Q.im).im x = 0 := by
    have hopt : OptimalAt P Q k x ↔ axisDot (normal P Q k) x = 0 :=
      optimal_iff hu hv α β hx k
    have hd := dot_normal (P := P) (Q := Q) hP hQ ha k x
    rw [hopt, hd]
    dsimp only [b, c]
    rw [neg_mul, ← sub_eq_add_neg]
  rw [← hdet_iff]
  constructor
  · intro hcert hzero
    have hsingle := (common_probe_classification hu hv α β).2.2.2 ha₀ hh |>.2.2.2
    rcases dot_tests_of_det_zero hzero with h | h
    · obtain ⟨x, hx, hm, hfail⟩ := hsingle m
      exact hfail ⟨hx, hcert x hx hm ((htest hx n).mpr (h _ _ ((htest hx m).mp hm)))⟩
    · obtain ⟨x, hx, hn, hfail⟩ := hsingle n
      exact hfail ⟨hx, hcert x hx ((htest hx m).mpr (h _ _ ((htest hx n).mp hn))) hn⟩
  · intro hne x hx hm hn
    obtain ⟨hd, horth⟩ := dot_tests_of_det_ne_zero hne ((htest hx m).mp hm) ((htest hx n).mp hn)
    exact (common_probe_iff hu hv α β hx).1.mpr ⟨by rw [dot_smul, hd, mul_zero], horth⟩


/-- For nonparallel imaginary directions, a horizon is inactive exactly when its
power is real. In a singular pair, the two inactive tests leave the whole sphere.
With at least one active test, the two tests cut out the great circle of any
active normal, and two active normals in such a pair are equal. -/
theorem singular_pair_probes {u v : ℍ[ℝ]} (hu : IsUnitPure u) (hv : IsUnitPure v)
    (α β : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let w (k : ℕ) := (star (P ^ k) * Q ^ k).im
    let probes : Set ℍ[ℝ] := {x | IsUnitPure x ∧ OptimalAt P Q m x ∧ OptimalAt P Q n x}
    (P.im * Q.im).im ≠ 0 →
    (∀ k, w k = 0 ↔ (P ^ k).im = 0) ∧
    ((P ^ m).im = 0 ∧ (P ^ n).im = 0 → probes = {x | IsUnitPure x}) ∧
    ((P ^ m).im ≠ 0 → ((P ^ n).im = 0 ∨ (P ^ (n - m)).im = 0) →
      probes = {x | IsUnitPure x ∧ axisDot (w m) x = 0}) ∧
    ((P ^ m).im = 0 → (P ^ n).im ≠ 0 →
      probes = {x | IsUnitPure x ∧ axisDot (w n) x = 0}) ∧
    ((P ^ (n - m)).im = 0 → w n = w m) := by
  let P := pulse v β * pulse u α
  let Q := pulse u α * pulse v β
  let w := normal P Q
  let h := (P.im * Q.im).im
  change h ≠ 0 → _
  intro hh
  obtain ⟨hP, hQ, ha⟩ := pulse_products hu hv α β
  have hp : P.im ≠ 0 := fun he => hh (by simp [h, he])
  have power_zero (k : ℕ) : (P ^ k).im = 0 ↔ (coeff P.re k).2 = 0 := by
    rw [power_eq hP, im_add, im_coe, zero_add, im_smul, im_idem, smul_eq_zero]
    exact or_iff_left hp
  have horth : axisDot (Q.im - P.im) h = 0 := by
    rw [dot_sub]
    change axisDot Q.im (cross P.im Q.im) - axisDot P.im (cross P.im Q.im) = 0
    rw [dot_cross_left, dot_cross_right, sub_zero]
  have inactive (k : ℕ) : w k = 0 ↔ (P ^ k).im = 0 := by
    rw [power_zero]
    constructor
    · intro hw
      have he := dot_normal hP hQ ha k h
      change axisDot (w k) h = _ at he
      rw [hw, horth, dot_self (re_im _), mul_zero, zero_sub] at he
      have hs : (coeff P.re k).2 ^ 2 * normSq h = 0 := by
        have hz : axisDot 0 h = 0 := by simp [axisDot]
        linarith
      have hsq := (mul_eq_zero.mp hs).resolve_right (normSq_pos hh).ne'
      simpa only [pow_two, mul_eq_zero, or_self] using hsq
    · intro hs
      change normal P Q k = 0
      rw [normal_eq hP hQ ha, hs, mul_zero, zero_smul]
      simp
  have equal (hdiff : (P ^ (n - m)).im = 0) : w n = w m := by
    have hz := (power_zero _).mp hdiff
    have hcoef := coeff_add P.re m (n - m)
    rw [Nat.add_sub_of_le hmn, hz, mul_zero, mul_zero, sub_zero, zero_add] at hcoef
    have hnorm := coeff_norm P.re (n - m)
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hnorm
    rw [show w n = (let (c,s) := coeff P.re n
          (c * s) • (Q.im - P.im) - s ^ 2 • h) from normal_eq hP hQ ha n,
      show w m = (let (c,s) := coeff P.re m
          (c * s) • (Q.im - P.im) - s ^ 2 • h) from normal_eq hP hQ ha m, hcoef]
    dsimp only
    rw [show (coeff P.re m).1 * (coeff P.re (n - m)).1 *
        ((coeff P.re m).2 * (coeff P.re (n - m)).1) =
        (coeff P.re m).1 * (coeff P.re m).2 by
      calc
        _ = (coeff P.re m).1 * (coeff P.re m).2 * (coeff P.re (n - m)).1 ^ 2 := by ring
        _ = _ := by rw [hnorm, mul_one],
      mul_pow, hnorm, mul_one]
  have tests (x : ℍ[ℝ]) (hx : IsUnitPure x) (k : ℕ) :
      OptimalAt P Q k x ↔ axisDot (w k) x = 0 := optimal_iff hu hv α β hx k
  refine ⟨inactive, ?_, ?_, ?_, equal⟩
  · rintro ⟨hm, hn⟩
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, (tests x hx m).mpr (by simp [(inactive m).mpr hm, axisDot]),
        (tests x hx n).mpr (by simp [(inactive n).mpr hn, axisDot])⟩
  · intro _ hsing
    ext x
    constructor
    · exact fun hx => ⟨hx.1, (tests x hx.1 m).mp hx.2.1⟩
    · rintro ⟨hx, hm⟩
      refine ⟨hx, (tests x hx m).mpr hm, (tests x hx n).mpr ?_⟩
      rcases hsing with hn | hd
      · simp [(inactive n).mpr hn, axisDot]
      · rwa [equal hd]
  · intro hm _
    ext x
    constructor
    · exact fun hx => ⟨hx.1, (tests x hx.1 n).mp hx.2.2⟩
    · rintro ⟨hx, hn⟩
      exact ⟨hx, (tests x hx m).mpr (by simp [(inactive m).mpr hm, axisDot]),
        (tests x hx n).mpr hn⟩

private theorem pulse_pair_with_inactive_horizon {n : ℕ} (hn : 3 ≤ n) :
    ∃ (u v : ℍ[ℝ]) (α β : ℝ), IsUnitPure u ∧ IsUnitPure v ∧
      let P := pulse v β * pulse u α
      let Q := pulse u α * pulse v β
      P.re ≠ 0 ∧ (P.im * Q.im).im ≠ 0 ∧ (P ^ n).im = 0 := by
  let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let v : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let θ := Real.pi / n
  let a := Real.cos θ
  let t := Real.sqrt a
  let s := Real.sqrt (1 - a)
  let α := 2 * Real.arccos t
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hθ : 0 < θ := div_pos Real.pi_pos hnpos
  have hθ' : θ < Real.pi / 2 := by
    apply (div_lt_iff₀ hnpos).mpr
    calc
      Real.pi < Real.pi / 2 * 3 := by linarith [Real.pi_pos]
      _ ≤ Real.pi / 2 * n := mul_le_mul_of_nonneg_left hn' (by positivity)
  have ha : 0 < a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩
  have ha' : a < 1 := by
    simpa [a] using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := θ)
      le_rfl (by linarith [Real.pi_pos]) hθ
  have ht : t ^ 2 = a := Real.sq_sqrt ha.le
  have ht' : 0 < t := Real.sqrt_pos.mpr ha
  have htle : t ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ha'.le
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr ha')
  have hα : α / 2 = Real.arccos t := by dsimp [α]; ring
  have hcos : Real.cos (α / 2) = t := by
    rw [hα, Real.cos_arccos (by linarith) htle]
  have hsin : Real.sin (α / 2) = s := by rw [hα, Real.sin_arccos, ht]
  have hu : IsUnitPure u := ⟨rfl, by norm_num [u, normSq_def']⟩
  have hv : IsUnitPure v := ⟨rfl, by norm_num [v, normSq_def']⟩
  refine ⟨u, v, α, α, hu, hv, ?_⟩
  dsimp only
  let P := pulse v α * pulse u α
  let Q := pulse u α * pulse v α
  have hP : P = ⟨a, t * s, t * s, -(s * s)⟩ := by
    ext <;> simp [P, pulse, u, v, hcos, hsin, ← ht, sq, re_coe, imI_coe, imJ_coe, imK_coe, mul_comm s t]
  have hQ : Q = ⟨a, t * s, t * s, s * s⟩ := by
    ext <;> simp [Q, pulse, u, v, hcos, hsin, ← ht, sq, re_coe, imI_coe, imJ_coe, imK_coe, mul_comm s t]
  have hre : P.re = a := congrArg (fun x : ℍ[ℝ] => x.re) hP
  change P.re ≠ 0 ∧ (P.im * Q.im).im ≠ 0 ∧ (P ^ n).im = 0
  refine ⟨hre.trans_ne ha.ne', ?_, ?_⟩
  · intro he
    have h := congrArg (fun x : ℍ[ℝ] => x.imI) he
    rw [hP, hQ] at h
    simp only [imI_im, imI_mul, re_im, zero_mul, mul_zero, zero_add, imJ_im, imK_im,
      imI_zero] at h
    have hpos : 0 < t * s * (s * s) := mul_pos (mul_pos ht' hs) (mul_pos hs hs)
    linarith [show -(s * s) * (t * s) = -(t * s * (s * s)) by ring]
  · have hunit : normSq P = 1 := (pulse_products hu hv α α).1
    have hnorm : ‖P‖ = 1 := by
      rw [normSq_eq_norm_mul_self] at hunit
      nlinarith [norm_nonneg P]
    open D5.S3.Quantum.AURICOmega.UnitQuaternionPolar in
    obtain ⟨w, hwre, hwnorm, hw⟩ := exists_eq_cos_arccos_add_sin_smul P hnorm
    have hangle : Real.arccos P.re = θ := by
      rw [hre, Real.arccos_cos hθ.le (by linarith [Real.pi_pos])]
    have hmul : (n : ℝ) * θ = Real.pi := by rw [mul_comm]; exact div_mul_cancel₀ _ hnpos.ne'
    rw [hangle] at hw
    have hpow := (congrArg (· ^ n) hw).trans
      (D5.S3.Quantum.AURICOmega.UnitQuaternionPolar.cos_add_sin_smul_pow w hwre hwnorm θ n)
    rw [hpow, hmul, Real.sin_pi, zero_smul, add_zero, im_coe]

/-- Among ordered distinct pairs of natural horizons, only one and two certify
all-horizon optimality for every pair of pulses. -/
theorem universally_certifying_pair_iff {m n : ℕ} (hmn : m < n) :
    (∀ {u v x : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v → ∀ α β : ℝ, IsUnitPure x →
      let P := pulse v β * pulse u α
      let Q := pulse u α * pulse v β
      OptimalAt P Q m x → OptimalAt P Q n x → ∀ k, OptimalAt P Q k x) ↔
      m = 1 ∧ n = 2 := by
  constructor
  · intro h
    by_cases hn : 3 ≤ n
    · obtain ⟨u, v, α, β, hu, hv, ha, hh, hnzero⟩ := pulse_pair_with_inactive_horizon hn
      have hcert := (pair_certifies_iff hu hv α β hmn.le) ha hh
      exact False.elim (((hcert.mp (fun _ hx => h hu hv α β hx)).2.1 hnzero))
    · by_cases hm : m = 0
      · obtain ⟨u, v, α, β, hu, hv, ha, hh, _⟩ :=
          pulse_pair_with_inactive_horizon (n := 3) le_rfl
        have hcert := (pair_certifies_iff hu hv α β hmn.le) ha hh
        have hfail := (hcert.mp (fun _ hx => h hu hv α β hx)).1
        exact False.elim (hfail (by simp [hm]))
      · omega
  · rintro ⟨rfl, rfl⟩
    intro u v x hu hv α β hx
    dsimp only
    intro h₁ h₂
    have hcommon := common_probe_iff hu hv α β hx
    exact hcommon.1.mpr (hcommon.2.mp ⟨h₁, h₂⟩)

end

end D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe
