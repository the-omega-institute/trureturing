/- GID: D5/S3/Geometry/UnitQuaternions/TerminalTangentBearing
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/TerminalTangentBearing
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Factor the signed terminal tangent defects for an orthogonal endpoint pair. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing

/-- The ordinary Euclidean coordinate dot product, via quaternion conjugation. -/
def dot (a b : ℍ[ℚ]) : ℚ := (star a * b).re

/-- The ambient formula for round transport along the short arc from `a` to `b`. -/
def transport (a b u : ℍ[ℚ]) : ℍ[ℚ] :=
  u - (dot u b / (1 + dot a b)) • (a + b)

/-- The signed comparison of the terminal directions along the direct and two-leg paths. -/
def comparison (x m y : ℍ[ℚ]) : ℚ :=
  dot (transport x y y) (transport m y (transport x m y))

private theorem dot_coordinates (a b : ℍ[ℚ]) :
    dot a b = a.re*b.re + a.imI*b.imI + a.imJ*b.imJ + a.imK*b.imK := by
  simp only [dot, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem dot_comm (a b : ℍ[ℚ]) : dot a b = dot b a := by
  simp only [dot_coordinates]
  ring

private theorem dot_self (a : ℍ[ℚ]) : dot a a = Quaternion.normSq a := by
  rw [dot, Quaternion.star_mul_self, Quaternion.re_coe]

private theorem dot_add_right (a b c : ℍ[ℚ]) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot_coordinates, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add]
  ring

private theorem dot_sub_right (a b c : ℍ[ℚ]) : dot a (b - c) = dot a b - dot a c := by
  simp only [dot_coordinates, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub]
  ring

private theorem dot_smul_right (a b : ℍ[ℚ]) (c : ℚ) : dot a (c • b) = c * dot a b := by
  simp only [dot_coordinates, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul]
  ring

private theorem dot_neg_left (a b : ℍ[ℚ]) : dot (-a) b = -dot a b := by
  simp only [dot_coordinates, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg]
  ring

/-- The Gram determinant of the three lifts, in path order. -/
def gramDet (x m y : ℍ[ℚ]) : ℚ :=
  Matrix.det (Matrix.of (fun i j : Fin 3 => dot (![x, m, y] i) (![x, m, y] j)))

/-- The orthogonal-endpoint bearing law for a signed terminal reading. -/
def BearingLaw (read : ℍ[ℚ] → ℍ[ℚ] → ℍ[ℚ] → ℚ) : Prop :=
  ∀ (x m y : ℍ[ℚ]), Quaternion.normSq x = 1 → Quaternion.normSq m = 1 →
    Quaternion.normSq y = 1 → dot x y = 0 → -1 < dot x m → -1 < dot m y →
    let p := dot x m
    let q := dot m y
    let A := read x m y
    let D := (1 + p)*(1 + q)
    gramDet x m y = 1 - p^2 - q^2 ∧
    D*(1 - A) = 1 - p^2 - q^2 ∧
    D*(1 + A) = (1 + p + q)^2 ∧
    (p = 0 → q = 0 → A = 0) ∧
    (A^2 = 1 ↔ 1 - p^2 - q^2 = 0 ∨ p + q = -1) ∧
    (gramDet x m y ≠ 0 → |p| ≤ 1/2 → |q| ≤ 1/2 →
      (A^2 = 1 ↔ p = -1/2 ∧ q = -1/2))

/-- Both terminal defects and their aliasing criteria for the composed round transport. -/
theorem terminal_tangent_bearing : BearingLaw comparison := by
  intro x m y hx hm hy hxy hp hq
  let p := dot x m
  let q := dot m y
  let A := comparison x m y
  let D := (1 + p)*(1 + q)
  change gramDet x m y = 1 - p^2 - q^2 ∧
    D*(1 - A) = 1 - p^2 - q^2 ∧ D*(1 + A) = (1 + p + q)^2 ∧
    (p = 0 → q = 0 → A = 0) ∧
    (A^2 = 1 ↔ 1 - p^2 - q^2 = 0 ∨ p + q = -1) ∧
    (gramDet x m y ≠ 0 → |p| ≤ 1/2 → |q| ≤ 1/2 →
      (A^2 = 1 ↔ p = -1/2 ∧ q = -1/2))
  change -1 < p at hp
  change -1 < q at hq
  have hdp : 0 < 1 + p := by linarith
  have hdq : 0 < 1 + q := by linarith
  have hD : 0 < D := mul_pos hdp hdq
  have hdirect : transport x y y = -x := by
    simp [transport, dot_self, hy, hxy, add_comm x y]
  have hread : A = q / (1 + p) * (1 + p) +
      ((1 - q / (1 + p) * q) / (1 + q)) * p := by
    have hyx : dot y x = 0 := (dot_comm y x).trans hxy
    have hym : dot y m = q := dot_comm y m
    have hfirst : dot (transport x m y) y = 1 - q / (1 + p) * q := by
      rw [dot_comm, transport]
      simp only [dot_sub_right, dot_smul_right, dot_add_right, dot_self, hy,
        hyx, hym, zero_add]
      rfl
    change comparison x m y = _
    rw [comparison, hdirect, dot_neg_left]
    change -dot x (transport x m y -
      (dot (transport x m y) y / (1 + q)) • (m + y)) = _
    rw [hfirst]
    simp only [transport, dot_sub_right, dot_smul_right, dot_add_right, dot_self, hx,
      hxy, hym, add_zero, zero_sub]
    ring
  have hgram : gramDet x m y = 1 - p^2 - q^2 := by
    have hyx : dot y x = 0 := (dot_comm y x).trans hxy
    have hym : dot y m = q := dot_comm y m
    have hmx : dot m x = p := dot_comm m x
    rw [gramDet, Matrix.det_fin_three]
    change dot x x * dot m m * dot y y - dot x x * q * dot y m -
      p * dot m x * dot y y + p * q * dot y x +
      dot x y * dot m x * dot y m - dot x y * dot m m * dot y x = _
    rw [dot_self, dot_self, dot_self, hx, hm, hy, hxy, hyx, hym, hmx]
    ring
  have hminus : D*(1 - A) = 1 - p^2 - q^2 := by
    rw [hread]
    dsimp only [D]
    field_simp [hdp.ne', hdq.ne']
    ring
  have hplus : D*(1 + A) = (1 + p + q)^2 := by
    rw [hread]
    dsimp only [D]
    field_simp [hdp.ne', hdq.ne']
    ring
  have halias : A^2 = 1 ↔ 1 - p^2 - q^2 = 0 ∨ p + q = -1 := by
    have hpositive : A = 1 ↔ 1 - p^2 - q^2 = 0 := by
      constructor
      · intro h
        simpa [h] using hminus.symm
      · intro h
        rw [h] at hminus
        have hz := (mul_eq_zero.mp hminus).resolve_left hD.ne'
        linarith
    have hnegative : A = -1 ↔ p + q = -1 := by
      constructor
      · intro h
        have hs : (1 + p + q)^2 = 0 := by simpa [h] using hplus.symm
        nlinarith only [hs, sq_nonneg (p + q + 1)]
      · intro h
        have hz : 1 + p + q = 0 := by linarith
        rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hplus
        have hs := (mul_eq_zero.mp hplus).resolve_left hD.ne'
        linarith
    rw [sq_eq_one_iff, hpositive, hnegative]
  refine ⟨hgram, hminus, hplus, ?_, halias, ?_⟩
  · intro hp0 hq0
    rw [hread, hp0, hq0]
    norm_num
  · intro hfull hpabs hqabs
    rw [hgram] at hfull
    rw [halias, or_iff_right hfull]
    have hpmin := (abs_le.mp hpabs).1
    have hqmin := (abs_le.mp hqabs).1
    constructor
    · intro hsum
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hp0, hq0⟩
      norm_num [hp0, hq0]

end D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing
