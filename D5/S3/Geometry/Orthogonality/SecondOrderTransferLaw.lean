/- GID: D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw
   generality: I
   mirror-B: D5/B/S3/Geometry/Orthogonality/SecondOrderTransferLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Quaternion]
   utility: none
   digest: A law on the three-sphere that sees the orientation of three independent points. -/
import D5.S3.Geometry.Orthogonality.EquivariantTuples
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# A second-order law on the three-sphere that sees orientation

On the unit quaternions let `[x, y, z] = x y⁻¹ z`. For `x₋, x₀, y` the law
`F = [[x₀, x₋, x₀], x₀, exp_{x₀} Ω]` continues the step from `x₋` to `x₀`, after the point `x₀` has
been moved by the tangent vector `Ω = η (‖u‖² c - ⟪u, c⟫ u)`, where `u` and `c` are the spherical
logarithms of `x₋` and `y` at `x₀`.

* `law_isometry`: rotations of four-space commute with `F`, and an isometry of determinant `-1`
  exchanges `F` with the law formed from the reversed transfer `[z, y, x]`.
* `law_coefficients`: the coefficients of `F` on `x₋, x₀, y` and on the oriented normal, as explicit
  functions of the three inner products; the reversed law has the opposite normal coefficient.
* `law_mirror_symmetric_tfae`: at an independent triple, `F` commutes with an isometry of
  determinant `-1` exactly when `‖Ω‖` is a multiple of `π`.
* `exists_mirror_symmetric_triple_iff`: such a triple exists exactly if `η = 0` or `|η| > 1 / π²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw

open Module Submodule Matrix Real
open scoped RealInnerProductSpace Quaternion
open D5.S3.Geometry.Orthogonality.EquivariantTuples

section ExpLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The end point of the great circle arc of length `‖v‖` that leaves the unit vector `p` in the
direction of `v`, for `v` orthogonal to `p`. -/
noncomputable def sphereExp (p v : E) : E := cos ‖v‖ • p + sinc ‖v‖ • v

/-- For unit vectors `p` and `q ≠ -p`, the vector orthogonal to `p` of length `arccos ⟪p, q⟫` that
points from `p` towards `q`. -/
noncomputable def sphereLog (p q : E) : E :=
  (arccos ⟪p, q⟫ / sin (arccos ⟪p, q⟫)) • (q - ⟪p, q⟫ • p)

private theorem norm_sub_inner_smul {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖q - ⟪p, q⟫ • p‖ ^ 2 = 1 - ⟪p, q⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, hp, hq, real_inner_comm q p,
    Real.norm_eq_abs, sq_abs]
  ring

private theorem norm_sphereLog {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ ^ 2 < 1) :
    ‖sphereLog p q‖ = arccos ⟪p, q⟫ := by
  have h := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hpq)
  have h0 := arccos_pos.mpr h.2
  have hsp := sin_pos_of_pos_of_lt_pi h0 (arccos_lt_pi.mpr h.1)
  have hs : sin (arccos ⟪p, q⟫) = ‖q - ⟪p, q⟫ • p‖ := by
    rw [sin_arccos, ← norm_sub_inner_smul hp hq, Real.sqrt_sq (norm_nonneg _)]
  rw [sphereLog, norm_smul, ← hs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0.le hsp.le),
    div_mul_cancel₀ _ hsp.ne']

private theorem sphereExp_map (Q : E ≃ₗᵢ[ℝ] E) (p v : E) :
    sphereExp (Q p) (Q v) = Q (sphereExp p v) := by
  simp [sphereExp]

private theorem sphereLog_map (Q : E ≃ₗᵢ[ℝ] E) (p q : E) :
    sphereLog (Q p) (Q q) = Q (sphereLog p q) := by
  simp [sphereLog]

end ExpLog

section Law

/-- The orthonormal basis `(1, i, j, k)` of the quaternions; it fixes the orientation. -/
noncomputable def quaternionBasis : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] :=
  OrthonormalBasis.ofRepr Quaternion.linearIsometryEquivTuple

/-- The transfer `[x, y, z] = x y⁻¹ z`. -/
noncomputable def transfer (x y z : ℍ[ℝ]) : ℍ[ℝ] := x * y⁻¹ * z

/-- The tangent vector `Ω = η (‖u‖² c - ⟪u, c⟫ u)` at `x₀`, with `u = log_{x₀} x₋` and
`c = log_{x₀} y`: `η ‖u‖²` times the part of `c` orthogonal to `u`. -/
noncomputable def kick (η : ℝ) (xm x₀ y : ℍ[ℝ]) : ℍ[ℝ] :=
  η • (‖sphereLog x₀ xm‖ ^ 2 • sphereLog x₀ y -
    ⟪sphereLog x₀ xm, sphereLog x₀ y⟫ • sphereLog x₀ xm)

/-- The second-order law `F(x₋, x₀, y) = [[x₀, x₋, x₀], x₀, exp_{x₀} Ω]`. -/
noncomputable def law (η : ℝ) (xm x₀ y : ℍ[ℝ]) : ℍ[ℝ] :=
  transfer (transfer x₀ xm x₀) x₀ (sphereExp x₀ (kick η xm x₀ y))

/-- The same law formed from the reversed transfer `(x, y, z) ↦ [z, y, x]`. -/
noncomputable def reversedLaw (η : ℝ) (xm x₀ y : ℍ[ℝ]) : ℍ[ℝ] :=
  transfer (sphereExp x₀ (kick η xm x₀ y)) x₀ (transfer x₀ xm x₀)

/-- The coefficient `sin θ sin(sgn(η) ‖Ω‖) / √D` of the law on the oriented normal, where
`θ = arccos ⟪x₋, x₀⟫` and `D` is the Gram determinant of the triple. -/
noncomputable def normalCoefficient (η : ℝ) (xm x₀ y : ℍ[ℝ]) : ℝ :=
  sin (arccos ⟪xm, x₀⟫) * sin (SignType.sign η * ‖kick η xm x₀ y‖) /
    √(gram ℝ ![xm, x₀, y]).det

private noncomputable def normal₃ (a b c : ℍ[ℝ]) : ℍ[ℝ] := cross quaternionBasis ![a, b, c]

private theorem inner_normal₃ (a b c v : ℍ[ℝ]) :
    ⟪normal₃ a b c, v⟫ = Matrix.det !![a.re, b.re, c.re, v.re; a.imI, b.imI, c.imI, v.imI;
      a.imJ, b.imJ, c.imJ, v.imJ; a.imK, b.imK, c.imK, v.imK] := by
  rw [normal₃, (cross_characterization quaternionBasis _).1, Basis.det_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Basis.toMatrix_apply, quaternionBasis, OrthonormalBasis.coe_toBasis_repr_apply]

private theorem inv_of_unit {y : ℍ[ℝ]} (hy : ‖y‖ = 1) : y⁻¹ = star y := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hy]
  simp

/-- The transfer in terms of the inner product and the oriented volume. -/
private theorem transfer_eq {y : ℍ[ℝ]} (hy : ‖y‖ = 1) (x z : ℍ[ℝ]) :
    transfer x y z = ⟪x, y⟫ • z + ⟪y, z⟫ • x - ⟪x, z⟫ • y - normal₃ x y z := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_normal₃, transfer, inv_of_unit hy]
  simp only [Quaternion.inner_def, Matrix.det_succ_row_zero, Matrix.det_fin_zero, Fin.sum_univ_succ,
    Fin.succAbove, Matrix.of_apply, Matrix.submatrix_apply]
  simp [Fin.lt_def]
  ring

private theorem normal₃_map (Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a b c : ℍ[ℝ]) :
    normal₃ (Q a) (Q b) (Q c) = isoDet Q • Q (normal₃ a b c) := by
  rw [normal₃, normal₃, ← (cross_characterization quaternionBasis _).2.2.2]
  congr 1
  funext i; fin_cases i <;> rfl

private theorem normal₃_swap (a b c : ℍ[ℝ]) : normal₃ c b a = -normal₃ a b c := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_neg_left, inner_normal₃, inner_normal₃]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem transfer_smul (r : ℝ) (x u z : ℍ[ℝ]) :
    transfer x (r • u) z = r⁻¹ • transfer x u z := by
  rw [transfer, transfer, smul_inv₀, mul_smul_comm, smul_mul_assoc]

private theorem exists_smul_unit (y : ℍ[ℝ]) : ∃ (r : ℝ) (u : ℍ[ℝ]), ‖u‖ = 1 ∧ y = r • u := by
  obtain rfl | hy := eq_or_ne y 0
  · exact ⟨0, 1, norm_one, by simp⟩
  · have hy' := norm_ne_zero_iff.mpr hy
    exact ⟨‖y‖, ‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'],
      by rw [smul_smul, mul_inv_cancel₀ hy', one_smul]⟩

/-- Rotations preserve the transfer. -/
private theorem transfer_map_of_det_one {Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hQ : isoDet Q = 1) (x y z : ℍ[ℝ]) :
    transfer (Q x) (Q y) (Q z) = Q (transfer x y z) := by
  obtain ⟨r, u, hu, rfl⟩ := exists_smul_unit y
  rw [map_smul, transfer_smul, transfer_smul, map_smul]
  congr 1
  rw [transfer_eq (by rw [Q.norm_map, hu]), transfer_eq hu, normal₃_map, hQ]
  simp

/-- Orientation-reversing isometries reverse the transfer. -/
private theorem transfer_map_of_det_neg_one {Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hQ : isoDet Q = -1)
    (x y z : ℍ[ℝ]) :
    transfer (Q x) (Q y) (Q z) = Q (transfer z y x) := by
  obtain ⟨r, u, hu, rfl⟩ := exists_smul_unit y
  rw [map_smul, transfer_smul, transfer_smul, map_smul]
  congr 1
  rw [transfer_eq (by rw [Q.norm_map, hu]), transfer_eq hu, normal₃_map, hQ, normal₃_swap x u z]
  simp only [LinearIsometryEquiv.inner_map_map, map_sub, map_add, map_smul, map_neg,
    real_inner_comm z x, real_inner_comm z u, real_inner_comm x u]
  module

private theorem kick_map (η : ℝ) (Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (xm x₀ y : ℍ[ℝ]) :
    kick η (Q xm) (Q x₀) (Q y) = Q (kick η xm x₀ y) := by
  simp only [kick, sphereLog_map, Q.norm_map, Q.inner_map_map, map_smul, map_sub]

/-- **Rotations preserve the law, reflections reverse it.** An isometry of four-space of determinant
`1` commutes with the law. An isometry of determinant `-1` carries the reversed law of a triple to
the law of the image triple. -/
theorem law_isometry (η : ℝ) (xm x₀ y : ℍ[ℝ]) (Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    (isoDet Q = 1 → law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y)) ∧
    (isoDet Q = -1 → law η (Q xm) (Q x₀) (Q y) = Q (reversedLaw η xm x₀ y)) := by
  constructor <;> intro hQ
  · rw [law, law, kick_map, sphereExp_map, transfer_map_of_det_one hQ, transfer_map_of_det_one hQ]
  · rw [law, reversedLaw, kick_map, sphereExp_map, transfer_map_of_det_neg_one hQ,
      transfer_map_of_det_neg_one hQ]

end Law

section Coefficients

variable {xm x₀ y : ℍ[ℝ]}

/-- `normal₃` is linear in the third argument and vanishes on repeated arguments. -/
private theorem normal₃_expand (a b : ℍ[ℝ]) (p q r s : ℝ) (y : ℍ[ℝ]) :
    normal₃ (p • b - a) b (r • y + q • a + s • b) = (-r) • normal₃ a b y := by
  refine ext_inner_right ℝ fun v => ?_
  rw [real_inner_smul_left, inner_normal₃, inner_normal₃]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The reflection `[x₀, x₋, x₀] = 2 ⟪x₋, x₀⟫ x₀ - x₋`. -/
private theorem transfer_self (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) :
    transfer x₀ xm x₀ = (2 * ⟪xm, x₀⟫) • x₀ - xm := by
  have h1 : normal₃ x₀ xm x₀ = 0 := by
    have := normal₃_swap x₀ xm x₀
    have h2 : (2 : ℝ) • normal₃ x₀ xm x₀ = 0 := by linear_combination (norm := module) this
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [transfer_eq hm, h1, real_inner_self_eq_norm_sq, h0, real_inner_comm xm x₀]
  module

/-- The Gram determinant of three unit vectors. -/
private theorem norm_sq_normal₃ (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1) :
    ‖normal₃ xm x₀ y‖ ^ 2 = 1 - ⟪xm, x₀⟫ ^ 2 - ⟪x₀, y⟫ ^ 2 - ⟪xm, y⟫ ^ 2 +
      2 * ⟪xm, x₀⟫ * ⟪x₀, y⟫ * ⟪xm, y⟫ := by
  rw [normal₃, (cross_characterization quaternionBasis _).2.1, Matrix.det_fin_three]
  simp only [gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_self_eq_norm_sq, hm, h0, hy, real_inner_comm xm x₀, real_inner_comm x₀ y,
    real_inner_comm xm y]
  ring

/-- For a unit triple with `x₋ ≠ ± x₀` the kick is a multiple of the part of `y` orthogonal to
`x₋` and `x₀`. -/
private theorem kick_eq (η : ℝ) (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (ha : ⟪xm, x₀⟫ ^ 2 < 1) :
    kick η xm x₀ y = (η * arccos ⟪xm, x₀⟫ ^ 2 * (arccos ⟪x₀, y⟫ / sin (arccos ⟪x₀, y⟫))) •
      (y + ((⟪xm, x₀⟫ * ⟪x₀, y⟫ - ⟪xm, y⟫) / (1 - ⟪xm, x₀⟫ ^ 2)) • xm +
        ((⟪xm, x₀⟫ * ⟪xm, y⟫ - ⟪x₀, y⟫) / (1 - ⟪xm, x₀⟫ ^ 2)) • x₀) := by
  have hn := norm_sphereLog h0 hm (by rwa [real_inner_comm])
  have hD : 1 - ⟪xm, x₀⟫ ^ 2 ≠ 0 := by linarith
  have hs2 : sin (arccos ⟪xm, x₀⟫) ^ 2 = 1 - ⟪xm, x₀⟫ ^ 2 := by
    rw [sin_arccos, Real.sq_sqrt (by linarith)]
  have hs : sin (arccos ⟪xm, x₀⟫) ≠ 0 := by
    intro h; rw [h] at hs2; apply hD; rw [← hs2]; ring
  rw [kick, hn, real_inner_comm xm x₀]
  simp only [sphereLog, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, real_inner_self_eq_norm_sq, h0, real_inner_comm xm x₀]
  have hr : arccos ⟪xm, x₀⟫ ^ 2 = (arccos ⟪xm, x₀⟫ / sin (arccos ⟪xm, x₀⟫)) ^ 2 *
      (1 - ⟪xm, x₀⟫ ^ 2) := by
    rw [← hs2]; field_simp
  rw [hr]
  generalize arccos ⟪xm, x₀⟫ / sin (arccos ⟪xm, x₀⟫) = r
  generalize arccos ⟪x₀, y⟫ / sin (arccos ⟪x₀, y⟫) = κ
  match_scalars <;> field_simp <;> ring

private theorem sq_inner_lt_one {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : LinearIndependent ℝ ![p, q]) : ⟪p, q⟫ ^ 2 < 1 := by
  have h1 := norm_sub_inner_smul hp hq
  have h2 : q - ⟪p, q⟫ • p ≠ 0 := by
    intro h0
    have := LinearIndependent.pair_iff.mp h (-⟪p, q⟫) 1 (by linear_combination (norm := module) h0)
    exact one_ne_zero this.2
  have h3 : 0 < ‖q - ⟪p, q⟫ • p‖ ^ 2 := by positivity
  linarith

/-- Facts about an independent unit triple that are used repeatedly. -/
private theorem triple_facts (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) :
    ⟪xm, x₀⟫ ^ 2 < 1 ∧ ⟪x₀, y⟫ ^ 2 < 1 ∧ 0 < ‖normal₃ xm x₀ y‖ ∧
      0 < arccos ⟪xm, x₀⟫ ∧ 0 < arccos ⟪x₀, y⟫ ∧ 0 < sin (arccos ⟪xm, x₀⟫) ∧
      0 < sin (arccos ⟪x₀, y⟫) := by
  have h1 : ⟪xm, x₀⟫ ^ 2 < 1 := sq_inner_lt_one hm h0 (by
    have := hind.comp ![0, 1] (by decide)
    convert this using 1
    ext i : 1; fin_cases i <;> rfl)
  have h2 : ⟪x₀, y⟫ ^ 2 < 1 := sq_inner_lt_one h0 hy (by
    have := hind.comp ![1, 2] (by decide)
    convert this using 1
    ext i : 1; fin_cases i <;> rfl)
  have h3 : ∀ {a : ℝ}, a ^ 2 < 1 → 0 < arccos a ∧ 0 < sin (arccos a) := by
    intro a ha
    have h4 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one a).mp ha)
    have h5 := arccos_pos.mpr h4.2
    exact ⟨h5, sin_pos_of_pos_of_lt_pi h5 (arccos_lt_pi.mpr h4.1)⟩
  exact ⟨h1, h2, norm_pos_iff.mpr ((cross_characterization quaternionBasis _).2.2.1.mpr hind),
    (h3 h1).1, (h3 h2).1,
    (h3 h1).2, (h3 h2).2⟩

/-- The part of `y` orthogonal to `x₋` and `x₀`. -/
private noncomputable def yPerp (xm x₀ y : ℍ[ℝ]) : ℍ[ℝ] :=
  y + ((⟪xm, x₀⟫ * ⟪x₀, y⟫ - ⟪xm, y⟫) / (1 - ⟪xm, x₀⟫ ^ 2)) • xm +
    ((⟪xm, x₀⟫ * ⟪xm, y⟫ - ⟪x₀, y⟫) / (1 - ⟪xm, x₀⟫ ^ 2)) • x₀

private theorem yPerp_facts (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (ha : ⟪xm, x₀⟫ ^ 2 < 1) :
    ⟪xm, yPerp xm x₀ y⟫ = 0 ∧ ⟪x₀, yPerp xm x₀ y⟫ = 0 ∧
      ‖yPerp xm x₀ y‖ ^ 2 * (1 - ⟪xm, x₀⟫ ^ 2) = ‖normal₃ xm x₀ y‖ ^ 2 := by
  have hD : 1 - ⟪xm, x₀⟫ ^ 2 ≠ 0 := by linarith
  have h1 : ⟪xm, yPerp xm x₀ y⟫ = 0 := by
    simp only [yPerp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hm]
    field_simp; ring
  have h2 : ⟪x₀, yPerp xm x₀ y⟫ = 0 := by
    simp only [yPerp, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h0,
      real_inner_comm xm x₀]
    field_simp; ring
  refine ⟨h1, h2, ?_⟩
  have h3 : ‖yPerp xm x₀ y‖ ^ 2 = ⟪y, yPerp xm x₀ y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪y + _ • xm + _ • x₀, yPerp xm x₀ y⟫ = _
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
    ring
  rw [h3, norm_sq_normal₃ hm h0 hy, yPerp, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hy, real_inner_comm xm y,
    real_inner_comm x₀ y]
  field_simp
  ring

/-- The length of the kick of an independent triple. -/
private theorem norm_kick {η : ℝ} (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) :
    ‖kick η xm x₀ y‖ = |η| * arccos ⟪xm, x₀⟫ ^ 2 *
      (arccos ⟪x₀, y⟫ / sin (arccos ⟪x₀, y⟫)) * ‖yPerp xm x₀ y‖ ∧
    ‖yPerp xm x₀ y‖ * sin (arccos ⟪xm, x₀⟫) = ‖normal₃ xm x₀ y‖ ∧
    0 < ‖yPerp xm x₀ y‖ ∧ (η ≠ 0 → 0 < ‖kick η xm x₀ y‖) := by
  obtain ⟨ha, hb, hN, hθ, hχ, hsθ, hsχ⟩ := triple_facts hm h0 hy hind
  have h1 : ‖kick η xm x₀ y‖ = |η| * arccos ⟪xm, x₀⟫ ^ 2 *
      (arccos ⟪x₀, y⟫ / sin (arccos ⟪x₀, y⟫)) * ‖yPerp xm x₀ y‖ := by
    rw [kick_eq η hm h0 ha, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (div_pos hχ hsχ), abs_of_nonneg (sq_nonneg (arccos ⟪xm, x₀⟫))]
    rfl
  have h2 : ‖yPerp xm x₀ y‖ * sin (arccos ⟪xm, x₀⟫) = ‖normal₃ xm x₀ y‖ := by
    refine (pow_left_inj₀ (by positivity) hN.le two_ne_zero).mp ?_
    rw [mul_pow, sin_arccos, Real.sq_sqrt (by linarith), (yPerp_facts hm h0 hy ha).2.2]
  have h3 : 0 < ‖yPerp xm x₀ y‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_mul] at h2
    exact hN.ne h2
  refine ⟨h1, h2, h3, fun hη => ?_⟩
  rw [h1]
  have := abs_pos.mpr hη
  positivity

/-- The law of an independent unit triple, before normalising the directions. -/
private theorem law_core (η : ℝ) (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) :
    law η xm x₀ y = cos ‖kick η xm x₀ y‖ • ((2 * ⟪xm, x₀⟫) • x₀ - xm) +
        (sin (arccos ⟪xm, x₀⟫) * sin (SignType.sign η * ‖kick η xm x₀ y‖) / ‖normal₃ xm x₀ y‖) •
          (⟪xm, x₀⟫ • yPerp xm x₀ y + normal₃ xm x₀ y) ∧
    reversedLaw η xm x₀ y = cos ‖kick η xm x₀ y‖ • ((2 * ⟪xm, x₀⟫) • x₀ - xm) +
        (sin (arccos ⟪xm, x₀⟫) * sin (SignType.sign η * ‖kick η xm x₀ y‖) / ‖normal₃ xm x₀ y‖) •
          (⟪xm, x₀⟫ • yPerp xm x₀ y - normal₃ xm x₀ y) := by
  obtain ⟨ha, hb, hN, hθ, hχ, hsθ, hsχ⟩ := triple_facts hm h0 hy hind
  obtain ⟨p1, p2, -⟩ := yPerp_facts hm h0 hy ha
  obtain ⟨hφ, hPN, hP, -⟩ := norm_kick (η := η) hm h0 hy hind
  set φ := ‖kick η xm x₀ y‖ with hφdef
  set K := η * arccos ⟪xm, x₀⟫ ^ 2 * (arccos ⟪x₀, y⟫ / sin (arccos ⟪x₀, y⟫)) with hK
  have hkick : kick η xm x₀ y = K • yPerp xm x₀ y := kick_eq η hm h0 ha
  have hc : sin (arccos ⟪xm, x₀⟫) * sin (SignType.sign η * φ) / ‖normal₃ xm x₀ y‖ = sinc φ * K := by
    rw [← hPN]
    have hsK : K = SignType.sign η * (φ / ‖yPerp xm x₀ y‖) := by
      rw [hφ, hK, mul_div_cancel_right₀ _ hP.ne']
      nth_rewrite 1 [← sign_mul_abs η]
      ring
    have hsin : sin (SignType.sign η * φ) = SignType.sign η * sin φ := by
      rcases lt_trichotomy η 0 with h | h | h
      · simp [sign_neg h]
      · simp [h]
      · simp [sign_pos h]
    rw [hsin]
    by_cases hφ0 : φ = 0
    · rw [hsK, hφ0]; simp
    · rw [sinc_of_ne_zero hφ0, hsK]
      field_simp
  rw [hc]
  have hxf : ‖(2 * ⟪xm, x₀⟫) • x₀ - xm‖ = 1 := by
    have : ‖(2 * ⟪xm, x₀⟫) • x₀ - xm‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, hm, h0, real_inner_comm xm x₀,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have hexp : sphereExp x₀ (kick η xm x₀ y) = cos φ • x₀ + (sinc φ * K) • yPerp xm x₀ y := by
    rw [sphereExp, ← hφdef, hkick, smul_smul]
  have hst : normal₃ ((2 * ⟪xm, x₀⟫) • x₀ - xm) x₀ (cos φ • x₀ + (sinc φ * K) • yPerp xm x₀ y) =
      (-(sinc φ * K)) • normal₃ xm x₀ y := by
    rw [← normal₃_expand xm x₀ (2 * ⟪xm, x₀⟫) (sinc φ * K *
      ((⟪xm, x₀⟫ * ⟪x₀, y⟫ - ⟪xm, y⟫) / (1 - ⟪xm, x₀⟫ ^ 2))) (sinc φ * K) (cos φ + sinc φ * K *
      ((⟪xm, x₀⟫ * ⟪xm, y⟫ - ⟪x₀, y⟫) / (1 - ⟪xm, x₀⟫ ^ 2))) y]
    congr 1
    rw [yPerp]; module
  have i1 : ⟪(2 * ⟪xm, x₀⟫) • x₀ - xm, x₀⟫ = ⟪xm, x₀⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h0]; ring
  have i2 : ⟪x₀, cos φ • x₀ + (sinc φ * K) • yPerp xm x₀ y⟫ = cos φ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, p2,
      real_inner_self_eq_norm_sq, h0]; ring
  have i3 : ⟪(2 * ⟪xm, x₀⟫) • x₀ - xm, cos φ • x₀ + (sinc φ * K) • yPerp xm x₀ y⟫ =
      cos φ * ⟪xm, x₀⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, i1, inner_sub_left,
      real_inner_smul_left, p1, p2]; ring
  constructor
  · rw [law, transfer_self hm h0, hexp, transfer_eq h0, i1, i2, i3, hst]
    module
  · rw [reversedLaw, transfer_self hm h0, hexp, transfer_eq h0, normal₃_swap, hst,
      real_inner_comm x₀ (cos φ • x₀ + (sinc φ * K) • yPerp xm x₀ y),
      real_inner_comm ((2 * ⟪xm, x₀⟫) • x₀ - xm) (cos φ • x₀ + (sinc φ * K) • yPerp xm x₀ y),
      real_inner_comm ((2 * ⟪xm, x₀⟫) • x₀ - xm) x₀, i1, i2, i3]
    module

private theorem sqrt_det_gram : √(gram ℝ ![xm, x₀, y]).det = ‖normal₃ xm x₀ y‖ := by
  rw [← (cross_characterization quaternionBasis _).2.1, Real.sqrt_sq (norm_nonneg _), normal₃]

/-- **The coefficients of the law.** Let `x₋, x₀, y` be independent unit quaternions with
`a = ⟪x₋, x₀⟫`, `b = ⟪x₀, y⟫`, `e = ⟪x₋, y⟫` and Gram determinant `D`. The coefficients of the law
on `x₋, x₀, y` and the oriented normal `*(x₋ ∧ x₀ ∧ y)` are explicit functions of `a, b, e`, since
`‖Ω‖ = |η| θ² (χ / sin χ) √D / sin θ` for `θ = arccos a`, `χ = arccos b`. The reversed law has the
same coefficients on the arguments and the opposite coefficient on the normal. -/
theorem law_coefficients (η : ℝ) (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) {a b e δ : ℝ} (ha : ⟪xm, x₀⟫ = a)
    (hb : ⟪x₀, y⟫ = b) (he : ⟪xm, y⟫ = e) (hδ : normalCoefficient η xm x₀ y = δ) :
    law η xm x₀ y =
      (-cos ‖kick η xm x₀ y‖ + a * (a * b - e) * δ / (1 - a ^ 2)) • xm +
      (2 * a * cos ‖kick η xm x₀ y‖ + a * (a * e - b) * δ / (1 - a ^ 2)) • x₀ +
      (a * δ) • y + δ • cross quaternionBasis ![xm, x₀, y] ∧
    reversedLaw η xm x₀ y =
      (-cos ‖kick η xm x₀ y‖ + a * (a * b - e) * δ / (1 - a ^ 2)) • xm +
      (2 * a * cos ‖kick η xm x₀ y‖ + a * (a * e - b) * δ / (1 - a ^ 2)) • x₀ +
      (a * δ) • y + (-δ) • cross quaternionBasis ![xm, x₀, y] ∧
    ‖kick η xm x₀ y‖ = |η| * arccos a ^ 2 * (arccos b / sin (arccos b)) *
      (√(1 - a ^ 2 - b ^ 2 - e ^ 2 + 2 * a * b * e) / sin (arccos a)) := by
  obtain ⟨ha1, -, -, -, -, hsθ, -⟩ := triple_facts hm h0 hy hind
  obtain ⟨hφ, hPN, -, -⟩ := norm_kick (η := η) hm h0 hy hind
  obtain ⟨e1, e2⟩ := law_core η hm h0 hy hind
  rw [normalCoefficient, sqrt_det_gram] at hδ
  have ha' : 1 - ⟪xm, x₀⟫ ^ 2 ≠ 0 := by linarith
  rw [hδ] at e1 e2
  subst ha hb he
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, yPerp, ← normal₃]
    match_scalars <;> field_simp
  · rw [e2, yPerp, ← normal₃]
    match_scalars <;> field_simp
  · rw [hφ, ← norm_sq_normal₃ hm h0 hy, Real.sqrt_sq (norm_nonneg _), ← hPN,
      mul_div_cancel_right₀ _ hsθ.ne']

private theorem normalCoefficient_eq_zero_iff (η : ℝ) (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1)
    (hy : ‖y‖ = 1) (hind : LinearIndependent ℝ ![xm, x₀, y]) :
    normalCoefficient η xm x₀ y = 0 ↔ ∃ k : ℤ, ‖kick η xm x₀ y‖ = k * π := by
  obtain ⟨-, -, hN, -, -, hsθ, -⟩ := triple_facts hm h0 hy hind
  have h1 : (∃ k : ℤ, ‖kick η xm x₀ y‖ = k * π) ↔ sin ‖kick η xm x₀ y‖ = 0 := by
    rw [Real.sin_eq_zero_iff]
    exact exists_congr fun k => eq_comm
  have h2 : sin ((SignType.sign η : ℝ) * ‖kick η xm x₀ y‖) = 0 ↔ sin ‖kick η xm x₀ y‖ = 0 := by
    rcases lt_trichotomy η 0 with h | h | h
    · simp [sign_neg h]
    · simp [h, kick]
    · simp [sign_pos h]
  rw [normalCoefficient, h1, sqrt_det_gram, div_eq_zero_iff, mul_eq_zero, h2]
  simp [hsθ.ne', hN.ne']

/-- A family of triples with an explicit kick. -/
private theorem explicit_triple (η : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t < π) :
    ∃ xm x₀ y : ℍ[ℝ], ‖xm‖ = 1 ∧ ‖x₀‖ = 1 ∧ ‖y‖ = 1 ∧ LinearIndependent ℝ ![xm, x₀, y] ∧
      ‖kick η xm x₀ y‖ = |η| * t ^ 3 := by
  have hs := sin_pos_of_pos_of_lt_pi h0 hπ
  have hsc := sin_sq_add_cos_sq t
  let xm : ℍ[ℝ] := ⟨cos t, -sin t, 0, 0⟩
  let x₀ : ℍ[ℝ] := ⟨1, 0, 0, 0⟩
  let y : ℍ[ℝ] := ⟨cos t, 0, sin t, 0⟩
  have hnorm : ∀ q : ℍ[ℝ], q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 → ‖q‖ = 1 := by
    intro q hq
    have h1 := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def', hq, ← sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1.symm
  have n1 : ‖xm‖ = 1 := hnorm _ (by simp [xm])
  have n2 : ‖x₀‖ = 1 := hnorm _ (by simp [x₀])
  have n3 : ‖y‖ = 1 := hnorm _ (by simp [y])
  have i1 : ⟪xm, x₀⟫ = cos t := by simp [Quaternion.inner_def, xm, x₀]
  have i2 : ⟪x₀, y⟫ = cos t := by simp [Quaternion.inner_def, y, x₀]
  have i3 : ⟪xm, y⟫ = cos t ^ 2 := by simp [Quaternion.inner_def, xm, y, sq]
  have hind : LinearIndependent ℝ ![xm, x₀, y] := by
    rw [← (cross_characterization quaternionBasis _).2.2.1]
    change normal₃ xm x₀ y ≠ 0
    have h1 := norm_sq_normal₃ n1 n2 n3
    rw [i1, i2, i3] at h1
    have h2 : ‖normal₃ xm x₀ y‖ ^ 2 = (sin t ^ 2) ^ 2 := by
      rw [h1, show sin t ^ 2 = 1 - cos t ^ 2 by linarith]; ring
    intro h3
    rw [h3, norm_zero] at h2
    have : 0 < (sin t ^ 2) ^ 2 := by positivity
    linarith
  refine ⟨xm, x₀, y, n1, n2, n3, hind, ?_⟩
  obtain ⟨hφ, hPN, hP, -⟩ := norm_kick (η := η) n1 n2 n3 hind
  have hac : arccos (cos t) = t := arccos_cos h0.le hπ.le
  have hyp : ‖yPerp xm x₀ y‖ = sin t := by
    have h1 := (yPerp_facts n1 n2 n3 (by rw [i1]; nlinarith)).2.2
    rw [norm_sq_normal₃ n1 n2 n3, i1, i2, i3] at h1
    have h2 : (‖yPerp xm x₀ y‖ ^ 2 - sin t ^ 2) * sin t ^ 2 = 0 := by
      rw [show sin t ^ 2 = 1 - cos t ^ 2 by linarith]; linear_combination h1
    have h3 : ‖yPerp xm x₀ y‖ ^ 2 = sin t ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (by positivity))
    exact (pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero).mp h3
  rw [hφ, i1, i2, hac, hyp]
  field_simp

/-- **The law sees orientation.** For an independent triple of unit quaternions the following are
equivalent: every isometry commutes with the law at this triple; one isometry of determinant `-1`
does; the value of the law lies in the span of the arguments; the law and the reversed law agree at
the triple; `‖Ω‖` is an integer multiple of `π`. -/
theorem law_mirror_symmetric_tfae (η : ℝ) (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) :
    [∀ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y),
      ∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 ∧ law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y),
      law η xm x₀ y ∈ span ℝ {xm, x₀, y},
      law η xm x₀ y = reversedLaw η xm x₀ y,
      ∃ k : ℤ, ‖kick η xm x₀ y‖ = k * π].TFAE := by
  obtain ⟨e1, e2, -⟩ := law_coefficients η hm h0 hy hind rfl rfl rfl rfl
  -- the law as a map of triples
  have h := (isometry_equivariant_tfae quaternionBasis hind
    (G := fun x : Fin 3 → ℍ[ℝ] => law η (x 0) (x 1) (x 2))
    (fun Q hQ => (law_isometry η xm x₀ y Q).1 hQ)
    (c := ![_, _, _]) (e1.trans (by rw [Fin.sum_univ_three]; rfl))).2
  have hN : cross quaternionBasis ![xm, x₀, y] ≠ 0 :=
    (cross_characterization quaternionBasis _).2.2.1.mpr hind
  have hr : Set.range ![xm, x₀, y] = {xm, x₀, y} := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [eq_comm]
  rw [hr] at h
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 4
  tfae_have 1 ↔ 5 := (h.out 1 3).trans (normalCoefficient_eq_zero_iff η hm h0 hy hind)
  tfae_have 4 ↔ 1 := by
    refine Iff.trans ?_ (h.out 1 3).symm
    rw [e1, e2, add_right_inj, smul_left_inj hN, self_eq_neg]
  tfae_finish

/-- The tangent vector of an independent triple is shorter than `|η| π³`. -/
private theorem norm_kick_lt {η : ℝ} (hη : η ≠ 0) (hm : ‖xm‖ = 1) (h0 : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    (hind : LinearIndependent ℝ ![xm, x₀, y]) : ‖kick η xm x₀ y‖ < |η| * π ^ 3 := by
  obtain ⟨ha, hb, -, -⟩ := triple_facts hm h0 hy hind
  have lt : ∀ {a : ℝ}, a ^ 2 < 1 → arccos a < π := fun h =>
    arccos_lt_pi.mpr (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp h)).1
  have hu : ‖sphereLog x₀ xm‖ < π := by
    rw [real_inner_comm] at ha
    rw [norm_sphereLog h0 hm ha]; exact lt ha
  have hc : ‖sphereLog x₀ y‖ < π := by rw [norm_sphereLog h0 hy hb]; exact lt hb
  rw [kick, norm_smul, Real.norm_eq_abs]
  set u := sphereLog x₀ xm
  set c := sphereLog x₀ y
  have h1 : ‖‖u‖ ^ 2 • c - ⟪u, c⟫ • u‖ ^ 2 = ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖c‖ ^ 2 - ⟪u, c⟫ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u c, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h2 : ‖‖u‖ ^ 2 • c - ⟪u, c⟫ • u‖ ≤ ‖u‖ ^ 2 * ‖c‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [h1]
    nlinarith [mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ⟪u, c⟫)]
  have h3 : ‖u‖ ^ 2 * ‖c‖ < π ^ 3 := by
    calc ‖u‖ ^ 2 * ‖c‖ ≤ π ^ 2 * ‖c‖ := by gcongr
      _ < π ^ 2 * π := by gcongr
      _ = π ^ 3 := by ring
  exact mul_lt_mul_of_pos_left (h2.trans_lt h3) (abs_pos.mpr hη)

/-- **When some triple is mirror symmetric.** An independent triple of unit quaternions at which the
law commutes with an isometry of determinant `-1` exists exactly if `η = 0` or `|η| > 1 / π²`. So for
`0 < |η| ≤ 1 / π²` no isometry of determinant `-1` commutes with the law at any independent triple of
unit quaternions. -/
theorem exists_mirror_symmetric_triple_iff (η : ℝ) :
    (∃ xm x₀ y : ℍ[ℝ], ‖xm‖ = 1 ∧ ‖x₀‖ = 1 ∧ ‖y‖ = 1 ∧ LinearIndependent ℝ ![xm, x₀, y] ∧
      ∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 ∧ law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y)) ↔
    η = 0 ∨ 1 < |η| * π ^ 2 := by
  have h25 : ∀ {xm x₀ y : ℍ[ℝ]}, ‖xm‖ = 1 → ‖x₀‖ = 1 → ‖y‖ = 1 →
      LinearIndependent ℝ ![xm, x₀, y] → ((∃ Q : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], isoDet Q = -1 ∧
        law η (Q xm) (Q x₀) (Q y) = Q (law η xm x₀ y)) ↔ ∃ k : ℤ, ‖kick η xm x₀ y‖ = k * π) :=
    fun hm h0 hy hind => (law_mirror_symmetric_tfae η hm h0 hy hind).out 2 5
  have hπ := Real.pi_pos
  constructor
  · rintro ⟨xm, x₀, y, hm, h0, hy, hind, hQ⟩
    obtain ⟨k, hk⟩ := (h25 hm h0 hy hind).mp hQ
    rw [or_iff_not_imp_left]
    intro hη
    have h1 := (norm_kick (η := η) hm h0 hy hind).2.2.2 hη
    have h2 := norm_kick_lt hη hm h0 hy hind
    rw [hk] at h1 h2
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℝ) < k := pos_of_mul_pos_left h1 hπ.le
      exact_mod_cast (by exact_mod_cast this : 0 < k)
    have h3 : 1 * π < (|η| * π ^ 2) * π := by nlinarith
    exact lt_of_mul_lt_mul_right h3 hπ.le
  · intro h
    -- choose `t` with `|η| t ^ 3 = π`, or any `t` for `η = 0`
    obtain ⟨t, h0, h1, k, hk⟩ : ∃ t : ℝ, 0 < t ∧ t < π ∧ ∃ k : ℤ, |η| * t ^ 3 = k * π := by
      rcases h with rfl | h
      · exact ⟨1, one_pos, by linarith [Real.pi_gt_three], 0, by simp⟩
      · have hη : 0 < |η| := by
          by_contra hn
          nlinarith [abs_nonneg η, le_antisymm (not_lt.mp hn) (abs_nonneg η)]
        have hp : 0 < π / |η| := div_pos hπ hη
        have hc : ((π / |η|) ^ ((1 : ℝ) / 3)) ^ 3 = π / |η| := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
        refine ⟨(π / |η|) ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hp _, ?_, 1, ?_⟩
        · refine (pow_lt_pow_iff_left₀ (Real.rpow_pos_of_pos hp _).le hπ.le three_ne_zero).mp ?_
          rw [hc, div_lt_iff₀ hη]
          nlinarith
        · rw [hc]; field_simp; norm_num
    obtain ⟨xm, x₀, y, hm, h0', hy, hind, hφ⟩ := explicit_triple η h0 h1
    exact ⟨xm, x₀, y, hm, h0', hy, hind, (h25 hm h0' hy hind).mpr ⟨k, by rw [hφ, hk]⟩⟩

end Coefficients

end D5.S3.Geometry.Orthogonality.SecondOrderTransferLaw
