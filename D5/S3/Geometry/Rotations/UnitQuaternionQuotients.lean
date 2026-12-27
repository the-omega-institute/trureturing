/- GID: D5/S3/Geometry/Rotations/UnitQuaternionQuotients
   generality: I
   mirror-B: D5/B/S3/Geometry/Rotations/UnitQuaternionQuotients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.UnitaryGroup]
   utility: none
   digest: Unit quaternions modulo sign are SO(3) as a topological group. -/
import D5.S3.Quantum.AURICOmega.ProjectiveQuaternionModel
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The rotation group as a quotient of the unit quaternions

* `exists_rotation_equiv`: the unit quaternions modulo sign are isomorphic, as a topological group,
  to the rotation group `SO(3)`. The class of `p` acts on imaginary parts as `w ↦ p w p*`, and the
  square of the inner product of two unit quaternions is `(1 + tr (x y⁻¹)) / 4` for their rotations.
* `equiv_of_kernel_in_sign`: a Hausdorff topological group onto which the unit quaternions map
  continuously with kernel inside `{1, -1}` is the group of unit quaternions or `SO(3)`, by an
  isomorphism with explicit values.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Rotations.UnitQuaternionQuotients

open scoped Quaternion InnerProductSpace Matrix
open D5.S3.Quantum.AURICOmega.ProjectiveQuaternionModel

private theorem compact_unitQuat : CompactSpace (unitary ℍ[ℝ]) :=
  isCompact_iff_compactSpace.mp (by
    rw [D5.S3.Quantum.AURICOmega.QuaternionComparisonModel.coe_unitary_eq_sphere]
    exact isCompact_sphere 0 1)

private theorem coe_neg_one : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := rfl

/-- The matrix of `w ↦ p w p*` on the pure quaternions. -/
private def rotMat (p : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2, 2 * (p.imI * p.imJ - p.re * p.imK),
      2 * (p.imI * p.imK + p.re * p.imJ);
    2 * (p.imI * p.imJ + p.re * p.imK), p.re ^ 2 - p.imI ^ 2 + p.imJ ^ 2 - p.imK ^ 2,
      2 * (p.imJ * p.imK - p.re * p.imI);
    2 * (p.imI * p.imK - p.re * p.imJ), 2 * (p.imJ * p.imK + p.re * p.imI),
      p.re ^ 2 - p.imI ^ 2 - p.imJ ^ 2 + p.imK ^ 2]

private theorem rotMat_mul (p q : ℍ[ℝ]) : rotMat (p * q) = rotMat p * rotMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem rotMat_one : rotMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

private theorem rotMat_star (p : ℍ[ℝ]) : rotMat (star p) = (rotMat p)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> ring

private theorem norm_components (p : unitary ℍ[ℝ]) :
    (p : ℍ[ℝ]).re ^ 2 + (p : ℍ[ℝ]).imI ^ 2 + (p : ℍ[ℝ]).imJ ^ 2 + (p : ℍ[ℝ]).imK ^ 2 = 1 := by
  have h : star (p : ℍ[ℝ]) * p = 1 := Unitary.star_mul_self_of_mem p.2
  rw [Quaternion.star_mul_self] at h
  have h1 : Quaternion.normSq (p : ℍ[ℝ]) = 1 := congrArg QuaternionAlgebra.re h
  rwa [Quaternion.normSq_def'] at h1

/-- The unit quaternion with coordinates `a, b, c, d`. -/
private def mkUnit (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : unitary ℍ[ℝ] :=
  ⟨⟨a, b, c, d⟩, by
    have h1 : Quaternion.normSq (⟨a, b, c, d⟩ : ℍ[ℝ]) = 1 := by
      rw [Quaternion.normSq_def']; exact h
    constructor
    · rw [Quaternion.star_mul_self, h1, Quaternion.coe_one]
    · rw [Quaternion.self_mul_star, h1, Quaternion.coe_one]⟩

private theorem rotMat_mem (p : unitary ℍ[ℝ]) :
    rotMat p ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · rw [← rotMat_star, ← rotMat_mul, Unitary.star_mul_self_of_mem p.2, rotMat_one]
  · have h : (rotMat p).det = ((p : ℍ[ℝ]).re ^ 2 + (p : ℍ[ℝ]).imI ^ 2 + (p : ℍ[ℝ]).imJ ^ 2 +
        (p : ℍ[ℝ]).imK ^ 2) ^ 3 := by
      rw [Matrix.det_fin_three]
      simp [rotMat]
      ring
    rw [h, norm_components, one_pow]

/-- The homomorphism from the unit quaternions to the rotation group. -/
private def rotHom : unitary ℍ[ℝ] →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun p := ⟨rotMat p, rotMat_mem p⟩
  map_one' := Subtype.ext rotMat_one
  map_mul' p q := Subtype.ext (rotMat_mul p q)

private theorem continuous_rotHom : Continuous rotHom := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have h0 : Continuous fun p : unitary ℍ[ℝ] => (p : ℍ[ℝ]).re :=
    Quaternion.continuous_re.comp continuous_subtype_val
  have h1 : Continuous fun p : unitary ℍ[ℝ] => (p : ℍ[ℝ]).imI :=
    Quaternion.continuous_imI.comp continuous_subtype_val
  have h2 : Continuous fun p : unitary ℍ[ℝ] => (p : ℍ[ℝ]).imJ :=
    Quaternion.continuous_imJ.comp continuous_subtype_val
  have h3 : Continuous fun p : unitary ℍ[ℝ] => (p : ℍ[ℝ]).imK :=
    Quaternion.continuous_imK.comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;>
    simp only [rotMat, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one] <;>
    fun_prop

private theorem rotHom_ker (p : unitary ℍ[ℝ]) : rotHom p = 1 ↔ p = 1 ∨ p = -1 := by
  constructor
  · intro h
    have h1 : rotMat p = 1 := congrArg Subtype.val h
    have hn := norm_components p
    have e00 := congrFun (congrFun h1 0) 0
    have e11 := congrFun (congrFun h1 1) 1
    have e22 := congrFun (congrFun h1 2) 2
    simp only [rotMat, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
      at e00 e11 e22
    have hI : (p : ℍ[ℝ]).imI = 0 := by nlinarith [sq_nonneg (p : ℍ[ℝ]).imI]
    have hJ : (p : ℍ[ℝ]).imJ = 0 := by nlinarith [sq_nonneg (p : ℍ[ℝ]).imJ]
    have hK : (p : ℍ[ℝ]).imK = 0 := by nlinarith [sq_nonneg (p : ℍ[ℝ]).imK]
    have hr : (p : ℍ[ℝ]).re * (p : ℍ[ℝ]).re = 1 := by rw [hI, hJ, hK] at hn; linarith
    rcases mul_self_eq_one_iff.mp hr with h5 | h5
    · left; refine Subtype.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;> simp [h5, hI, hJ, hK]
    · right
      refine Subtype.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;> simp [h5, hI, hJ, hK, coe_neg_one]
  · rintro (rfl | rfl)
    · exact map_one _
    · refine Subtype.ext ?_
      change rotMat ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1
      rw [coe_neg_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotMat]

private theorem exists_first_column (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    ∃ p : unitary ℍ[ℝ], ∀ i, rotMat p i 0 = u i := by
  by_cases h : u 0 = -1
  · have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    refine ⟨mkUnit 0 0 1 0 (by norm_num), fun i => ?_⟩
    fin_cases i <;> simp [rotMat, mkUnit, h, h1, h2]
  · have hpos : 0 < 2 * (1 + u 0) := by
      have : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
      have := lt_of_le_of_ne this (Ne.symm h)
      linarith
    obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, s ≠ 0 ∧ s ^ 2 = 2 * (1 + u 0) :=
      ⟨√(2 * (1 + u 0)), (Real.sqrt_pos.mpr hpos).ne', Real.sq_sqrt hpos.le⟩
    have hs2' : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    refine ⟨mkUnit ((1 + u 0) / s) 0 (-u 2 / s) (u 1 / s) ?_, fun i => ?_⟩
    · field_simp
      linear_combination hu - hs2
    · fin_cases i <;> simp [rotMat, mkUnit] <;> field_simp
      · linear_combination -hu - (u 0) * hs2
      · linear_combination -(u 1) * hs2
      · linear_combination -(u 2) * hs2

private theorem exists_half_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a ^ 2 - b ^ 2 = c ∧ 2 * a * b = s := by
  by_cases hc : c = -1
  · have hs : s = 0 := by nlinarith [sq_nonneg s]
    exact ⟨0, 1, by norm_num, by rw [hc]; norm_num, by rw [hs]; ring⟩
  · have hpos : 0 < (1 + c) / 2 := by
      have : -1 ≤ c := by nlinarith [sq_nonneg s]
      have := lt_of_le_of_ne this (Ne.symm hc)
      linarith
    obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, a ≠ 0 ∧ a ^ 2 = (1 + c) / 2 :=
      ⟨√((1 + c) / 2), (Real.sqrt_pos.mpr hpos).ne', Real.sq_sqrt hpos.le⟩
    have hb : (s / (2 * a)) ^ 2 = (1 - c) / 2 := by
      have h1 : 1 + c ≠ 0 := by linarith
      rw [div_pow, mul_pow, ha2]
      field_simp
      linear_combination h
    exact ⟨a, s / (2 * a), by rw [ha2, hb]; ring, by rw [ha2, hb]; ring, by field_simp⟩

private theorem rotHom_surjective : Function.Surjective rotHom := by
  rintro ⟨Q, hQ⟩
  have hQ' := hQ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hQ
  have h00 := congrFun (congrFun hQ.1 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.one_apply_eq] at h00
  obtain ⟨p, hp⟩ := exists_first_column (fun i => Q i 0) (by linear_combination h00)
  obtain ⟨P, hP⟩ : ∃ P : Matrix.specialOrthogonalGroup (Fin 3) ℝ, P = (rotHom p)⁻¹ * ⟨Q, hQ'⟩ :=
    ⟨_, rfl⟩
  have hPv : (P : Matrix (Fin 3) (Fin 3) ℝ) = (rotMat p)ᵀ * Q := by rw [hP]; rfl
  have hpo := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (rotMat_mem p).1
  have hPc : ∀ i, (P : Matrix (Fin 3) (Fin 3) ℝ) i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
    intro i
    rw [hPv, ← hpo, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hp j]
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R = P := ⟨_, rfl⟩
  have hRP := P.2
  rw [← hR] at hRP hPc
  have hrow := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hRP.1
  have hcol := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hRP.1
  have hdet : R.det = 1 := hRP.2
  have c0 : R 0 0 = 1 := hPc 0
  have c1 : R 1 0 = 0 := hPc 1
  have c2 : R 2 0 = 0 := hPc 2
  have r00 := congrFun (congrFun hrow 0) 0
  have k11 := congrFun (congrFun hcol 1) 1
  have k22 := congrFun (congrFun hcol 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.one_apply_eq] at r00 k11 k22
  rw [c0] at r00
  have r01 : R 0 1 = 0 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  have r02 : R 0 2 = 0 := by nlinarith [sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  rw [Matrix.det_fin_three, c0, c1, c2, r01, r02] at hdet
  rw [r01] at k11
  rw [r02] at k22
  have hsq : (R 1 1 - R 2 2) ^ 2 + (R 1 2 + R 2 1) ^ 2 = 0 := by
    linear_combination k11 + k22 - 2 * hdet
  have e22 : R 2 2 = R 1 1 := by nlinarith [sq_nonneg (R 1 1 - R 2 2), sq_nonneg (R 1 2 + R 2 1)]
  have e12 : R 1 2 = -R 2 1 := by nlinarith [sq_nonneg (R 1 1 - R 2 2), sq_nonneg (R 1 2 + R 2 1)]
  obtain ⟨a, b, hab, hc, hs⟩ := exists_half_angle (c := R 1 1) (s := R 2 1)
    (by linear_combination k11)
  have hq : rotHom (mkUnit a b 0 0 (by linear_combination hab)) = P := by
    refine Subtype.ext ?_
    rw [← hR]
    change rotMat _ = R
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMat, mkUnit, c0, c1, c2, r01, r02, e22, e12] <;>
      linarith
  exact ⟨p * mkUnit a b 0 0 (by linear_combination hab), by
    rw [map_mul, hq, hP, mul_inv_cancel_left]⟩

/-- A continuous bijective homomorphism from a compact group to a Hausdorff group is an isomorphism
of topological groups. -/
private theorem exists_continuousMulEquiv {H K : Type*} [Group H] [Group K] [TopologicalSpace H]
    [TopologicalSpace K] [CompactSpace H] [T2Space K] (f : H →* K) (hf : Continuous f)
    (hb : Function.Bijective f) : ∃ e : H ≃ₜ* K, ∀ x, e x = f x := by
  let E : H ≃* K := MulEquiv.ofBijective f hb
  have hE : Continuous E.toEquiv := hf
  exact ⟨{ E with
    continuous_toFun := hf
    continuous_invFun := hE.continuous_symm_of_equiv_compact_to_t2 }, fun x => rfl⟩

private theorem exists_equiv_of_ker {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    (F : unitary ℍ[ℝ] →* K) (hF : Continuous F) (hs : Function.Surjective F)
    (hk : ∀ p, F p = 1 ↔ p = 1 ∨ p = -1) :
    ∃ e : ProjectiveQuaternion ≃ₜ* K, ∀ p : unitary ℍ[ℝ], e (QuotientGroup.mk p) = F p := by
  have := compact_unitQuat
  let f : ProjectiveQuaternion →* K := QuotientGroup.lift signSubgroup F fun x hx => (hk x).mpr hx
  have hf : Continuous f := hF.quotient_lift _
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
      exact (QuotientGroup.eq_one_iff p).mpr ((hk p).mp hx)
    · intro k
      obtain ⟨p, hp⟩ := hs k
      exact ⟨QuotientGroup.mk p, hp⟩
  obtain ⟨e, he⟩ := exists_continuousMulEquiv f hf hb
  exact ⟨e, fun p => he _⟩

/-- **The rotation group.** The unit quaternions modulo sign are isomorphic, as a topological
group, to `SO(3)`. The rotation of the class of `p` sends the imaginary part of `w` to the imaginary
part of `p w p*`, and the squared inner product of two classes is `(1 + tr (x y⁻¹)) / 4` in terms of
their rotations. -/
theorem exists_rotation_equiv :
    ∃ e : ProjectiveQuaternion ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (∀ (p : unitary ℍ[ℝ]) (w : ℍ[ℝ]),
        (e (QuotientGroup.mk p) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![w.imI, w.imJ, w.imK] =
          ![((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imI, ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imJ,
            ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imK]) ∧
      ∀ x y : ProjectiveQuaternion, projectiveModel.kappa x y =
        (1 + Matrix.trace ((e x * (e y)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ)) / 4 := by
  obtain ⟨e, he⟩ := exists_equiv_of_ker rotHom continuous_rotHom rotHom_surjective rotHom_ker
  refine ⟨e, fun p w => ?_, fun x y => ?_⟩
  · rw [he]
    change rotMat p *ᵥ _ = _
    ext i
    fin_cases i <;> simp [rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
    rw [he, he, ← map_inv, ← map_mul]
    change ⟪(p : ℍ[ℝ]), (q : ℍ[ℝ])⟫_ℝ ^ 2 =
      (1 + Matrix.trace (rotMat ((p : ℍ[ℝ]) * star (q : ℍ[ℝ])))) / 4
    have h1 := norm_components (p * q⁻¹)
    change ((p : ℍ[ℝ]) * star (q : ℍ[ℝ])).re ^ 2 + ((p : ℍ[ℝ]) * star (q : ℍ[ℝ])).imI ^ 2 +
      ((p : ℍ[ℝ]) * star (q : ℍ[ℝ])).imJ ^ 2 + ((p : ℍ[ℝ]) * star (q : ℍ[ℝ])).imK ^ 2 = 1 at h1
    rw [Quaternion.inner_def, Matrix.trace_fin_three]
    generalize (p : ℍ[ℝ]) * star (q : ℍ[ℝ]) = r at h1 ⊢
    simp only [rotMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h1 / 4

/-- **Quotients by signs.** A Hausdorff topological group that is the image of the unit quaternions
under a continuous homomorphism `F` with kernel inside `{1, -1}` is isomorphic, as a topological
group, to the unit quaternions or to `SO(3)`. The isomorphism sends `F p` to `p` in the first case
and to the rotation `w ↦ p w p*` of the pure quaternions in the second. -/
theorem equiv_of_kernel_in_sign {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    (F : unitary ℍ[ℝ] →* K) (hF : Continuous F) (hs : Function.Surjective F)
    (hk : ∀ p, F p = 1 → p = 1 ∨ p = -1) :
    (∃ e : K ≃ₜ* unitary ℍ[ℝ], ∀ p, e (F p) = p) ∨
      ∃ e : K ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ (p : unitary ℍ[ℝ]) (w : ℍ[ℝ]),
        (e (F p) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![w.imI, w.imJ, w.imK] =
          ![((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imI, ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imJ,
            ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).imK] := by
  have := compact_unitQuat
  by_cases h : F (-1) = 1
  · right
    obtain ⟨e, he⟩ := exists_equiv_of_ker F hF hs fun p =>
      ⟨hk p, by rintro (rfl | rfl); exacts [map_one F, h]⟩
    obtain ⟨e', he', -⟩ := exists_rotation_equiv
    refine ⟨e.symm.trans e', fun p w => ?_⟩
    have h1 : (e.symm.trans e') (F p) = e' (QuotientGroup.mk p) := by
      rw [← he p]; exact congrArg e' (e.symm_apply_apply _)
    rw [h1, he']
  · left
    obtain ⟨e, he⟩ := exists_continuousMulEquiv F hF ⟨by
      rw [injective_iff_map_eq_one]
      intro p hp
      rcases hk p hp with h1 | rfl
      · exact h1
      · exact absurd hp h, hs⟩
    exact ⟨e.symm, fun p => by rw [← he p]; exact e.symm_apply_apply p⟩

end D5.S3.Geometry.Rotations.UnitQuaternionQuotients
