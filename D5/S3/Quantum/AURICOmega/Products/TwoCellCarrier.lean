/- GID: D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/TwoCellCarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairs of unit quaternions up to a common sign are SO(4), and the reading is a trace. -/

import D5.S3.Quantum.AURICOmega.Products.TwoCellReading
import D5.S3.Quantum.AURICOmega.UnitQuaternionPolar

/-! The carrier of two unit-quaternion cells at the parameter `1`.

A reflection of the quaternions in the orthogonal complement of a unit quaternion `u` is
`w ↦ -(u * star w * u)`. Hence a product of an even number of reflections is a two-sided translation
`w ↦ p * w * q` by unit quaternions, and a product of an odd number is `w ↦ p * star w * q`. Since
reflections generate the linear isometries, and every unit quaternion is a square, the linear
isometries of determinant one are exactly the maps `v ↦ p * v * q⁻¹`. The linear isometries of
determinant minus one are exactly the maps `v ↦ p * star v * q⁻¹`.

A pair `x` of unit quaternions acts by `v ↦ x.1 * v * x.2⁻¹`. The second factor acts by its inverse,
so that the action respects the product of pairs. The joint reading with parameter `1` is
`(1 + ⟪x.1, y.1⟫ * ⟪x.2, y.2⟫) / 2`. It equals `(1 + tr (Xᵀ * Y) / 4) / 2` for the matrices `X` and
`Y` of the two actions, because the trace of `v ↦ p * v * q⁻¹` is four times the product of the real
parts of `p` and `q`. Two configurations therefore read one exactly when they act in the same way,
and the pairs with this identification form the group `SO(4)`. Flipping one cell of `(1, 1)` gives
the action `v ↦ -v`, which has determinant one and reads zero against the identity. -/

open scoped InnerProductSpace Quaternion Matrix

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel (coe_unitary_eq_sphere inner_eq_components)
open D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open D5.S3.Quantum.AURICOmega.UnitQuaternionPolar

/-- The reflection in the orthogonal complement of a nonzero quaternion has determinant minus one,
and it is `w ↦ -(u * star w * u)` for a unit quaternion `u`. -/
private theorem exists_reflection_eq {v : ℍ[ℝ]} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = -1 ∧
      ∃ u : unitary ℍ[ℝ], ∀ w, (ℝ ∙ v)ᗮ.reflection w = -(u * star w * u) := by
  constructor
  · have h := Submodule.det_reflection (𝕜 := ℝ) (K := (ℝ ∙ v)ᗮ)
    rwa [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
  · have hu : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
    refine ⟨⟨_, coe_unitary_eq_sphere.symm.subset (mem_sphere_zero_iff_norm.mpr hu)⟩, fun w => ?_⟩
    have hs : (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v = ⟪‖v‖⁻¹ • v, w⟫_ℝ • ‖v‖⁻¹ • v := by
      rw [real_inner_smul_left, smul_smul]
      congr 1
      ring
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    change -(2 • (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v - w) = _
    rw [hs, two_smul]
    generalize ‖v‖⁻¹ • v = u at hu ⊢
    have h1 : u.re * u.re + u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK = 1 := by
      rw [← inner_eq_components, real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [inner_eq_components]
    ext
    · simp only [neg_sub, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_add,
        QuaternionAlgebra.re_smul, smul_eq_mul, QuaternionAlgebra.re_neg, Quaternion.re_mul,
        Quaternion.re_star, QuaternionAlgebra.imI_star, mul_neg, sub_neg_eq_add,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
      linear_combination -w.re * h1
    · simp only [neg_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imI_smul, smul_eq_mul, QuaternionAlgebra.imI_neg, Quaternion.imI_mul,
        Quaternion.re_mul, Quaternion.re_star, QuaternionAlgebra.imI_star, mul_neg, sub_neg_eq_add,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, Quaternion.imJ_mul,
        Quaternion.imK_mul]
      linear_combination -w.imI * h1
    · simp only [neg_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imJ_smul, smul_eq_mul, QuaternionAlgebra.imJ_neg, Quaternion.imJ_mul,
        Quaternion.re_mul, Quaternion.re_star, QuaternionAlgebra.imI_star, mul_neg, sub_neg_eq_add,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, Quaternion.imI_mul,
        Quaternion.imK_mul, neg_add_rev]
      linear_combination -w.imJ * h1
    · simp only [neg_sub, QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.imK_smul, smul_eq_mul, QuaternionAlgebra.imK_neg, Quaternion.imK_mul,
        Quaternion.re_mul, Quaternion.re_star, QuaternionAlgebra.imI_star, mul_neg, sub_neg_eq_add,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, Quaternion.imI_mul,
        Quaternion.imJ_mul, neg_add_rev]
      linear_combination -w.imK * h1

/-- A product of reflections in the orthogonal complements of quaternions either has determinant
one and is `w ↦ p * w * q` for unit quaternions `p` and `q`, or has determinant minus one and is
`w ↦ p * star w * q` for unit quaternions `p` and `q`. -/
private theorem prod_reflection_cases (l : List ℍ[ℝ]) (A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hA : A = (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod) :
    (LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 1 ∧
        ∃ p q : unitary ℍ[ℝ], ∀ w, A w = p * w * q) ∨
      (LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = -1 ∧
        ∃ p q : unitary ℍ[ℝ], ∀ w, A w = p * star w * q) := by
  induction l generalizing A with
  | nil =>
    subst hA
    exact Or.inl ⟨LinearMap.det_id, 1, 1, fun w => by simp⟩
  | cons v l ih =>
    obtain ⟨B, hB⟩ : ∃ B, B = (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod := ⟨_, rfl⟩
    rw [List.map_cons, List.prod_cons, ← hB] at hA
    have hd : LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) =
        LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) *
          LinearMap.det (B.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
      rw [hA, ← LinearMap.det_comp]
      rfl
    have ha : ∀ w, A w = (ℝ ∙ v)ᗮ.reflection (B w) := fun w => by
      rw [hA]
      rfl
    rcases eq_or_ne v 0 with rfl | hv
    · have h1 : ∀ w : ℍ[ℝ], (ℝ ∙ (0 : ℍ[ℝ]))ᗮ.reflection w = w := fun w =>
        Submodule.reflection_mem_subspace_eq_self (by simp)
      have hAB : A = B := LinearIsometryEquiv.ext fun w => by rw [ha, h1]
      rw [hAB]
      exact ih B hB
    obtain ⟨hr, u, hu⟩ := exists_reflection_eq hv
    rw [hd, hr]
    rcases ih B hB with ⟨h, p, q, hpq⟩ | ⟨h, p, q, hpq⟩
    · refine Or.inr ⟨by rw [h, mul_one], -(u * star q), star p * u, fun w => ?_⟩
      rw [ha, hu, hpq]
      simp [Unitary.coe_neg, mul_assoc]
    · refine Or.inl ⟨by rw [h, neg_one_mul, neg_neg], -(u * star q), star p * u, fun w => ?_⟩
      rw [ha, hu, hpq]
      simp [Unitary.coe_neg, mul_assoc]

/-- Every linear isometry of the quaternions either has determinant one and is `w ↦ p * w * q`, or
has determinant minus one and is `w ↦ p * star w * q`, for unit quaternions `p` and `q`. -/
private theorem isometry_cases (A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    (LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 1 ∧
        ∃ p q : unitary ℍ[ℝ], ∀ w, A w = p * w * q) ∨
      (LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = -1 ∧
        ∃ p q : unitary ℍ[ℝ], ∀ w, A w = p * star w * q) := by
  obtain ⟨l, -, hl⟩ := A.reflections_generate_dim
  exact prod_reflection_cases l A hl

/-- Every unit quaternion is the square of a unit quaternion. -/
private theorem exists_mul_self_eq (p : unitary ℍ[ℝ]) : ∃ r : unitary ℍ[ℝ], r * r = p := by
  have hp : ‖(p : ℍ[ℝ])‖ = 1 := CStarRing.norm_coe_unitary p
  obtain ⟨n, hn0, hn1, h⟩ := exists_eq_cos_arccos_add_sin_smul (p : ℍ[ℝ]) hp
  have h2 := cos_add_sin_smul_pow n hn0 hn1 (Real.arccos (p : ℍ[ℝ]).re / 2) 2
  rw [Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← h] at h2
  have hr : ‖_‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
    ((norm_pow _ 2).symm.trans ((congrArg norm h2).trans hp))
  exact ⟨⟨_, coe_unitary_eq_sphere.symm.subset (mem_sphere_zero_iff_norm.mpr hr)⟩,
    Subtype.ext ((sq _).symm.trans h2)⟩

/-- The two-sided translation `v ↦ x.1 * v * x.2⁻¹` as a linear isometry of the quaternions. -/
private def translation (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toLinearEquiv := ((Unitary.toUnits x.1).mulLeftLinearEquiv ℝ ℍ[ℝ]).trans
    ((Unitary.toUnits x.2⁻¹).mulRightLinearEquiv ℝ)
  norm_map' v := (CStarRing.norm_mul_coe_unitary _ x.2⁻¹).trans
    (CStarRing.norm_coe_unitary_mul x.1 v)

/-- Two-sided translations compose like the pairs of unit quaternions. -/
private theorem translation_mul (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    translation (x * y) = translation x * translation y :=
  LinearIsometryEquiv.ext fun v => by
    change ((x.1 * y.1 : unitary ℍ[ℝ]) : ℍ[ℝ]) * v * (((x.2 * y.2)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      x.1 * (y.1 * v * ((y.2⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])) * ((x.2⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])
    simp only [mul_inv_rev, MulMemClass.coe_mul, mul_assoc]

/-- A two-sided translation by unit quaternions has determinant one. -/
private theorem det_translation (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    LinearMap.det ((translation x).toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 1 := by
  obtain ⟨r, hr⟩ := exists_mul_self_eq x.1
  obtain ⟨s, hs⟩ := exists_mul_self_eq x.2
  have hx : x = (r, s) * (r, s) := Prod.ext hr.symm hs.symm
  have hd : LinearMap.det ((translation x).toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) =
      LinearMap.det ((translation (r, s)).toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) *
        LinearMap.det ((translation (r, s)).toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
    rw [hx, translation_mul, ← LinearMap.det_comp]
    rfl
  rw [hd]
  rcases isometry_cases (translation (r, s)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num

/-- A linear isometry `A` of the quaternions has determinant one exactly when it is a two-sided
translation `v ↦ p * v * q⁻¹` by unit quaternions `p` and `q`. -/
theorem det_eq_one_iff_exists_mul_mul_inv (A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 1 ↔
      ∃ p q : unitary ℍ[ℝ], ∀ v : ℍ[ℝ], A v = p * v * ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  constructor
  · intro h
    rcases isometry_cases A with ⟨-, p, q, hpq⟩ | ⟨h', -⟩
    · exact ⟨p, q⁻¹, fun v => by rw [inv_inv, hpq]⟩
    · rw [h] at h'
      norm_num at h'
  · rintro ⟨p, q, h⟩
    rw [(LinearIsometryEquiv.ext h : A = translation (p, q))]
    exact det_translation (p, q)

/-- A linear isometry `A` of the quaternions has determinant minus one exactly when it is a
two-sided translation of the conjugate, `v ↦ p * star v * q⁻¹`, by unit quaternions `p` and `q`. -/
theorem det_eq_neg_one_iff_exists_mul_star_mul_inv (A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = -1 ↔
      ∃ p q : unitary ℍ[ℝ], ∀ v : ℍ[ℝ], A v = p * star v * ((q⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  constructor
  · intro h
    rcases isometry_cases A with ⟨h', -⟩ | ⟨-, p, q, hpq⟩
    · rw [h] at h'
      norm_num at h'
    · exact ⟨p, q⁻¹, fun v => by rw [inv_inv, hpq]⟩
  · rintro ⟨p, q, hpq⟩
    obtain ⟨hr, u, hu⟩ := exists_reflection_eq (one_ne_zero (α := ℍ[ℝ]))
    have h := (det_eq_one_iff_exists_mul_mul_inv ((ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection.trans A)).mpr
      ⟨-(p * star u), q * u, fun v => by
        rw [LinearIsometryEquiv.trans_apply, hu, hpq]
        simp [Unitary.coe_neg, ← Unitary.star_eq_inv, mul_assoc]⟩
    have hd : LinearMap.det (((ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection.trans A).toLinearEquiv :
        ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) *
          LinearMap.det ((ℝ ∙ (1 : ℍ[ℝ]))ᗮ.reflection.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) :=
      LinearMap.det_comp _ _
    rw [hd, hr] at h
    linarith

/-- The congruence on the group of pairs of unit quaternions that identifies two configurations
when their joint reading with parameter `1` is one. -/
def readingOneCon : Con (unitary ℍ[ℝ] × unitary ℍ[ℝ]) where
  r x y := reading 1 x y = 1
  iseqv := ⟨reading_self 1, fun h => (reading_symm 1 _ _).trans h, fun h h' => by
    rw [reading_one_eq_one_iff] at h h' ⊢
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp⟩
  mul' h h' := by
    rw [reading_one_eq_one_iff] at h h' ⊢
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Prod.ext_iff]

/-- The orthonormal basis `1, i, j, k` of the quaternions. -/
private def quaternionBasis : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] :=
  .ofRepr Quaternion.linearIsometryEquivTuple

/-- The coordinates in the basis `1, i, j, k` are the four components. -/
private theorem coe_repr_quaternionBasis (v : ℍ[ℝ]) :
    ⇑(quaternionBasis.toBasis.repr v) = Quaternion.equivTuple ℝ v :=
  rfl

/-- The matrix of a linear isometry of determinant one lies in `SO(4)`. -/
private theorem toMatrix_mem (A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hA : LinearMap.det (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 1) :
    LinearMap.toMatrix quaternionBasis.toBasis quaternionBasis.toBasis
      (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, by rw [LinearMap.det_toMatrix, hA]⟩
  have h := A.toMatrix_mem_unitaryGroup quaternionBasis quaternionBasis
  rw [Matrix.mem_unitaryGroup_iff] at h
  exact (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mpr h

/-- The homomorphism that sends a pair of unit quaternions to the matrix of its two-sided
translation in the basis `1, i, j, k`. -/
private def rotationHom :
    unitary ℍ[ℝ] × unitary ℍ[ℝ] →* Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  MonoidHom.mk' (fun x => ⟨_, toMatrix_mem (translation x) (det_translation x)⟩) fun x y =>
    Subtype.ext (by
      change LinearMap.toMatrix _ _ ((translation (x * y)).toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) =
        LinearMap.toMatrix _ _ _ * LinearMap.toMatrix _ _ _
      rw [← LinearMap.toMatrix_comp, translation_mul]
      rfl)

/-- The matrix of a pair acts on the coordinates as the two-sided translation. -/
private theorem rotationHom_mulVec (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) (v : ℍ[ℝ]) :
    (rotationHom x : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ Quaternion.equivTuple ℝ v =
      Quaternion.equivTuple ℝ (x.1 * v * ((x.2⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])) := by
  rw [← coe_repr_quaternionBasis, ← coe_repr_quaternionBasis]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ v

/-- Every matrix in `SO(4)` is the matrix of a two-sided translation. -/
private theorem rotationHom_surjective : Function.Surjective rotationHom := by
  intro M
  obtain ⟨hM, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp M.2
  set f := Matrix.toLin quaternionBasis.toBasis quaternionBasis.toBasis
    (M : Matrix (Fin 4) (Fin 4) ℝ) with hf
  have hi : ∀ v w, ⟪f v, f w⟫_ℝ = ⟪v, w⟫_ℝ := by
    intro v w
    have h : ∀ v w : ℍ[ℝ], ⟪v, w⟫_ℝ =
        Quaternion.equivTuple ℝ v ⬝ᵥ Quaternion.equivTuple ℝ w := fun v w => by
      rw [inner_eq_components]
      simp [dotProduct, Fin.sum_univ_four]
    have hr : ∀ v, Quaternion.equivTuple ℝ (f v) =
        (M : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ Quaternion.equivTuple ℝ v := fun v => by
      rw [← coe_repr_quaternionBasis, ← coe_repr_quaternionBasis, hf, Matrix.repr_toLin]
    rw [h, h, hr, hr, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hM, Matrix.one_mulVec]
  let A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (f.isometryOfInner hi).toLinearIsometryEquiv rfl
  have hA : (A.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = f := rfl
  obtain ⟨p, q, h⟩ := (det_eq_one_iff_exists_mul_mul_inv A).mp (by
    rw [hA, hf, LinearMap.det_toLin, hd])
  refine ⟨(p, q), Subtype.ext ?_⟩
  change LinearMap.toMatrix _ _ ((translation (p, q)).toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = _
  rw [← (LinearIsometryEquiv.ext h : A = translation (p, q)), hA, hf,
    LinearMap.toMatrix_toLin]

/-- The trace of the matrix of the two-sided translation `v ↦ x.1 * v * x.2⁻¹` is four times the
product of the real parts of `x.1` and `x.2`. -/
private theorem trace_rotationHom (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    (rotationHom x : Matrix (Fin 4) (Fin 4) ℝ).trace =
      4 * ((x.1 : ℍ[ℝ]).re * (x.2 : ℍ[ℝ]).re) := by
  have h : ∀ v : ℍ[ℝ], ∀ i, ((rotationHom x : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ
      Quaternion.equivTuple ℝ v) i = Quaternion.equivTuple ℝ (x.1 * v * star (x.2 : ℍ[ℝ])) i :=
    fun v i => congrFun (rotationHom_mulVec x v) i
  have h0 := h ⟨1, 0, 0, 0⟩ 0
  have h1 := h ⟨0, 1, 0, 0⟩ 1
  have h2 := h ⟨0, 0, 1, 0⟩ 2
  have h3 := h ⟨0, 0, 0, 1⟩ 3
  simp only [Matrix.mulVec, dotProduct, Fin.isValue, Quaternion.equivTuple_apply,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_four, Matrix.cons_val_zero, mul_one,
    Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val, Quaternion.re_mul, sub_zero,
    Quaternion.re_star, Quaternion.imI_mul, zero_add, QuaternionAlgebra.imI_star, mul_neg,
    sub_neg_eq_add, Quaternion.imJ_mul, sub_self, QuaternionAlgebra.imJ_star, Quaternion.imK_mul,
    QuaternionAlgebra.imK_star, zero_sub, neg_mul, neg_neg] at h0 h1 h2 h3
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, h0, h1, h2, h3]
  ring

/-- The joint reading with parameter `1` in terms of the matrices of the two configurations. -/
private theorem reading_one_eq_trace (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading 1 x y = (1 + ((rotationHom x : Matrix (Fin 4) (Fin 4) ℝ)ᵀ *
      (rotationHom y : Matrix (Fin 4) (Fin 4) ℝ)).trace / 4) / 2 := by
  have h : (rotationHom x : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * (rotationHom y) =
      (rotationHom (x⁻¹ * y) : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [map_mul, map_inv]
    rfl
  have hre : ∀ u v : unitary ℍ[ℝ], ((u⁻¹ * v : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      ⟪(u : ℍ[ℝ]), (v : ℍ[ℝ])⟫_ℝ := fun u v => by
    rw [inner_eq_components, ← Unitary.star_eq_inv]
    simp
  rw [h, trace_rotationHom, reading_eq_inner, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
    Prod.snd_inv, hre, hre]
  ring

/-- Two configurations read one with parameter `1` exactly when they have the same matrix. -/
private theorem readingOneCon_eq_ker : readingOneCon = Con.ker rotationHom := by
  refine Con.ext fun x y => ?_
  change reading 1 x y = 1 ↔ rotationHom x = rotationHom y
  constructor
  · intro h
    rcases (reading_one_eq_one_iff x y).mp h with rfl | rfl
    · rfl
    · have ht : translation (-x.1, -x.2) = translation x := LinearIsometryEquiv.ext fun v => by
        change ((-x.1 : unitary ℍ[ℝ]) : ℍ[ℝ]) * v * star ((-x.2 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          x.1 * v * star (x.2 : ℍ[ℝ])
        simp only [Unitary.coe_neg, star_neg, neg_mul, mul_neg, neg_neg]
      exact Subtype.ext (by
        change LinearMap.toMatrix _ _ _ = LinearMap.toMatrix _ _ _
        rw [ht])
  · intro h
    rw [reading_one_eq_trace, h, ← reading_one_eq_trace, reading_self]

/-- The pairs of unit quaternions, identified when they read one, form a group isomorphic to
`SO(4)`. The isomorphism sends the class of `x` to the matrix of `v ↦ x.1 * v * x.2⁻¹` in the basis
`1, i, j, k`, and the joint reading of `x` and `y` is `(1 + tr (Xᵀ * Y) / 4) / 2` for the matrices
`X` and `Y` of their classes. -/
theorem exists_mulEquiv_specialOrthogonalGroup :
    ∃ e : readingOneCon.Quotient ≃* Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      (∀ (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) (v : ℍ[ℝ]),
        (e (x : readingOneCon.Quotient) : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ
            Quaternion.equivTuple ℝ v =
          Quaternion.equivTuple ℝ (x.1 * v * ((x.2⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]))) ∧
      ∀ x y : unitary ℍ[ℝ] × unitary ℍ[ℝ],
        reading 1 x y =
          (1 + ((e (x : readingOneCon.Quotient) : Matrix (Fin 4) (Fin 4) ℝ)ᵀ *
            (e (y : readingOneCon.Quotient) : Matrix (Fin 4) (Fin 4) ℝ)).trace / 4) / 2 :=
  ⟨(Con.congr (.refl _) readingOneCon_eq_ker).trans
    (Con.quotientKerEquivOfSurjective rotationHom rotationHom_surjective),
    rotationHom_mulVec, reading_one_eq_trace⟩

end D5.S3.Quantum.AURICOmega.Products.TwoCellCarrier
