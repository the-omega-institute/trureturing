/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaSemilinear
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaSemilinear
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rigidity of projective semilinear maps on determinant-one classes. -/
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaProjective

/-! Rigidity of projective semilinear maps on determinant-one classes. -/

set_option autoImplicit false

namespace Camina

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open scoped MatrixGroups

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

private theorem map_gl_transvection (e : F ≃+* F) {i j : ι} (hij : i ≠ j) (b : F) :
    GeneralLinearGroup.map e.toRingHom (toGL (transvection hij b)) =
      toGL (transvection hij (e b)) := by
  apply Units.ext
  ext k l
  simp [GeneralLinearGroup.map_apply, transvection_coe, Matrix.single, Matrix.one_apply,
    apply_ite e]

private theorem trace_gl_transvection {i j : ι} (hij : i ≠ j) (b : F) :
    Matrix.trace ((toGL (transvection hij b) : GL ι F) : Matrix ι ι F) =
      (Fintype.card ι : F) := by
  change Matrix.trace (↑(transvection hij b) : Matrix ι ι F) = _
  simp [transvection_coe, Matrix.trace_single_eq_of_ne i j b hij]

/-- Conjugation by a projective matrix, composed with an entrywise field automorphism,
preserves the projective image of the special linear group. -/
theorem pgl_conj_field_preserves_psl (g : PGL(ι, F)) (e : F ≃+* F)
    (x : ProjectiveSpecialLinearGroup ι F) :
    ∃ y : ProjectiveSpecialLinearGroup ι F,
      ProjectiveSpecialLinearGroup.toPGL y =
        g * pglAut e (ProjectiveSpecialLinearGroup.toPGL x) * g⁻¹ := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  let s := SpecialLinearGroup.map e.toRingHom x
  let y := g * toGL s * g⁻¹
  have hy : y.det = 1 := by
    have hs : (toGL s).det = 1 := by
      apply Units.ext
      exact s.property
    simp [y, hs]
  let z : SpecialLinearGroup ι F := ⟨y.val, by simpa using congrArg Units.val hy⟩
  refine ⟨QuotientGroup.mk z, ?_⟩
  have hmap : toGL s = GeneralLinearGroup.map e.toRingHom (toGL x) := Units.ext rfl
  have hz : toGL z = y := Units.ext rfl
  simp [hz, y, hmap]

/-- In dimension nonzero in the field, a projective semilinear element centralizing
the image of PSL has trivial projective and field components. -/
theorem pgl_eq_one_and_field_eq_one_of_centralizes_psl [Nontrivial ι]
    (htrace : (Fintype.card ι : F) ≠ 0) (g : PGL(ι, F)) (e : F ≃+* F)
    (h : ∀ x : ProjectiveSpecialLinearGroup ι F,
      g * pglAut e (ProjectiveSpecialLinearGroup.toPGL x) * g⁻¹ =
        ProjectiveSpecialLinearGroup.toPGL x) : g = 1 ∧ e = 1 := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  have hconj {i j : ι} (hij : i ≠ j) (b : F) :
      g * toGL (transvection hij (e b)) * g⁻¹ = toGL (transvection hij b) := by
    have hpgl := h (QuotientGroup.mk (transvection hij b))
    simp only [ProjectiveSpecialLinearGroup.toPGL_mk, pglAut_mk, map_gl_transvection,
      ← map_inv, ← map_mul] at hpgl
    obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hpgl.symm
    have ht := congrArg (fun a : GL ι F ↦ Matrix.trace a.val) hu
    simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.trace_units_conj] at ht
    rw [Matrix.scalar_apply, ← Matrix.op_smul_eq_mul_diagonal, Matrix.trace_smul,
      trace_gl_transvection, trace_gl_transvection] at ht
    change (Fintype.card ι : F) * (u : F) = (Fintype.card ι : F) at ht
    have hu1 : u = 1 := Units.ext <|
      (mul_right_inj' htrace).mp (ht.trans (mul_one _).symm)
    simpa [hu1] using hu.symm
  have hg : g ∈ Subgroup.center (GL ι F) := by
    apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    apply Matrix.mem_range_scalar_of_commute_single
    intro i j hij
    have ht := hconj hij (1 : F)
    rw [e.map_one] at ht
    have he := congrArg Units.val (eq_mul_inv_iff_mul_eq.mp ht.symm)
    simpa [Commute, SemiconjBy, transvection_coe, Matrix.add_mul, Matrix.mul_add] using he
  refine ⟨ProjGenLinGroup.mk_eq_one.mpr hg, ?_⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  ext b
  have he := hconj hij b
  rw [← Subgroup.mem_center_iff.mp hg (toGL (transvection hij (e b))),
    mul_inv_cancel_right] at he
  simpa [transvection_coe, hij] using congrArg (fun a : GL ι F ↦ a.val i j) he

end Camina
