/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaPSLSimplicity
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaPSLSimplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transvections and simplicity in projective dimension at least three. -/
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.GroupTheory.IsPerfect
import Mathlib.Tactic.Group

/-! Transvections and simplicity in projective dimension at least three. -/

set_option autoImplicit false

namespace Camina

open Matrix Matrix.SpecialLinearGroup MulAction
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise commutatorElement

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- A two-coordinate determinant-one diagonal is a product of six transvections. -/
private theorem diag2n_decompose {i j : ι} (hij : i ≠ j) {a : F} (ha : a ≠ 0) :
    diag2n hij a ha = transvection hij a *
      transvection hij.symm (-a⁻¹) * transvection hij a *
      transvection hij (-1) * transvection hij.symm 1 * transvection hij (-1) := by
  apply Subtype.ext
  simp only [coe_mul, diag2n_coe, transvection_coe]
  simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    mul_inv_cancel₀ ha, inv_mul_cancel₀ ha, mul_neg, neg_mul, neg_neg, add_zero]
  ext k l
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    by_cases hli : l = i <;> by_cases hlj : l = j <;>
    simp_all [Matrix.single, Matrix.one_apply, Matrix.diagonal_apply, Matrix.add_apply, Ne.symm]

/-- Elementary transvections generate the special linear group. -/
private theorem sl_transvection_induction [Nontrivial ι] (P : SpecialLinearGroup ι F → Prop)
    (hT : ∀ (i j : ι) (hij : i ≠ j) (a : F), P (transvection hij a))
    (hM : ∀ A B, P A → P B → P (A * B)) (A : SpecialLinearGroup ι F) : P A := by
  refine diagonal_transvection_induction' P A (fun i j hij a ha ↦ ?_) hT hM
  rw [diag2n_decompose hij ha]
  exact hM _ _ (hM _ _ (hM _ _ (hM _ _ (hM _ _ (hT i j hij a)
    (hT j i hij.symm (-a⁻¹))) (hT i j hij a)) (hT i j hij (-1)))
    (hT j i hij.symm 1)) (hT i j hij (-1))

/-- The elementary commutator identity on three distinct coordinates. -/
private theorem transvection_commutator {i j k : ι}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : F) :
    ⁅transvection hik a, transvection hkj b⁆ = transvection hij (a * b) := by
  let A := transvection hik a
  let B := transvection hkj b
  let C := transvection hij (a * b)
  change A * B * A⁻¹ * B⁻¹ = C
  have h : A * B = C * (B * A) := by
    apply Subtype.ext
    simp [A, B, C, coe_mul, transvection_coe, Matrix.add_mul, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
      hkj.symm, hij.symm]
    abel
  calc
    A * B * A⁻¹ * B⁻¹ = (A * B) * (B * A)⁻¹ := by group
    _ = C := by rw [h, mul_inv_cancel_right]

/-- In dimension at least three every elementary generator is a commutator. -/
private theorem sl_commutator_eq_top (hι : 3 ≤ Fintype.card ι) :
    commutator (SpecialLinearGroup ι F) = ⊤ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine top_unique fun A _ ↦ sl_transvection_induction (· ∈ commutator _) ?_ (fun _ _ ↦ mul_mem) A
  intro i j hij a
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset ι)) (t := Finset.univ)
    (by simpa [hij] using (show 2 < Fintype.card ι by omega))
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  have h := Subgroup.commutator_mem_commutator
    (Subgroup.mem_top (transvection hk'.1.symm a))
    (Subgroup.mem_top (transvection hk'.2 (1 : F)))
  simpa [commutator_def, transvection_commutator hk'.1.symm hk'.2 hij] using h

/-- The Iwasawa subgroups attached to the projective lines generate PSL. -/
private noncomputable def pslIwasawa [Nontrivial ι] :
    IwasawaStructure (ProjectiveSpecialLinearGroup ι F) (ℙ F (ι → F)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (lineStab p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
    rw [ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule, lineStab_smul, PSL.iwasawaT_map_conj]
  is_generator := by
    rw [show iSup (PSL.iwasawaT (F := F) (ι := ι)) =
        (⨆ p : ℙ F (ι → F), lineStab p.submodule).map (QuotientGroup.mk' _) by
      rw [Subgroup.map_iSup]]
    have hgen : (⨆ p : ℙ F (ι → F), lineStab p.submodule) = ⊤ := by
      refine top_unique fun A _ ↦
        sl_transvection_induction (· ∈ (⨆ p : ℙ F (ι → F), lineStab p.submodule))
          ?_ (fun _ _ ↦ mul_mem) A
      intro i j hij a
      have hv : (Pi.single i (1 : F) : ι → F) ≠ 0 := by
        simp
      let p : ℙ F (ι → F) := Projectivization.mk F (Pi.single i (1 : F)) hv
      exact le_iSup (fun p : ℙ F (ι → F) ↦ lineStab p.submodule) p
        (by simpa [p] using SL2Gen.transvection_mem_lineStab hij a)
    rw [hgen]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

/-- PSL over a field is perfect in dimension at least three. -/
theorem psl_commutator_eq_top (hι : 3 ≤ Fintype.card ι) :
    commutator (ProjectiveSpecialLinearGroup ι F) = ⊤ := by
  have : Group.IsPerfect (SpecialLinearGroup ι F) := ⟨sl_commutator_eq_top hι⟩
  exact (inferInstance : Group.IsPerfect (ProjectiveSpecialLinearGroup ι F)).commutator_eq_top

/-- PSL over a field is simple in dimension at least three, by its faithful primitive
action on projective points. -/
theorem psl_simple (hι : 3 ≤ Fintype.card ι) :
    IsSimpleGroup (ProjectiveSpecialLinearGroup ι F) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact IwasawaStructure.isSimpleGroup (psl_commutator_eq_top hι) pslIwasawa inferInstance

end Camina
