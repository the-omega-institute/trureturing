/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Kummer coordinates from the canonical map of a cyclically graded algebra. -/

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Kummer coordinates from a cyclic grading

Over a field, a cyclically graded commutative algebra with only scalars in
degree zero has Kummer coordinates when the canonical map hits one tensored
with the degree-one basis element.
-/

set_option autoImplicit false

noncomputable section

open scoped DirectSum TensorProduct
open Polynomial

namespace D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuTorsorCoordinate

variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
variable {n : ℕ} (A : ZMod n → Submodule K T) [GradedAlgebra A]

/-- On a homogeneous element of degree i, this maps b to b tensor the i-th basis element. -/
private def gradingCoaction : T →ₐ[K] T ⊗[K] AddMonoidAlgebra K (ZMod n) :=
  let piece (i : ZMod n) : A i →ₗ[K] T ⊗[K] AddMonoidAlgebra K (ZMod n) :=
    (TensorProduct.mk K T _).flip (AddMonoidAlgebra.single i 1) ∘ₗ (A i).subtype
  (DirectSum.toAlgebra K (fun i => A i) piece
    (by
      change (1 : T) ⊗ₜ[K] AddMonoidAlgebra.single 0 1 = _
      rw [← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def])
    (fun {i j} a b => by
      change ((a : T) * (b : T)) ⊗ₜ[K] AddMonoidAlgebra.single (i + j) 1 =
        ((a : T) ⊗ₜ[K] AddMonoidAlgebra.single i 1) *
          ((b : T) ⊗ₜ[K] AddMonoidAlgebra.single j 1)
      rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one])).comp
    (DirectSum.decomposeAlgEquiv A).toAlgHom

private theorem gradingCoaction_apply (i : ZMod n) (b : A i) :
    gradingCoaction A b = (b : T) ⊗ₜ[K] AddMonoidAlgebra.single i 1 := by
  dsimp only [gradingCoaction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    DirectSum.decomposeAlgEquiv_apply]
  rw [DirectSum.decompose_coe, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (A := fun j => ↥(A j)) _ _ _ i b

/-- The canonical map of the grading coaction on the cyclic group algebra. -/
def canonicalMap : T ⊗[K] T →ₐ[K] T ⊗[K] AddMonoidAlgebra K (ZMod n) :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (gradingCoaction A)
    (fun _ _ => Commute.all _ _)

private def coefficient (i : ZMod n) : T ⊗[K] AddMonoidAlgebra K (ZMod n) →ₗ[K] T :=
  (Finsupp.lapply i).comp
    (TensorProduct.equivFinsuppOfBasisRight (AddMonoidAlgebra.basis (ZMod n) K)).toLinearMap

/-- The degree-`i` coefficient of the canonical map, in the group algebra basis. -/
def canonicalComponent (i : ZMod n) : T ⊗[K] T →ₗ[K] T :=
  (coefficient i).comp (canonicalMap A).toLinearMap

private theorem canonicalComponent_apply (i : ZMod n) (z : T ⊗[K] T) :
    canonicalComponent A i z =
      (LinearMap.mul' K T) (((GradedAlgebra.proj A i).lTensor T) z) := by
  classical
  change ((coefficient i).comp (canonicalMap A).toLinearMap) z =
    ((LinearMap.mul' K T).comp ((GradedAlgebra.proj A i).lTensor T)) z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, canonicalMap, Algebra.TensorProduct.lift_tmul]
    let left := Algebra.TensorProduct.includeLeft (R := K) (A := T)
      (B := AddMonoidAlgebra K (ZMod n)) (S := K) a
    have hlinear :
        (coefficient i).comp ((LinearMap.mul K _ left).comp (gradingCoaction A).toLinearMap) =
          (LinearMap.mul K T a).comp (GradedAlgebra.proj A i) := by
      apply DirectSum.decompose_lhom_ext A
      intro j
      ext x : 1
      change coefficient i (left * gradingCoaction A x) = a * GradedAlgebra.proj A i x
      rw [gradingCoaction_apply]
      change coefficient i ((a ⊗ₜ[K] (1 : AddMonoidAlgebra K (ZMod n))) *
        ((x : T) ⊗ₜ[K] AddMonoidAlgebra.single j 1)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [coefficient, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.lapply_apply, ← AddMonoidAlgebra.basis_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, GradedAlgebra.proj_apply]
      by_cases hij : j = i
      · subst j
        rw [DirectSum.decompose_of_mem_same A x.property, ite_eq_left rfl, one_smul]
      · rw [DirectSum.decompose_of_mem_ne A x.property hij, ite_eq_right hij, zero_smul, mul_zero]
    exact DFunLike.congr_fun hlinear b

variable [Nontrivial T]

private theorem exists_homogeneous_unit
    (hzero : ∀ x ∈ A 0, ∃ c : K, algebraMap K T c = x)
    (hcan : ∃ z, canonicalComponent A 1 z = 1) :
    ∃ u : Tˣ, (u : T) ∈ A 1 := by
  classical
  by_contra hunit
  have hmul (a b : T) : GradedAlgebra.proj A 0 (a * GradedAlgebra.proj A 1 b) = 0 := by
    let y : T := GradedAlgebra.proj A 1 b
    have hy : y ∈ A 1 := (DirectSum.decompose A b 1).property
    have hproject : GradedAlgebra.proj A 0 (a * y) = GradedAlgebra.proj A (-1) a * y := by
      have h := DirectSum.coe_decompose_mul_add_of_right_mem A (i := (-1 : ZMod n)) hy (a := a)
      rw [neg_add_cancel] at h
      simpa only [GradedAlgebra.proj_apply] using h
    rw [hproject]
    have hmem : GradedAlgebra.proj A (-1) a * y ∈ A 0 := by
      simpa only [neg_add_cancel, GradedAlgebra.proj_apply] using
        SetLike.mul_mem_graded (DirectSum.decompose A a (-1)).property hy
    obtain ⟨c, hc⟩ := hzero _ hmem
    by_contra hnonzero
    have hcne : c ≠ 0 := fun h => hnonzero (by simpa [h] using hc.symm)
    have hp : IsUnit (GradedAlgebra.proj A (-1) a * y) :=
      hc ▸ (isUnit_iff_ne_zero.mpr hcne).map (algebraMap K T)
    exact hunit ⟨((Commute.all _ _).isUnit_mul_iff.mp hp).2.unit, by simpa using hy⟩
  have hvanishes (z : T ⊗[K] T) :
      ((GradedAlgebra.proj A 0).comp (canonicalComponent A 1)) z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simpa only [LinearMap.comp_apply, canonicalComponent_apply, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply] using hmul a b
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  obtain ⟨z, hz⟩ := hcan
  have hvanish : GradedAlgebra.proj A 0 (canonicalComponent A 1 z) = 0 := hvanishes z
  rw [hz, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same A (SetLike.one_mem_graded A)] at hvanish
  exact one_ne_zero hvanish

omit [Nontrivial T] in
private theorem homogeneous_powers (u : Tˣ) (hu : (u : T) ∈ A 1) (j : ℕ) :
    (u : T) ^ j ∈ A (j : ZMod n) := by
  simpa only [nsmul_one] using SetLike.pow_mem_graded j hu

variable [NeZero n]

omit [Nontrivial T] in
private theorem homogeneous_line
    (hzero : ∀ x ∈ A 0, ∃ c : K, algebraMap K T c = x)
    (u : Tˣ) (hu : (u : T) ∈ A 1) (i : ZMod n) :
    A i = Submodule.span K ({(u : T) ^ i.val} : Set T) := by
  have hp : (u : T) ^ i.val ∈ A i := by
    simpa only [ZMod.natCast_zmod_val] using homogeneous_powers A u hu i.val
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))
  let v : Tˣ := u ^ i.val
  have hv : (v : T) ∈ A i := by simpa [v] using hp
  have hproj :
      (1 : T) = GradedAlgebra.proj A (-i) (↑v⁻¹ : T) * (v : T) := by
    have he := DirectSum.coe_decompose_mul_add_of_right_mem A (i := -i) hv (a := (↑v⁻¹ : T))
    rw [neg_add_cancel] at he
    simpa only [Units.inv_mul, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same A (SetLike.one_mem_graded A)] using he
  have hinv : (↑v⁻¹ : T) = GradedAlgebra.proj A (-i) (↑v⁻¹ : T) :=
    v.isUnit.mul_right_cancel (v.inv_mul.trans hproj)
  have hratio : x * (↑v⁻¹ : T) ∈ A 0 := by
    rw [hinv]
    simpa only [add_neg_cancel, GradedAlgebra.proj_apply] using
      SetLike.mul_mem_graded hx (DirectSum.decompose A (↑v⁻¹ : T) (-i)).property
  obtain ⟨c, hc⟩ := hzero _ hratio
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c, ?_⟩
  change c • (v : T) = x
  rw [Algebra.smul_def, hc, mul_assoc, Units.inv_mul, mul_one]

/-- A preimage of the degree-one basis tensor forces a Kummer presentation
in which degree `i` is the line of the `i.val`-th power of the root. -/
theorem exists_kummer_coordinate
    (hzero : ∀ x ∈ A 0, ∃ c : K, algebraMap K T c = x)
    (hcan : ∃ z, canonicalMap A z =
      (1 : T) ⊗ₜ[K] AddMonoidAlgebra.single (1 : ZMod n) 1) :
    ∃ (s : Kˣ) (u : Tˣ)
      (e : AdjoinRoot (X ^ n - C (s : K)) ≃ₐ[K] T),
      (u : T) ∈ A 1 ∧ (u : T) ^ n = algebraMap K T (s : K) ∧
      e (AdjoinRoot.root _) = (u : T) ∧
      ∀ i, A i = (Submodule.span K
        ({AdjoinRoot.root (X ^ n - C (s : K)) ^ i.val} : Set _)).map e.toLinearMap := by
  classical
  obtain ⟨z, hz⟩ := hcan
  have hcomponent : canonicalComponent A 1 z = 1 := by
    change coefficient (1 : ZMod n) (canonicalMap A z) = 1
    rw [hz]
    simp only [coefficient, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      ← AddMonoidAlgebra.basis_apply, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
  obtain ⟨u, hu⟩ := exists_homogeneous_unit A hzero ⟨z, hcomponent⟩
  have hn : (u : T) ^ n ∈ A 0 := by
    simpa only [ZMod.natCast_self] using homogeneous_powers A u hu n
  obtain ⟨c, hc⟩ := hzero _ hn
  have hcne : c ≠ 0 := fun h =>
    (u.isUnit.pow n).ne_zero (by simpa [h] using hc.symm)
  let s : Kˣ := Units.mk0 c hcne
  let p : K[X] := X ^ n - C (s : K)
  have hpmonic : p.Monic := monic_X_pow_sub_C _ (NeZero.ne n)
  have hpdeg : p.natDegree = n := natDegree_X_pow_sub_C
  have hr : p.eval₂ (algebraMap K T) (u : T) = 0 := by
    simp [p, s, hc]
  let f : AdjoinRoot p →ₐ[K] T := AdjoinRoot.liftAlgHom p (Algebra.ofId K T) u hr
  have hfroot : f (AdjoinRoot.root p) = (u : T) := AdjoinRoot.liftAlgHom_root _ _ _ _
  let rootBasis : Module.Basis (Fin p.natDegree) K (AdjoinRoot p) :=
    (AdjoinRoot.powerBasis' hpmonic).basis
  have hfb (j : Fin p.natDegree) : f (rootBasis j) = (u : T) ^ (j : ℕ) := by
    have hb : rootBasis j = AdjoinRoot.root p ^ j.val :=
      (AdjoinRoot.powerBasis' hpmonic).basis_eq_pow j
    rw [hb, map_pow]
    exact congrArg (· ^ j.val) hfroot
  have hindex (j k : Fin p.natDegree) (h : (j.val : ZMod n) = k.val) : j = k := by
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt (hpdeg ▸ j.isLt)).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (hpdeg ▸ k.isLt)))
  have hli : LinearIndependent K (fun j => f (rootBasis j)) := by
    rw [Fintype.linearIndependent_iff]
    intro weights hsum j
    have hproj := congrArg (GradedAlgebra.proj A (j.val : ZMod n)) hsum
    simp only [map_sum, map_smul, map_zero, hfb] at hproj
    rw [Finset.sum_eq_single j] at hproj
    · rw [GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same A (homogeneous_powers A u hu j.val)] at hproj
      exact (smul_eq_zero.mp hproj).resolve_right (u.isUnit.pow _).ne_zero
    · intro k _ hkj
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne A
        (homogeneous_powers A u hu k.val) (fun h => hkj (hindex k j h)), smul_zero]
    · simp
  have hsurj : Function.Surjective f := by
    rw [← AlgHom.range_eq_top, eq_top_iff]
    intro x _
    rw [← DirectSum.sum_support_decompose A x]
    apply Subalgebra.sum_mem
    intro i _
    have hpow : (u : T) ^ i.val ∈ f.range := by
      refine ⟨AdjoinRoot.root p ^ i.val, ?_⟩
      change f (AdjoinRoot.root p ^ i.val) = _
      rw [map_pow]
      exact congrArg (· ^ i.val) hfroot
    have hline := (DirectSum.decompose A x i).property
    have hspan : Submodule.span K ({(u : T) ^ i.val} : Set T) ≤ f.range.toSubmodule :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpow)
    exact hspan ((homogeneous_line A hzero u hu i).le hline)
  have hfconstr : f.toLinearMap = rootBasis.constr K (fun j => f (rootBasis j)) :=
    rootBasis.ext fun j => by simp
  have hinj : Function.Injective f := by
    change Function.Injective f.toLinearMap
    rw [hfconstr]
    exact rootBasis.injective_constr_of_linearIndependent hli
  let e : AdjoinRoot p ≃ₐ[K] T := AlgEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨s, u, e, hu, hc.symm, hfroot, fun i => ?_⟩
  rw [homogeneous_line A hzero u hu i, Submodule.map_span, Set.image_singleton]
  simp only [AlgEquiv.toLinearMap_apply, map_pow]
  change Submodule.span K ({(u : T) ^ i.val} : Set T) =
    Submodule.span K ({(f (AdjoinRoot.root p)) ^ i.val} : Set T)
  rw [hfroot]

end D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuTorsorCoordinate
