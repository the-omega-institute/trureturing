/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Cyclic gradings and Kummer coordinates from a group algebra coaction. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuTorsorCoordinate
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Cyclic gradings from coactions

The group-like basis makes the coefficients of a cyclic group algebra
coaction the homogeneous projections. This supplies the grading for the
algebraic Kummer coordinate theorem.
-/

set_option autoImplicit false

noncomputable section

open scoped DirectSum TensorProduct
open Bialgebra Polynomial

namespace D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading

open Q43MuTorsorCoordinate (coefficient gradingCoaction gradingCoaction_apply)

universe u

variable {K T : Type u} [Field K] [CommRing T] [Algebra K T] {n : ℕ}

local notation "H" => AddMonoidAlgebra K (ZMod n)
local notation "e[" i "]" => (AddMonoidAlgebra.single (i : ZMod n) (1 : K))

/-- The right coaction identities for the standard bialgebra of the cyclic group. -/
structure IsCoaction (rho : T →ₐ[K] T ⊗[K] H) : Prop where
  counit :
    ((Algebra.TensorProduct.rid K K T).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K T) (counitAlgHom K H))).comp rho = AlgHom.id K T
  coassoc :
    ((Algebra.TensorProduct.assoc K K K T H H).toAlgHom.comp
      (Algebra.TensorProduct.map rho (AlgHom.id K H))).comp rho =
    (Algebra.TensorProduct.map (AlgHom.id K T) (comulAlgHom K H)).comp rho

/-- The degree-`i` submodule is the equalizer with the (i)-th basis tensor. -/
def weightSpace (rho : T →ₐ[K] T ⊗[K] H) (i : ZMod n) : Submodule K T :=
  LinearMap.ker (rho.toLinearMap - (TensorProduct.mk K T H).flip (e[i]))

private theorem mem_weightSpace (rho : T →ₐ[K] T ⊗[K] H) {i : ZMod n} {x : T} :
    x ∈ weightSpace rho i ↔ rho x = x ⊗ₜ[K] e[i] := by
  simp [weightSpace, sub_eq_zero]

/-- The degree-zero submodule consists exactly of the coaction invariants. -/
theorem mem_weightSpace_zero (rho : T →ₐ[K] T ⊗[K] H) {x : T} :
    x ∈ weightSpace rho 0 ↔ rho x = x ⊗ₜ[K] (1 : H) := by
  rw [mem_weightSpace, ← AddMonoidAlgebra.one_def]

private theorem coefficient_tmul_basisElt {M : Type u} [CommRing M] [Algebra K M]
    (x : M) (i j : ZMod n) :
    coefficient (T := M) i (x ⊗ₜ[K] e[j]) = if j = i then x else 0 := by
  classical
  simp only [coefficient, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
    ← AddMonoidAlgebra.basis_apply, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp

variable [NeZero n]

private theorem sum_coefficients (z : T ⊗[K] H) :
    ∑ i : ZMod n, coefficient i z ⊗ₜ[K] e[i] = z := by
  classical
  let b := AddMonoidAlgebra.basis (ZMod n) K
  let e := TensorProduct.equivFinsuppOfBasisRight (M := T) b
  conv_rhs => rw [← e.symm_apply_apply z]
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
  rfl

private theorem counit_sum (rho : T →ₐ[K] T ⊗[K] H) (hCoact : IsCoaction rho) (x : T) :
    ∑ i : ZMod n, coefficient i (rho x) = x := by
  let f := (Algebra.TensorProduct.rid K K T).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K T) (counitAlgHom K H))
  have h := DFunLike.congr_fun hCoact.counit x
  change f (rho x) = x at h
  rw [← sum_coefficients (rho x), map_sum] at h
  simpa [f, Bialgebra.counitAlgHom_apply] using h

private theorem coefficient_mem_weightSpace (rho : T →ₐ[K] T ⊗[K] H)
    (hCoact : IsCoaction rho) (x : T) (j : ZMod n) :
    coefficient j (rho x) ∈ weightSpace rho j := by
  classical
  rw [mem_weightSpace]
  let f := Algebra.TensorProduct.map rho (AlgHom.id K H)
  let g := (Algebra.TensorProduct.assoc K K K T H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K T) (comulAlgHom K H))
  have h : f (rho x) = g (rho x) := by
    have h := DFunLike.congr_fun hCoact.coassoc x
    apply (Algebra.TensorProduct.assoc K K K T H H).injective
    simpa [f, g] using h
  have hg (a : T) (i : ZMod n) :
      g (a ⊗ₜ[K] e[i]) = (a ⊗ₜ[K] e[i]) ⊗ₜ[K] e[i] := by
    simp [g, Bialgebra.comulAlgHom_apply,
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K) i).comul_eq_tmul_self]
  rw [← sum_coefficients (rho x), map_sum, map_sum] at h
  have h := congrArg (coefficient (T := T ⊗[K] H) j) h
  simp only [map_sum, f, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hg,
    coefficient_tmul_basisElt, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

private def decompose (rho : T →ₐ[K] T ⊗[K] H) (hCoact : IsCoaction rho) :
    T →ₗ[K] ⨁ i, weightSpace rho i :=
  (DirectSum.linearEquivFunOnFintype K (ZMod n) (fun i => weightSpace rho i)).symm.toLinearMap.comp
    (LinearMap.pi fun i =>
      ((coefficient i).comp rho.toLinearMap).codRestrict (weightSpace rho i)
        (fun x => coefficient_mem_weightSpace rho hCoact x i))

private theorem decompose_apply (rho : T →ₐ[K] T ⊗[K] H) (hCoact : IsCoaction rho)
    (x : T) (i : ZMod n) : (decompose rho hCoact x i : T) = coefficient i (rho x) :=
  rfl

@[instance_reducible]
private def decomposition (rho : T →ₐ[K] T ⊗[K] H) (hCoact : IsCoaction rho) : DirectSum.Decomposition (weightSpace rho) :=
  DirectSum.Decomposition.ofLinearMap (weightSpace rho) (decompose rho hCoact)
    (by
      ext x : 1
      change DirectSum.coeLinearMap (weightSpace rho) (decompose rho hCoact x) = x
      rw [← DirectSum.sum_univ_of (decompose rho hCoact x), map_sum]
      simpa only [DirectSum.coeLinearMap_of, decompose_apply] using counit_sum rho hCoact x)
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro y
      change decompose rho hCoact (DirectSum.coeLinearMap (weightSpace rho)
        (DirectSum.lof K _ _ i y)) = DirectSum.lof K _ _ i y
      rw [DirectSum.coeLinearMap_lof]
      apply DFinsupp.ext
      intro j
      apply Subtype.ext
      rw [decompose_apply]
      rw [(mem_weightSpace rho).mp y.property, coefficient_tmul_basisElt, DirectSum.lof_eq_of]
      by_cases h : i = j
      · subst j
        rw [if_pos rfl, DirectSum.of_eq_same]
      · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
        rfl)

/-- The coaction gives an internal cyclic grading, with multiplication adding degrees. -/
@[instance_reducible]
def grading (rho : T →ₐ[K] T ⊗[K] H) (hCoact : IsCoaction rho) :
    GradedAlgebra (weightSpace rho) where
  toDecomposition := decomposition rho hCoact
  one_mem := (mem_weightSpace rho).mpr <| by
    rw [map_one, ← AddMonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
  mul_mem {i j x y} hx hy := (mem_weightSpace rho).mpr <| by
    rw [map_mul, (mem_weightSpace rho).mp hx, (mem_weightSpace rho).mp hy,
      Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one]

/-- Recovering the coaction from the constructed grading gives the original algebra map. -/
theorem gradingCoaction_eq (rho : T →ₐ[K] T ⊗[K] H) (hCoact : IsCoaction rho) :
    let := grading rho hCoact
    gradingCoaction (weightSpace rho) = rho := by
  let := grading rho hCoact
  apply AlgHom.toLinearMap_injective
  apply DirectSum.decompose_lhom_ext (weightSpace rho)
  intro i
  ext x : 1
  exact (gradingCoaction_apply _ i x).trans ((mem_weightSpace rho).mp x.property).symm

/-- The canonical map of the coaction, sending (a ⊗ b) to ((a ⊗ 1) rho(b)). -/
def canonicalMap (rho : T →ₐ[K] T ⊗[K] H) : T ⊗[K] T →ₐ[K] T ⊗[K] H :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft rho (fun _ _ => Commute.all _ _)

/-- Injectivity of the canonical map identifies invariant elements with scalars. -/
theorem scalar_of_invariant [Nontrivial T] (rho : T →ₐ[K] T ⊗[K] H)
    (hinj : Function.Injective (canonicalMap rho)) (x : T)
    (hx : rho x = x ⊗ₜ[K] (1 : H)) : ∃ c : K, algebraMap K T c = x := by
  have htensor : x ⊗ₜ[K] (1 : T) = (1 : T) ⊗ₜ[K] x := by
    apply hinj
    simp [canonicalMap, Algebra.TensorProduct.lift_tmul, hx]
  exact (Algebra.IsEffective.of_faithfullyFlat K T x).mp (by simp [htensor])

/-- A scalar invariant ring and a preimage of the degree-one basis tensor give a Kummer
coordinate and identify all the original weight spaces. -/
theorem exists_kummer_coordinate (rho : T →ₐ[K] T ⊗[K] H) [Nontrivial T] (hCoact : IsCoaction rho)
    (hscalar : ∀ x : T, rho x = x ⊗ₜ[K] (1 : H) → ∃ c : K, algebraMap K T c = x)
    (hcan : ∃ z, canonicalMap rho z = (1 : T) ⊗ₜ[K] e[1]) :
    ∃ (s : Kˣ) (v : Tˣ) (e : AdjoinRoot (X ^ n - C (s : K)) ≃ₐ[K] T),
      (v : T) ∈ weightSpace rho 1 ∧ (v : T) ^ n = algebraMap K T (s : K) ∧
      e (AdjoinRoot.root _) = (v : T) ∧
      ∀ i, weightSpace rho i = (Submodule.span K
        ({AdjoinRoot.root (X ^ n - C (s : K)) ^ i.val} : Set _)).map e.toLinearMap := by
  let := grading rho hCoact
  apply Q43MuTorsorCoordinate.exists_kummer_coordinate (weightSpace rho)
    (fun x hx => hscalar x ((mem_weightSpace_zero rho).mp hx))
  simpa only [Q43MuTorsorCoordinate.canonicalMap, gradingCoaction_eq rho hCoact, canonicalMap]
    using hcan

end D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
