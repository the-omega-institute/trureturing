/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/Q43MuCoactionGrading
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Cyclic gradings and Kummer coordinates from a group algebra coaction. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuTorsorCoordinate
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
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
private def decomposition (rho : T →ₐ[K] T ⊗[K] H) (hCoact : IsCoaction rho) :
    DirectSum.Decomposition (weightSpace rho) :=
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
        rw [ite_eq_left rfl, DirectSum.of_eq_same]
      · rw [ite_eq_right h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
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

omit [NeZero n] in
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


section Affine

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

variable (K)

private abbrev coordinate (R : Type u) [CommRing R] [Algebra K R] :=
  op (CommAlgCat.of K R)

/-- The affine scheme over `Spec K` of a commutative `K`-algebra. -/
abbrev affine (R : Type u) [CommRing R] [Algebra K R] :=
  (algSpec (CommRingCat.of K)).obj (coordinate K R)

variable {K}

private abbrev opHom {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) : coordinate K S ⟶ coordinate K R :=
  (CommAlgCat.ofHom f).op

private abbrev affineMap {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) : affine K S ⟶ affine K R :=
  (algSpec (CommRingCat.of K)).map (opHom f)

private abbrev compare (R S : Type u) [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] :
    affine K (R ⊗[K] S) ⟶ affine K R ⊗ affine K S :=
  prodComparison (algSpec (CommRingCat.of K)) (coordinate K R) (coordinate K S)

private theorem compare_isIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] : IsIso (compare (K := K) R S) := by
  let : Limits.PreservesLimitsOfSize.{0, 0} (algSpec (CommRingCat.of K)) :=
    preservesLimitsOfSize_algSpec
  exact isIso_prodComparison_of_preservesLimit_pair _ (coordinate K R) (coordinate K S)

private abbrev unitMap :
    T ⊗[K] H →ₐ[K] T :=
  (Algebra.TensorProduct.rid K K T).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K T) (counitAlgHom K H))

private abbrev multiplicationMap :
    T ⊗[K] H →ₐ[K] T ⊗[K] (H ⊗[K] H) :=
  Algebra.TensorProduct.map (AlgHom.id K T) (comulAlgHom K H)

/-- The right action on an affine scheme, written using the tensor presentations of
the products over `Spec K`. The group operations are those of the group-like Hopf basis. -/
structure IsAffineRightAction
    (act : affine K T ⊗ affine K H ⟶ affine K T) : Prop where
  unit :
    affineMap (unitMap (K := K) (T := T) (n := n)) ≫ compare T H ≫ act = 𝟙 _
  assoc :
    affineMap (Algebra.TensorProduct.assoc K K K T H H).toAlgHom ≫
      compare (T ⊗[K] H) H ≫ ((compare T H ≫ act) ⊗ₘ 𝟙 (affine K H)) ≫ act =
    affineMap (multiplicationMap (K := K) (T := T) (n := n)) ≫ compare T H ≫ act

/-- Pull the action back to the affine coordinate rings through the product isomorphism. -/
def actionPullback (act : affine K T ⊗ affine K H ⟶ affine K T) :
    T →ₐ[K] T ⊗[K] H :=
  (algSpec.fullyFaithful.preimage (compare T H ≫ act)).unop.hom

omit [NeZero n] in
private theorem affineMap_actionPullback (act : affine K T ⊗ affine K H ⟶ affine K T) :
    affineMap (actionPullback act) = compare T H ≫ act := by
  exact algSpec.fullyFaithful.map_preimage _

private theorem affineMap_injective {R S : Type u}
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] :
    Function.Injective (affineMap (K := K) (R := R) (S := S)) := by
  intro f g h
  have h' := (algSpec.fullyFaithful (R := CommRingCat.of K)).map_injective h
  exact congrArg (fun q : coordinate K S ⟶ coordinate K R => q.unop.hom) h'

omit [NeZero n] in
private theorem actionPullback_isCoaction (act : affine K T ⊗ affine K H ⟶ affine K T)
    (hact : IsAffineRightAction act) : IsCoaction (actionPullback act) := by
  have hprod :
      affineMap (Algebra.TensorProduct.map (actionPullback act) (AlgHom.id K H)) ≫ compare T H =
        compare (T ⊗[K] H) H ≫ ((compare T H ≫ act) ⊗ₘ 𝟙 (affine K H)) := by
    have h := prodComparison_natural (algSpec (CommRingCat.of K)) (opHom (actionPullback act))
      (𝟙 (coordinate K H))
    change affineMap (Algebra.TensorProduct.map (actionPullback act) (AlgHom.id K H)) ≫
      compare T H = compare (T ⊗[K] H) H ≫
        (affineMap (actionPullback act) ⊗ₘ
          (algSpec (CommRingCat.of K)).map (𝟙 (coordinate K H))) at h
    simpa only [affineMap_actionPullback, CategoryTheory.Functor.map_id] using h
  constructor
  · apply affineMap_injective
    change (algSpec (CommRingCat.of K)).map
      (opHom (unitMap (K := K) (T := T) (n := n)) ≫ opHom (actionPullback act)) =
      (algSpec (CommRingCat.of K)).map (𝟙 (coordinate K T))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    change affineMap (unitMap (K := K) (T := T) (n := n)) ≫ affineMap (actionPullback act) = 𝟙 _
    rw [affineMap_actionPullback]
    exact hact.unit
  · apply affineMap_injective
    change (algSpec (CommRingCat.of K)).map
      (opHom (Algebra.TensorProduct.assoc K K K T H H).toAlgHom ≫
        opHom (Algebra.TensorProduct.map (actionPullback act) (AlgHom.id K H)) ≫
        opHom (actionPullback act)) =
      (algSpec (CommRingCat.of K)).map (opHom (multiplicationMap (K := K) (T := T) (n := n)) ≫
        opHom (actionPullback act))
    simp only [CategoryTheory.Functor.map_comp]
    change affineMap (Algebra.TensorProduct.assoc K K K T H H).toAlgHom ≫
      affineMap (Algebra.TensorProduct.map (actionPullback act) (AlgHom.id K H)) ≫
      affineMap (actionPullback act) =
      affineMap (multiplicationMap (K := K) (T := T) (n := n)) ≫ affineMap (actionPullback act)
    rw [affineMap_actionPullback]
    rw [← Category.assoc (affineMap (Algebra.TensorProduct.map (actionPullback act)
      (AlgHom.id K H))), hprod]
    simpa only [Category.assoc] using hact.assoc

omit [NeZero n] in
private theorem actionPullback_canonical_bijective
    (act : affine K T ⊗ affine K H ⟶ affine K T)
    [IsIso (lift (fst (affine K T) (affine K H)) act)] :
    Function.Bijective (canonicalMap (actionPullback act)) := by
  let f := opHom (canonicalMap (actionPullback act))
  have hf : (algSpec (CommRingCat.of K)).map f ≫ compare T T =
      compare T H ≫ lift (fst (affine K T) (affine K H)) act := by
    change affineMap (canonicalMap (actionPullback act)) ≫ compare T T = _
    have hlift : f = lift (fst (coordinate K T) (coordinate K H))
        (opHom (actionPullback act)) := by
      apply Quiver.Hom.unop_inj
      apply CommAlgCat.hom_ext
      rfl
    change (algSpec (CommRingCat.of K)).map f ≫ compare T T = _
    rw [hlift]
    apply CartesianMonoidalCategory.hom_ext
    · simp [compare, ← CategoryTheory.Functor.map_comp]
    · simpa [compare, ← CategoryTheory.Functor.map_comp] using affineMap_actionPullback act
  have : IsIso (compare T H) :=
    compare_isIso (K := K) T H
  have : IsIso (compare T T) :=
    compare_isIso (K := K) T T
  have : IsIso ((algSpec (CommRingCat.of K)).map f ≫ compare T T) := by rw [hf]; infer_instance
  have : IsIso ((algSpec (CommRingCat.of K)).map f) :=
    IsIso.of_isIso_comp_right _ (compare T T)
  let : (algSpec (CommRingCat.of K)).ReflectsIsomorphisms :=
    algSpec.fullyFaithful.reflectsIsomorphisms
  have : IsIso f := isIso_of_reflects_iso f (algSpec (CommRingCat.of K))
  exact (CommAlgCat.algEquivOfIso (asIso f).unop).bijective

/-- An affine fppf torsor in the cyclic group algebra presentation has Kummer coordinates.
The weight spaces come from the pullback of the action. -/
theorem exists_kummer_coordinate_of_affine_torsor
    (act : affine K T ⊗ affine K H ⟶ affine K T) (hact : IsAffineRightAction act)
    (hcover : CategoryTheory.Presieve.singleton (affine K T).hom ∈
      Scheme.fppfPrecoverage (Spec (CommRingCat.of K)))
    [IsIso (lift (fst (affine K T) (affine K H)) act)] :
    ∃ (s : Kˣ) (v : Tˣ) (e : AdjoinRoot (X ^ n - C (s : K)) ≃ₐ[K] T),
      (v : T) ∈ weightSpace (actionPullback act) 1 ∧
      (v : T) ^ n = algebraMap K T (s : K) ∧ e (AdjoinRoot.root _) = (v : T) ∧
      ∀ i, weightSpace (actionPullback act) i = (Submodule.span K
        ({AdjoinRoot.root (X ^ n - C (s : K)) ^ i.val} : Set _)).map e.toLinearMap := by
  have hsurj := ((Scheme.singleton_mem_precoverage_iff
    (P := @Flat ⊓ @LocallyOfFinitePresentation) (affine K T).hom).mp hcover).1
  obtain ⟨x, _⟩ := hsurj (Classical.choice (inferInstance : Nonempty (PrimeSpectrum K)))
  have : Nontrivial T := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
  have hcan := actionPullback_canonical_bijective act
  exact exists_kummer_coordinate _ (actionPullback_isCoaction act hact)
    (scalar_of_invariant _ hcan.injective) (hcan.surjective _)

end Affine

end D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
