/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.claim
   digest: The tensor product of hereditary evolution algebras can fail to be hereditary. -/

/-
admission_basis: open-problem-resolution (#35398, Refuted by result)
escape_witness: none for every declaration below

Direct frozen dependencies (GID and declaration statement_id):
  Hereditary = D5/S3/QuadraticForms/EvolutionAlgebras/DirectSumHeredityRefutation.Hereditary
    sha256:68370288b9162834ea70e856535c91f47458770d6628e919efa2e399627ef6bc
  inheritedProduct =
    D5/S3/QuadraticForms/EvolutionAlgebras/DirectSumHeredityRefutation.inheritedProduct
    sha256:050557ca219b2ef3a11dae4350cf189a22adeeede8223595eef11dca1b1e3bd8
  IsEvolutionAlgebra =
    D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction.IsEvolutionAlgebra
    sha256:a405b0a97a285d91b9883661fe6a634975c919dac810b457c81496045475810d

Declaration | proof_shape | direct frozen dependencies | consumers
tensorProduct | bind-only | none | claim, tensorProduct_tmul, product
tensorProduct_tmul | bind-only | none | product_eq_dot
claim | bind-only | Hereditary, IsEvolutionAlgebra | result
F | bind-only | none | A, T, result
A | bind-only | none | T, ones, factorProduct, factorBasis
T | bind-only | none | tensorBasis, coords, w, product, parity, even
Index | bind-only | none | tensorBasis, coords, parity, leftCoordinates, rightCoordinates
ones | bind-only | none | factorProduct, factorProduct_basis, coords_w, w, product_eq_dot
factorProduct | bind-only | none | factorProduct_basis, factor_evolution, product, result
factorBasis | bind-only | none | factorProduct_basis, factor_hereditary, tensorBasis, product_eq_dot
factorProduct_basis | bind-only | none | factor_evolution, factor_hereditary, product_eq_dot
factor_evolution | bind-only | IsEvolutionAlgebra | factor_hereditary, result
factor_hereditary | bind-only | Hereditary, inheritedProduct, IsEvolutionAlgebra | result
tensorBasis | bind-only | none | coords, coords_basis, product_eq_dot
coords | bind-only | none | coords_w, coords_basis, product_eq_dot, parity, leftVector, rightVector
w | bind-only | none | coords_w, product_eq_dot, parity_w, even_product_nonzero
coords_w | bind-only | none | parity_w, even_product_nonzero
coords_basis | bind-only | none | product_eq_dot
product | bind-only | none | product_eq_dot, even_closed, evenProduct
product_eq_dot | bind-only | none | even_closed, even_square_zero, even_product_nonzero
parity | bind-only | none | parity_apply, even, parity_w, even_closed, even_square_zero
parity_apply | bind-only | none | parity_w, even_square_zero, leftVector, rightVector
even | bind-only | none | even_closed, evenProduct, leftVector, rightVector, result
parity_w | bind-only | none | even_closed
even_closed | bind-only | none | evenProduct, even_square_zero, even_product_nonzero, result
evenProduct | bind-only | inheritedProduct | even_square_zero, even_not_evolution
even_square_zero | bind-only | inheritedProduct | even_not_evolution
leftCoordinates | bind-only | none | leftVector, even_product_nonzero
rightCoordinates | bind-only | none | rightVector, even_product_nonzero
leftVector | bind-only | none | even_product_nonzero
rightVector | bind-only | none | even_product_nonzero
even_product_nonzero | bind-only | inheritedProduct | even_not_evolution
even_not_evolution | bind-only | inheritedProduct, IsEvolutionAlgebra | result
result | bind-only | Hereditary, inheritedProduct, IsEvolutionAlgebra | none

TensorProduct.map₂_apply_tmul gives the pure-tensor law. The factor's whole
space uses its coordinate natural basis and its proper subspaces have dimension
at most one. Tensor multiplication is the coordinate dot product times w.
Over ZMod 2, w has coordinate sum zero, so every product belongs to the even
subspace. The parity condition on x makes x² zero in that subspace. The two
specified even vectors have dot product one and product w, whose (0, 0)
coordinate is one. A natural basis would also make all off-diagonal products
zero. Applying Basis.ext twice would then force multiplication to vanish,
contradicting the nonzero product. The finite evaluations and basis-coordinate
identities serve as normalization in this specialization.
-/

import D5.S3.QuadraticForms.EvolutionAlgebras.DirectSumHeredityRefutation
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import OmegaBuild.Commands

/-! The tensor-product preservation clause of Question 12. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.TensorProductHeredityRefutation

open scoped TensorProduct
open Module
open DirectSumHeredityRefutation (Hereditary inheritedProduct)
open DerivationAnnihilatorObstruction (IsEvolutionAlgebra)

variable {K V W : Type} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Tensor multiplication induced by the two bilinear multiplications.
On pure tensors it sends `(x ⊗ₜ y, x' ⊗ₜ y')` to `μ x x' ⊗ₜ ν y y'`. -/
def tensorProduct (μ : V →ₗ[K] V →ₗ[K] V) (ν : W →ₗ[K] W →ₗ[K] W) :
    (V ⊗[K] W) →ₗ[K] (V ⊗[K] W) →ₗ[K] (V ⊗[K] W) :=
  TensorProduct.map₂ μ ν

private theorem tensorProduct_tmul (μ : V →ₗ[K] V →ₗ[K] V)
    (ν : W →ₗ[K] W →ₗ[K] W) (x x' : V) (y y' : W) :
    tensorProduct μ ν (x ⊗ₜ y) (x' ⊗ₜ y') = μ x x' ⊗ₜ ν y y' := by
  simp [tensorProduct]

/-- The affirmative tensor-product clause of Question 12, with all finite
dimensions represented by coordinate spaces. -/
def claim : Prop :=
  ∀ (K : Type) [Field K] (m n : ℕ)
    (μ : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (ν : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)),
    IsEvolutionAlgebra μ → IsEvolutionAlgebra ν →
      Hereditary μ → Hereditary ν → Hereditary (tensorProduct μ ν)

private abbrev F := ZMod 2
private abbrev A := Fin 2 → F
private abbrev T := A ⊗[F] A
private abbrev Index := Fin 2 × Fin 2

private def ones : A := fun _ => 1

private noncomputable def factorProduct : A →ₗ[F] A →ₗ[F] A :=
  (dotProductBilin F F).compr₂ ((LinearMap.id : F →ₗ[F] F).smulRight ones)

private noncomputable def factorBasis : Basis (Fin 2) F A := Pi.basisFun F (Fin 2)

private theorem factorProduct_basis (i j : Fin 2) :
    factorProduct (factorBasis i) (factorBasis j) = if i = j then ones else 0 := by
  change dotProduct (factorBasis i) (factorBasis j) • ones = _
  simp only [factorBasis, Pi.basisFun_apply, dotProduct_single_one]
  by_cases h : i = j <;> simp [Pi.single_apply, h]

private theorem factor_evolution : IsEvolutionAlgebra factorProduct := by
  refine ⟨?_, Fin 2, factorBasis, ?_⟩
  · intro x y
    change dotProduct x y • ones = dotProduct y x • ones
    rw [dotProduct_comm]
  · intro i j hij
    simp [factorProduct_basis, hij]

private theorem factor_hereditary : Hereditary factorProduct := by
  intro S closed
  constructor
  · intro x y
    apply Subtype.ext
    change S.subtype (inheritedProduct factorProduct S closed x y) =
      S.subtype (inheritedProduct factorProduct S closed y x)
    unfold inheritedProduct
    erw [LinearMap.codRestrict₂_apply, LinearMap.codRestrict₂_apply]
    exact factor_evolution.1 x.val y.val
  · by_cases hS : S = ⊤
    · subst S
      refine ⟨Fin 2, factorBasis.map Submodule.topEquiv.symm, ?_⟩
      intro i j hij
      apply Subtype.ext
      change (⊤ : Submodule F A).subtype
        (inheritedProduct factorProduct ⊤ closed
          (Submodule.topEquiv.symm (factorBasis i))
          (Submodule.topEquiv.symm (factorBasis j))) = 0
      unfold inheritedProduct
      erw [LinearMap.codRestrict₂_apply]
      exact (factorProduct_basis i j).trans (ite_eq_right hij)
    · have hdim := Submodule.finrank_lt hS
      rw [Module.finrank_pi, Fintype.card_fin] at hdim
      refine ⟨Fin (finrank F S), Module.finBasis F S, ?_⟩
      intro i j hij
      have heq : i = j := Fin.ext (by omega)
      exact (hij heq).elim

private noncomputable def tensorBasis : Basis Index F T := factorBasis.tensorProduct factorBasis
private noncomputable def coords : T ≃ₗ[F] (Index → F) := tensorBasis.equivFun
private def w : T := ones ⊗ₜ ones

private theorem coords_w (i : Index) : coords w i = 1 := by
  rcases i with ⟨i, j⟩
  simp [coords, tensorBasis, w, Basis.equivFun_apply, factorBasis, ones]

private theorem coords_basis (i : Index) : coords (tensorBasis i) = Pi.single i 1 := by
  ext j
  simp [coords, Basis.equivFun_self, Pi.single_apply, eq_comm]

private noncomputable def product : T →ₗ[F] T →ₗ[F] T := tensorProduct factorProduct factorProduct

private theorem product_eq_dot (x y : T) : product x y = dotProduct (coords x) (coords y) • w := by
  let d : T →ₗ[F] T →ₗ[F] T :=
    ((dotProductBilin F F).compl₁₂ coords.toLinearMap coords.toLinearMap).compr₂
      ((LinearMap.id : F →ₗ[F] F).smulRight w)
  suffices product = d by rw [this]; rfl
  apply tensorBasis.ext
  intro i
  apply tensorBasis.ext
  intro j
  change product (tensorBasis i) (tensorBasis j) =
    dotProduct (coords (tensorBasis i)) (coords (tensorBasis j)) • w
  rw [coords_basis, coords_basis, dotProduct_single_one]
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  simp only [product, tensorBasis, Basis.tensorProduct_apply, tensorProduct_tmul,
    factorProduct_basis]
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [Pi.single_apply, h₁, h₂, w]

private noncomputable def parity : T →ₗ[F] F :=
  (∑ i : Index, LinearMap.proj (R := F) (φ := fun _ : Index => F) i).comp
    coords.toLinearMap

private theorem parity_apply (x : T) : parity x = ∑ i, coords x i := by
  simp [parity]

private noncomputable def even : Submodule F T := LinearMap.ker parity

private theorem parity_w : parity w = 0 := by
  simp only [parity_apply, coords_w]
  decide

private theorem even_closed (x y : T) (_ : x ∈ even) (_ : y ∈ even) : product x y ∈ even := by
  change parity (product x y) = 0
  rw [product_eq_dot, map_smul, parity_w, smul_zero]

private noncomputable def evenProduct := inheritedProduct product even even_closed

private theorem even_square_zero (x : even) : evenProduct x x = 0 := by
  apply Subtype.ext
  change even.subtype (inheritedProduct product even even_closed x x) = 0
  unfold inheritedProduct
  erw [LinearMap.codRestrict₂_apply, LinearMap.domRestrict₁₂_apply, product_eq_dot]
  have square (a : F) : a * a = a := by
    have h : ∀ a : ZMod 2, a * a = a := by decide
    exact h a
  have hx : parity x.val = 0 := x.property
  rw [parity_apply] at hx
  change (∑ i, coords x.val i * coords x.val i) • w = 0
  simp only [square, hx, zero_smul]

private def leftCoordinates : Index → F :=
  Pi.single (0, 0) 1 + Pi.single (0, 1) 1

private def rightCoordinates : Index → F :=
  Pi.single (0, 1) 1 + Pi.single (1, 0) 1

private noncomputable def leftVector : even :=
  ⟨coords.symm leftCoordinates, by
    change parity (coords.symm leftCoordinates) = 0
    rw [parity_apply, LinearEquiv.apply_symm_apply]
    decide⟩

private noncomputable def rightVector : even :=
  ⟨coords.symm rightCoordinates, by
    change parity (coords.symm rightCoordinates) = 0
    rw [parity_apply, LinearEquiv.apply_symm_apply]
    decide⟩

private theorem even_product_nonzero : evenProduct leftVector rightVector ≠ 0 := by
  intro h
  have hv := congrArg even.subtype h
  change even.subtype (inheritedProduct product even even_closed leftVector rightVector) = 0 at hv
  unfold inheritedProduct at hv
  erw [LinearMap.codRestrict₂_apply, LinearMap.domRestrict₁₂_apply, product_eq_dot] at hv
  change dotProduct (coords (coords.symm leftCoordinates)) (coords (coords.symm rightCoordinates))
    • w = 0 at hv
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    show dotProduct leftCoordinates rightCoordinates = 1 by decide, one_smul] at hv
  have hc := congrArg (fun x => coords x (0, 0)) hv
  rw [coords_w, map_zero] at hc
  exact one_ne_zero hc

private theorem even_not_evolution : ¬ IsEvolutionAlgebra (k := F) (V := even) evenProduct := by
  rintro ⟨_, ι, b, natural⟩
  -- Equality of bilinear maps is determined on pairs of basis vectors.
  have hz : evenProduct = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change evenProduct (b i) (b j) = 0
    by_cases hij : i = j
    · subst j
      exact even_square_zero (b i)
    · exact natural i j hij
  apply even_product_nonzero
  simp [hz]

/-- The characteristic-two counterexample to tensor-product preservation. -/
theorem result : ¬ claim := by
  intro h
  exact even_not_evolution
    (h F 2 2 factorProduct factorProduct factor_evolution factor_evolution
      factor_hereditary factor_hereditary even even_closed)

end D5.S3.QuadraticForms.EvolutionAlgebras.TensorProductHeredityRefutation
