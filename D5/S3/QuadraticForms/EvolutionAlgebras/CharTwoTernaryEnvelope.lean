/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp evolution envelopes for perfect alternating ternary products in characteristic two. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

import OmegaBuild.Commands

/-! A sharp evolution envelope bound for perfect alternating ternary products over
arbitrary characteristic-two fields. The upper construction is the ternary case of
Costoya–Fernández Ouaridi–Viruel, Theorem 3.5 (arXiv:2609.32784v1). -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope

open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
  (IsEvolutionAlgebra)
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (square)
open scoped BigOperators

private abbrev Product (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V

universe v k a

variable {K : Type k} {A : Type a} {E : Type v} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup E] [Module K E]

def PreservesProduct (μ : A →ₗ[K] A →ₗ[K] A) (ν : E →ₗ[K] E →ₗ[K] E)
    (f : A →ₗ[K] E) : Prop :=
  ∀ x y, f (μ x y) = ν (f x) (f y)

private theorem single_mul_single_eq_zero {ι : Type*} [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) : (Pi.single i (1 : K) : ι → K) * Pi.single j 1 = 0 := by
  rw [← Pi.single_mul_left, Pi.single_eq_of_ne hij, mul_zero, Pi.single_zero]

/-- The product in a natural basis factors through the coordinatewise product. -/
private theorem product_eq_squareMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Product K E) (c : Module.Basis ι K E)
    (hnat : ∀ i j, i ≠ j → ν (c i) (c j) = 0) (x y : E) :
    (Pi.basisFun K ι).constr K (fun i => ν (c i) (c i))
      (c.equivFun x * c.equivFun y) = ν x y := by
  let s := (Pi.basisFun K ι).constr K (fun i => ν (c i) (c i))
  let coord := c.equivFun.toLinearMap
  let product := (LinearMap.mul K (ι → K)).compr₂ s
  have h : product.compl₁₂ coord coord = ν := by
    apply LinearMap.ext_basis c c
    intro i j
    have hbasis (k : ι) : c.equivFun (c k) = Pi.single k (1 : K) := by
      ext l
      simp only [c.equivFun_self, Pi.single_apply, eq_comm]
    change s (c.equivFun (c i) * c.equivFun (c j)) = ν (c i) (c j)
    rw [hbasis, hbasis]
    by_cases hij : i = j
    · subst j
      rw [← Pi.single_mul_left, Pi.single_eq_same, mul_one, ← Pi.basisFun_apply]
      exact (Pi.basisFun K ι).constr_basis K _ i
    · rw [single_mul_single_eq_zero hij, map_zero, hnat i j hij]
  exact congrArg (fun g : Product K E => g x y) h

/-- Every finite-dimensional evolution target of a multiplicative linear embedding
of a perfect alternating ternary algebra in characteristic two has dimension at least six. -/
private theorem finrank_ge_six_of_embedding [CharP K 2] [FiniteDimensional K E]
    (μ : Product K A) (hA : Module.finrank K A = 3)
    (halt : ∀ x, μ x x = 0) (hperfect : square μ = ⊤)
    (ν : Product K E) (hν : IsEvolutionAlgebra ν)
    (f : A →ₗ[K] E) (hf : Function.Injective f) (hmul : PreservesProduct μ ν f) :
    6 ≤ Module.finrank K E := by
  classical
  obtain ⟨_, ι, c, hnat⟩ := hν
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex c
  have : FiniteDimensional K A := FiniteDimensional.of_finrank_eq_succ hA
  let b := Module.finBasisOfFinrankEq K A hA
  let coordinates := Pi.basisFun K ι
  let s := coordinates.constr K (fun i => ν (c i) (c i))
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let squared := (f.toMatrix b c).map (frobenius K 2)
  let squaredLeft := (g.toMatrix c b).map (frobenius K 2)
  have hmatrix : squaredLeft * squared = 1 := by
    dsimp [squaredLeft, squared]
    rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, hg,
      LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]
  let squaredMap := squared.toLin b coordinates
  have hleft : (squaredLeft.toLin coordinates b).comp squaredMap = LinearMap.id := by
    rw [← Matrix.toLin_mul b coordinates b, hmatrix, Matrix.toLin_one]
  have hsquared : Function.Injective squaredMap := by
    refine Function.LeftInverse.injective (g := squaredLeft.toLin coordinates b) ?_
    intro x
    exact DFunLike.congr_fun hleft x
  have hcolumns (j : Fin 3) :
      squaredMap (b j) = c.equivFun (f (b j)) * c.equivFun (f (b j)) := by
    ext i
    have hentry : (squaredMap.toMatrix b coordinates) i j = squared i j := by
      simp [squaredMap]
    simpa [LinearMap.toMatrix_apply, coordinates, squared, frobenius_def, pow_two,
      Module.Basis.equivFun_apply] using hentry
  have hker : LinearMap.range squaredMap ≤ LinearMap.ker s := by
    apply LinearMap.range_le_ker_iff.mpr
    apply b.ext
    intro j
    change s (squaredMap (b j)) = 0
    rw [hcolumns, product_eq_squareMap ν c hnat, ← hmul, halt, map_zero]
  have hproducts : square μ ≤ (LinearMap.range s).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact ⟨c.equivFun (f x) * c.equivFun (f y),
      (product_eq_squareMap ν c hnat (f x) (f y)).trans (hmul x y).symm⟩
  have hrange : LinearMap.range f ≤ LinearMap.range s := by
    rintro _ ⟨x, rfl⟩
    apply hproducts
    rw [hperfect]
    exact Submodule.mem_top
  have hrank : 3 ≤ Module.finrank K (LinearMap.range s) := by
    simpa [LinearMap.finrank_range_of_inj hf, hA] using Submodule.finrank_mono hrange
  have hnullity : 3 ≤ Module.finrank K (LinearMap.ker s) := by
    simpa [LinearMap.finrank_range_of_inj hsquared, hA] using Submodule.finrank_mono hker
  have hrank_nullity : Module.finrank K (LinearMap.range s) +
      Module.finrank K (LinearMap.ker s) = Module.finrank K E := by
    calc
      _ = Module.finrank K (ι → K) := s.finrank_range_add_finrank_ker
      _ = Module.finrank K E := c.equivFun.symm.finrank_eq
  omega

abbrev EnvelopeIndex := Fin 3 ⊕ Fin 3
abbrev EnvelopeSpace (K : Type*) := EnvelopeIndex → K

/-- The right summand indexes the unordered pairs 01, 02 and 12. -/
private noncomputable def envelopeMap (b : Module.Basis (Fin 3) K A) : A →ₗ[K] (EnvelopeSpace K) :=
  LinearMap.pi (Sum.elim b.coord
    ![b.coord 0 + b.coord 1, b.coord 0 + b.coord 2, b.coord 1 + b.coord 2])

private theorem envelopeMap_injective (b : Module.Basis (Fin 3) K A) :
    Function.Injective (envelopeMap b) := by
  intro x y h
  apply b.repr.injective
  ext i
  have hi := congrFun h (Sum.inl i)
  simpa only [envelopeMap, LinearMap.pi_apply, Sum.elim_inl, Module.Basis.coord_apply] using hi

/-- The source values assigned to the diagonal coordinates compensate for the
squares of the pair coordinates, as in Costoya–Fernández Ouaridi–Viruel,
Theorem 3.5 (arXiv:2609.32784v1). -/
private noncomputable def decodeProduct (b : Module.Basis (Fin 3) K A) (μ : Product K A) :
    (EnvelopeSpace K) →ₗ[K] A :=
  let p01 := μ (b 0) (b 1)
  let p02 := μ (b 0) (b 2)
  let p12 := μ (b 1) (b 2)
  let diagonal : Fin 3 → A :=
    ![μ (b 0) (b 0) - p01 - p02, μ (b 1) (b 1) - p01 - p12,
      μ (b 2) (b 2) - p02 - p12]
  let mixed : Fin 3 → A := ![p01, p02, p12]
  ∑ i : Fin 3, ((LinearMap.proj (Sum.inl i)).smulRight (diagonal i) +
    (LinearMap.proj (Sum.inr i)).smulRight (mixed i))

private theorem decode_mul (b : Module.Basis (Fin 3) K A) (μ : Product K A)
    (hcomm : ∀ x y, μ x y = μ y x) (x y : A) :
    decodeProduct b μ (envelopeMap b x * envelopeMap b y) = μ x y := by
  let mult := (LinearMap.mul K (EnvelopeSpace K)).compr₂ (decodeProduct b μ)
  have hbilinear : mult.compl₁₂ (envelopeMap b) (envelopeMap b) = μ := by
    apply LinearMap.ext_basis b b
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mult, decodeProduct, envelopeMap, Fin.sum_univ_three,
        hcomm (b 1) (b 0), hcomm (b 2) (b 0), hcomm (b 2) (b 1)] <;>
      abel
  exact congrArg (fun g : Product K A => g x y) hbilinear

/-- Existence of a six-dimensional evolution envelope with the entire target
square in the image. -/
def HasSixDimensionalEnvelope (μ : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∃ (ν : EnvelopeSpace K →ₗ[K] EnvelopeSpace K →ₗ[K] EnvelopeSpace K)
    (f : A →ₗ[K] (EnvelopeSpace K)),
    Module.finrank K (EnvelopeSpace K) = 6 ∧ IsEvolutionAlgebra ν ∧
    Function.Injective f ∧ PreservesProduct μ ν f ∧ square ν ≤ LinearMap.range f

private theorem six_dimensional_envelope
    (μ : Product K A) (hA : Module.finrank K A = 3)
    (hcomm : ∀ x y, μ x y = μ y x) : HasSixDimensionalEnvelope μ := by
  have : FiniteDimensional K A := FiniteDimensional.of_finrank_eq_succ hA
  let b := Module.finBasisOfFinrankEq K A hA
  let f := envelopeMap b
  let decode := decodeProduct b μ
  let ν : Product K (EnvelopeSpace K) :=
    (LinearMap.mul K (EnvelopeSpace K)).compr₂ (f.comp decode)
  refine ⟨ν, f, ?_, ?_, envelopeMap_injective b, ?_, ?_⟩
  · rw [Module.finrank_pi]
    decide
  · refine ⟨?_, EnvelopeIndex, Pi.basisFun K EnvelopeIndex, ?_⟩
    · intro x y
      change f (decode (x * y)) = f (decode (y * x))
      rw [mul_comm]
    · intro i j hij
      simp [ν, single_mul_single_eq_zero (K := K) hij]
  · intro x y
    change f (μ x y) = f (decode (f x * f y))
    rw [decode_mul b μ hcomm]
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact ⟨decode (x * y), rfl⟩

/-- Six is attained by an evolution envelope and bounds all finite-dimensional
evolution targets of injective multiplicative linear maps. -/
def MinimumEvolutionDimensionIsSix (μ : A →ₗ[K] A →ₗ[K] A) : Prop :=
  HasSixDimensionalEnvelope μ ∧
    ∀ (E : Type v) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (ν : E →ₗ[K] E →ₗ[K] E) (f : A →ₗ[K] E),
      IsEvolutionAlgebra ν → Function.Injective f → PreservesProduct μ ν f →
        6 ≤ Module.finrank K E

/-- A perfect alternating ternary product in characteristic two has minimum
evolution envelope dimension six. The lower bound also applies without the
envelope's ideal condition. -/
theorem minimum_evolution_dimension_eq_six [CharP K 2]
    (μ : A →ₗ[K] A →ₗ[K] A) (hA : Module.finrank K A = 3)
    (hcomm : ∀ x y, μ x y = μ y x) (halt : ∀ x, μ x x = 0)
    (hperfect : square μ = ⊤) : MinimumEvolutionDimensionIsSix.{v} μ := by
  refine ⟨six_dimensional_envelope μ hA hcomm, ?_⟩
  intro E _ _ _ ν f hν hf hmul
  exact finrank_ge_six_of_embedding μ hA halt hperfect ν hν f hf hmul

abbrev Triple (K : Type*) := Fin 3 → K

private def mixed (i j : Fin 3) : Triple K →ₗ[K] Triple K →ₗ[K] K :=
  (LinearMap.mul K K).compl₁₂ (LinearMap.proj i) (LinearMap.proj j) +
    (LinearMap.mul K K).compl₁₂ (LinearMap.proj j) (LinearMap.proj i)

/-- The products of the coordinate basis pairs 01, 02 and 12 are respectively
the basis vectors 0, 1 and 2. -/
noncomputable def ternaryProduct (K : Type*) [Field K] : Triple K →ₗ[K] Triple K →ₗ[K] Triple K :=
  let b := Pi.basisFun K (Fin 3)
  (mixed 0 1).compr₂ (LinearMap.id.smulRight (b 0)) +
    (mixed 0 2).compr₂ (LinearMap.id.smulRight (b 1)) +
    (mixed 1 2).compr₂ (LinearMap.id.smulRight (b 2))

private theorem mixed_apply (i j : Fin 3) (x y : Triple K) :
    mixed i j x y = x i * y j + x j * y i := rfl

private theorem mixed_comm (i j : Fin 3) (x y : Triple K) :
    mixed i j x y = mixed i j y x := by
  simp only [mixed_apply]
  ac_rfl

private theorem mixed_self [CharP K 2] (i j : Fin 3) (x : Triple K) :
    mixed i j x x = 0 := by
  rw [mixed_apply, mul_comm (x j) (x i), CharTwo.add_self_eq_zero]

private theorem ternary_product_mixed_basis (K : Type*) [Field K] :
    let b := Pi.basisFun K (Fin 3)
    ternaryProduct K (b 0) (b 1) = b 0 ∧
      ternaryProduct K (b 0) (b 2) = b 1 ∧
      ternaryProduct K (b 1) (b 2) = b 2 := by
  dsimp only
  constructor
  · simp [ternaryProduct, mixed_apply, Pi.basisFun_apply]
  constructor
  · simp [ternaryProduct, mixed_apply, Pi.basisFun_apply]
  · simp [ternaryProduct, mixed_apply, Pi.basisFun_apply]

private theorem ternary_product_is_perfect_alternating (K : Type*) [Field K] [CharP K 2] :
    Module.finrank K (Triple K) = 3 ∧
      (∀ x y, ternaryProduct K x y = ternaryProduct K y x) ∧
      (∀ x, ternaryProduct K x x = 0) ∧
      square (ternaryProduct K) = ⊤ := by
  let b := Pi.basisFun K (Fin 3)
  obtain ⟨h01, h02, h12⟩ := ternary_product_mixed_basis K
  refine ⟨by simp [Triple], ?_, ?_, ?_⟩
  · intro x y
    simp only [ternaryProduct, LinearMap.add_apply, LinearMap.compr₂_apply,
      LinearMap.smulRight_apply, LinearMap.id_apply, mixed_comm _ _ x y]
  · intro x
    simp [ternaryProduct, mixed_self]
  · rw [eq_top_iff, ← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change b i ∈ Submodule.span K _
    fin_cases i
    · exact Submodule.subset_span ⟨b 0, b 1, h01⟩
    · exact Submodule.subset_span ⟨b 0, b 2, h02⟩
    · exact Submodule.subset_span ⟨b 1, b 2, h12⟩

/-- An explicit witness to sharpness over every field of characteristic two. -/
theorem ternary_product_attains_six (K : Type k) [Field K] [CharP K 2] :
    let b := Pi.basisFun K (Fin 3)
    Module.finrank K (Triple K) = 3 ∧
      (∀ x y, ternaryProduct K x y = ternaryProduct K y x) ∧
      (∀ x, ternaryProduct K x x = 0) ∧
      square (ternaryProduct K) = ⊤ ∧
      (ternaryProduct K (b 0) (b 1) = b 0 ∧
        ternaryProduct K (b 0) (b 2) = b 1 ∧
        ternaryProduct K (b 1) (b 2) = b 2) ∧
      MinimumEvolutionDimensionIsSix.{v} (ternaryProduct K) := by
  obtain ⟨hA, hcomm, halt, hperfect⟩ := ternary_product_is_perfect_alternating K
  exact ⟨hA, hcomm, halt, hperfect, ternary_product_mixed_basis K,
    minimum_evolution_dimension_eq_six (ternaryProduct K) hA hcomm halt hperfect⟩

end D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope
