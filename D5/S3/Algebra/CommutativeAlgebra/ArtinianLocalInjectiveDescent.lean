/- GID: D5/S3/Algebra/CommutativeAlgebra/ArtinianLocalInjectiveDescent
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/ArtinianLocalInjectiveDescent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Self-injectivity descends along flat Artinian local maps with field closed fiber. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Faithfully flat descent of self-injectivity via generation of the socle. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalInjectiveDescent

set_option autoImplicit false

open scoped TensorProduct in
/-- For a faithfully flat algebra of commutative local rings whose maximal ideal is extended
from the base, an Artinian self-injective target implies self-injectivity of the base. -/
theorem injective_of_faithfullyFlat
    {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A]
    [IsArtinianRing A] [Algebra R A] [Module.FaithfullyFlat R A]
    (hmax : (IsLocalRing.maximalIdeal R).map (algebraMap R A) = IsLocalRing.maximalIdeal A)
    (hinj : Module.Injective A A) : Module.Injective R R := by
  have hTensor : IsArtinian A (A ⊗[R] R) :=
    isArtinian_of_linearEquiv (TensorProduct.AlgebraTensorModule.rid R A A).symm
  letI : IsArtinianRing R :=
    Submodule.IsArtinian.of_isArtinian_tensorProduct_of_faithfullyFlat hTensor
  apply ArtinianLocalSocle.injective_iff_socle_generated.mpr
  intro h hh hAnn z zAnn
  have map_ann (x : R) (hx : ∀ r ∈ IsLocalRing.maximalIdeal R, r * x = 0) :
      ∀ a ∈ IsLocalRing.maximalIdeal A, a * algebraMap R A x = 0 := by
    have hle : IsLocalRing.maximalIdeal A ≤
        (Submodule.span A {algebraMap R A x}).annihilator := by
      rw [← hmax, Ideal.map_le_iff_le_comap]
      intro r hr
      exact (Submodule.mem_annihilator_span_singleton _ _).mpr
        (by rw [smul_eq_mul, ← map_mul, hx r hr, map_zero])
    intro a ha
    exact (Submodule.mem_annihilator_span_singleton _ _).mp (hle ha)
  have hhA : algebraMap R A h ≠ 0 := fun e =>
    hh (FaithfulSMul.algebraMap_injective R A (e.trans (map_zero (algebraMap R A)).symm))
  obtain ⟨b, hb⟩ := ArtinianLocalSocle.injective_iff_socle_generated.mp hinj
    _ hhA (map_ann h hAnn) _ (map_ann z zAnn)
  have hz : z ∈ ((Ideal.span {h}).map (algebraMap R A)).comap (algebraMap R A) := by
    change algebraMap R A z ∈ (Ideal.span {h}).map (algebraMap R A)
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨b, hb⟩
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hz
  exact Ideal.mem_span_singleton'.mp hz

end D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalInjectiveDescent
