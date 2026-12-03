/- GID: D5/S3/LinearAlgebra/ProjectiveIntersectionProfile
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/ProjectiveIntersectionProfile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Invertible coordinate changes preserve the projective intersection profile. -/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic

/-!
# Projective intersection profiles

In a field extension, the pairs in a square of a subspace satisfying
one homogeneous slope equation form a vector space over the base field.
An invertible base-field matrix transports this entire relation, including
the vertical slope.
-/

public section

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.ProjectiveIntersectionProfile

open Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Pairs in U with homogeneous slope given by the coordinates r and s. -/
def slopePairs (U : Submodule F E) (r s : E) : Submodule F (E × E) :=
  U.prod U ⊓
    (((Algebra.lmul F E r).comp (LinearMap.snd F E E)) -
      ((Algebra.lmul F E s).comp (LinearMap.fst F E E))).ker

private theorem mem_slopePairs {U : Submodule F E} {r s : E} {p : E × E} :
    p ∈ slopePairs U r s ↔ p.1 ∈ U ∧ p.2 ∈ U ∧ r * p.2 = s * p.1 := by
  simp [slopePairs, Submodule.mem_prod, sub_eq_zero, and_assoc]

private def mix (a b c d : F) : E × E →ₗ[F] E × E :=
  (a • LinearMap.fst F E E + b • LinearMap.snd F E E).prod
    (c • LinearMap.fst F E E + d • LinearMap.snd F E E)

private theorem mix_apply (a b c d : F) (p : E × E) :
    mix a b c d p = (a • p.1 + b • p.2, c • p.1 + d • p.2) :=
  rfl

private theorem mix_adjugate (a b c d : F) (p : E × E) :
    mix d (-b) (-c) a (mix a b c d p) = (a * d - b * c) • p := by
  apply Prod.ext <;> simp only [mix_apply, Prod.smul_fst, Prod.smul_snd] <;> module

private def mixEquiv (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    (E × E) ≃ₗ[F] (E × E) :=
  LinearEquiv.ofLinearMap (mix (E := E) a b c d)
    ((a * d - b * c)⁻¹ • mix (E := E) d (-b) (-c) a)
    (by
      apply LinearMap.ext
      intro p
      change mix a b c d ((a * d - b * c)⁻¹ • mix d (-b) (-c) a p) = p
      rw [map_smul]
      have h := mix_adjugate d (-b) (-c) a p
      simp only [neg_neg, neg_mul, mul_neg] at h
      rw [mul_comm d a] at h
      rw [h, smul_smul, inv_mul_cancel₀ hdet, one_smul])
    (by
      apply LinearMap.ext
      intro p
      change (a * d - b * c)⁻¹ • mix d (-b) (-c) a (mix a b c d p) = p
      rw [mix_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul])

private theorem mix_mem (U : Submodule F E) (a b c d : F) (p : E × E)
    (h₁ : p.1 ∈ U) (h₂ : p.2 ∈ U) :
    (mix a b c d p).1 ∈ U ∧ (mix a b c d p).2 ∈ U := by
  rw [mix_apply]
  exact ⟨U.add_mem (U.smul_mem a h₁) (U.smul_mem b h₂),
    U.add_mem (U.smul_mem c h₁) (U.smul_mem d h₂)⟩

/-- An invertible pair of base-field coordinate changes preserves the
space of constrained pairs up to linear equivalence. -/
def slopePairs_equiv_mix (U : Submodule F E) (r s : E)
    (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    slopePairs U r s ≃ₗ[F] slopePairs U (a • r + b • s) (c • r + d • s) := by
  let e : (E × E) ≃ₗ[F] (E × E) := mixEquiv a b c d hdet
  have transport (p : E × E) :
      mix a b c d p ∈ slopePairs U (a • r + b • s) (c • r + d • s) ↔
      p ∈ slopePairs U r s := by
    rw [mem_slopePairs, mem_slopePairs]
    have hEq :
        (a • r + b • s) * (mix a b c d p).2 -
            (c • r + d • s) * (mix a b c d p).1 =
          algebraMap F E (a * d - b * c) * (r * p.2 - s * p.1) := by
      rw [mix_apply]
      simp only [Algebra.smul_def, map_sub, map_mul]
      ring
    have nonzero : algebraMap F E (a * d - b * c) ≠ 0 :=
      fun h => hdet ((algebraMap F E).injective (h.trans (map_zero _).symm))
    constructor
    · rintro ⟨hp₁, hp₂, hline⟩
      obtain ⟨h₁, h₂⟩ := mix_mem U d (-b) (-c) a (mix a b c d p) hp₁ hp₂
      rw [mix_adjugate] at h₁ h₂
      have h₁' := U.smul_mem (a * d - b * c)⁻¹ h₁
      have h₂' := U.smul_mem (a * d - b * c)⁻¹ h₂
      refine ⟨?_, ?_, sub_eq_zero.mp ?_⟩
      · simpa [smul_smul, inv_mul_cancel₀ hdet] using h₁'
      · simpa [smul_smul, inv_mul_cancel₀ hdet] using h₂'
      · apply (mul_eq_zero.mp _).resolve_left nonzero
        rw [← hEq, sub_eq_zero.mpr hline]
    · rintro ⟨hp₁, hp₂, hline⟩
      obtain ⟨h₁, h₂⟩ := mix_mem U a b c d p hp₁ hp₂
      refine ⟨h₁, h₂, sub_eq_zero.mp ?_⟩
      rw [hEq, sub_eq_zero.mpr hline, mul_zero]
  apply e.ofSubmodules
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (transport p).2 hp
  · intro hz
    obtain ⟨p, rfl⟩ := e.surjective z
    exact ⟨p, (transport p).1 hz, rfl⟩

/-- The dimension profile is invariant under invertible base-field
fractional-linear coordinate changes. -/
theorem finrank_slopePairs_mix (U : Submodule F E) (r s : E)
    (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    finrank F (slopePairs U r s) =
      finrank F (slopePairs U (a • r + b • s) (c • r + d • s)) :=
  (slopePairs_equiv_mix U r s a b c d hdet).finrank_eq

/-- A finite slope recovers the subspace whose elements and multiplied
images both lie in U. -/
def slopePairs_equiv_domain (U : Submodule F E) (r s : E) (hr : r ≠ 0) :
    slopePairs U r s ≃ₗ[F] ↥(U ⊓ U.comap (Algebra.lmul F E (s / r))) where
  toFun p := by
    obtain ⟨h₁, h₂, heq⟩ := mem_slopePairs.mp p.property
    refine ⟨p.val.1, h₁, ?_⟩
    change (s / r) * p.val.1 ∈ U
    have h : (s / r) * p.val.1 = p.val.2 := by
      rw [div_mul_eq_mul_div₀, div_eq_iff hr, mul_comm p.val.2 r]
      exact heq.symm
    simpa [h] using h₂
  invFun x := by
    have h₁ : x.val ∈ U := x.property.1
    have h₂ : (s / r) * x.val ∈ U := x.property.2
    refine ⟨(x.val, (s / r) * x.val), mem_slopePairs.mpr ⟨h₁, h₂, ?_⟩⟩
    rw [← mul_assoc, mul_comm r, div_mul_cancel₀ s hr]
  left_inv p := by
    obtain ⟨_, _, heq⟩ := mem_slopePairs.mp p.property
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (s / r) * p.val.1 = p.val.2
      rw [div_mul_eq_mul_div₀, div_eq_iff hr, mul_comm p.val.2 r]
      exact heq.symm
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' c x := rfl

/-- The vertical slope places all its degrees of freedom in the second
coordinate. -/
def slopePairs_equiv_vertical (U : Submodule F E) (s : E) (hs : s ≠ 0) :
    slopePairs U 0 s ≃ₗ[F] U where
  toFun p := ⟨p.val.2, (mem_slopePairs.mp p.property).2.1⟩
  invFun y := ⟨(0, y), mem_slopePairs.mpr
    ⟨U.zero_mem, y.property, by simp⟩⟩
  left_inv p := by
    have h := (mem_slopePairs.mp p.property).2.2
    apply Subtype.ext
    apply Prod.ext
    · change 0 = p.val.1
      exact ((mul_eq_zero.mp (by simpa using h.symm)).resolve_left hs).symm
    · rfl
  right_inv y := rfl
  map_add' x y := rfl
  map_smul' c x := rfl

#print axioms finrank_slopePairs_mix
#print axioms slopePairs_equiv_domain
#print axioms slopePairs_equiv_vertical

end D5.S3.LinearAlgebra.ProjectiveIntersectionProfile
