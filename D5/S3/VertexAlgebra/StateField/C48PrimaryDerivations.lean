/- GID: D5/S3/VertexAlgebra/StateField/C48PrimaryDerivations
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vanishing derivations of the c=48 primary product from the Ward and mixed identities. -/

module

public import D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
import all D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum
import all D5.S3.VertexAlgebra.StateField.C48MixedPrimaryExterior
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The multiplication trace form forces derivations of the lowest-primary product
to be skew, and the mixed commutator then forces their exterior functionals to vanish. -/

public section

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

open LinearMap (BilinForm)

open private exteriorSquareLift exteriorSquareLift_wedge from
  D5.S3.VertexAlgebra.StateField.C48MixedPrimaryExterior
open private exteriorAdjoint_pairing bracket_adjoint wardDecomposition mixed_block_action from
  D5.S3.VertexAlgebra.StateField.C48MixedPrimarySpectrum

noncomputable section

variable {P : Type*} [AddCommGroup P] [Module ℂ P]

local notation "E" => (⋀[ℂ]^2 P)
local notation "τ" => (104725 / 8 : ℂ)
local notation "tr" => LinearMap.trace ℂ P

variable {s : BilinForm ℂ P}

/-- The exterior functional induced by pairing a skew endomorphism with the form. -/
private def skewFunctional (hs : s.IsSymm) (U : Module.End ℂ P)
    (hU : ∀ x y, s (U x) y = -s x (U y)) : E →ₗ[ℂ] ℂ :=
  exteriorSquareLift (LinearMap.comp s U) (by
    intro x
    have h := hU x x
    rw [hs.eq x (U x)] at h
    change s (U x) x = 0
    linear_combination (1 / 2 : ℂ) * h)

private theorem skewFunctional_wedge (hs : s.IsSymm) (U : Module.End ℂ P)
    (hU : ∀ x y, s (U x) y = -s x (U y)) (a b : P) :
    skewFunctional hs U hU (wedge a b) = s (U a) b := by
  rw [skewFunctional, exteriorSquareLift_wedge]
  rfl

variable [FiniteDimensional ℂ P]

private theorem trace_mul_negW (hs : s.IsSymm) (U : Module.End ℂ P)
    (hU : ∀ x y, s (U x) y = -s x (U y)) (u : E) :
    tr (U * (-W s) u) = (-2 : ℂ) * skewFunctional hs U hU u := by
  have hmaps : (tr).comp ((LinearMap.mul ℂ (Module.End ℂ P) U).comp (-W s)) =
      (-2 : ℂ) • skewFunctional hs U hU := by
    apply wedge_ext
    intro a b
    change tr (U * (-W s) (wedge a b)) = (-2 : ℂ) * skewFunctional hs U hU (wedge a b)
    have hrank : U * (-W s) (wedge a b) = (s a).smulRight (U b) - (s b).smulRight (U a) := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, LinearMap.neg_apply, W_wedge_apply, map_sub,
        map_smul, LinearMap.sub_apply, LinearMap.smulRight_apply, neg_sub]
    rw [hrank, map_sub, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
      skewFunctional_wedge, hs.eq b (U a)]
    linear_combination hU a b
  exact LinearMap.congr_fun hmaps u

variable {R : Type*} [AddCommGroup R] [Module ℂ R]
variable {hn : s.Nondegenerate} {t : BilinForm ℂ R}
variable {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}

private theorem mixed_sub_ward_surjective (hs : s.IsSymm) (w : WardContractions B D hn t) :
    Function.Surjective (mixedOperator hn t B D - τ • LinearMap.id : Module.End ℂ E) := by
  intro u
  obtain ⟨⟨p, r, k⟩, rfl⟩ := (wardDecomposition hs w).surjective u
  let α : ℂ := 8375 / 8 - τ
  let β : ℂ := 325 / 8 - τ
  let γ : ℂ := -3 / 8 - τ
  let v := (α⁻¹ • p, β⁻¹ • r, γ⁻¹ • k)
  refine ⟨wardDecomposition hs w v, ?_⟩
  change mixedOperator hn t B D (wardDecomposition hs w v) -
    τ • wardDecomposition hs w v = wardDecomposition hs w (p, r, k)
  rw [mixed_block_action, ← map_smul, ← map_sub]
  apply congrArg (wardDecomposition hs w)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (8375 / 8 : ℂ) • (α⁻¹ • p) - τ • (α⁻¹ • p) = p
    rw [← sub_smul, smul_inv_smul₀ (show α ≠ 0 by norm_num [α])]
  · change (325 / 8 : ℂ) • (β⁻¹ • r) - τ • (β⁻¹ • r) = r
    rw [← sub_smul, smul_inv_smul₀ (show β ≠ 0 by norm_num [β])]
  · change (-3 / 8 : ℂ) • (γ⁻¹ • k) - τ • (γ⁻¹ • k) = k
    rw [← sub_smul, smul_inv_smul₀ (show γ ≠ 0 by norm_num [γ])]

/-- Every complex-linear derivation of the cyclic lowest-primary product vanishes
under the Ward contractions and the mixed commutator identity. -/
theorem primaryDerivation_eq_zero
    (hs : s.IsSymm) (w : WardContractions B D hn t)
    (cyc : ∀ a x y, s (B (wedge a x)) y = s a (B (wedge x y)))
    (hmixed : commutator ((-W s).comp (exteriorAdjoint hn s B)) =
      (-W s).comp (mixedOperator hn t B D))
    (Δ : Module.End ℂ P)
    (hΔ : ∀ a b, Δ (B (wedge a b)) = B (wedge (Δ a) b) + B (wedge a (Δ b))) :
    Δ = 0 := by
  let A := (-W s).comp (exteriorAdjoint hn s B)
  have hpair (a x y : P) : s (A a x) y = s a (B (wedge x y)) := by
    simp only [A, LinearMap.comp_apply, LinearMap.neg_apply, map_neg, W_pairing, neg_neg,
      exteriorAdjoint_pairing]
  have hA (a x : P) : A a x = B (wedge a x) := by
    apply (s.toDual hn).injective
    ext y
    exact (hpair a x y).trans (cyc a x y).symm
  have hskewA (a x y : P) : s (A a x) y = -s x (A a y) := by
    rw [hs.eq x (A a y), hpair a x y, hpair a y x, LocalOPE.wedge_swap x y,
      map_neg, map_neg, neg_neg]
  have hfunctional (a : P) : skewFunctional hs (A a) (hskewA a) = (s a).comp B := by
    apply wedge_ext
    intro x y
    rw [skewFunctional_wedge]
    exact hpair a x y
  have htrace (a b : P) : tr (A a * A b) = ((-2 : ℂ) * τ) * s a b := by
    change tr (A a * (-W s) (exteriorAdjoint hn s B b)) = _
    rw [trace_mul_negW hs (A a) (hskewA a), hfunctional]
    simp only [LinearMap.comp_apply, bracket_adjoint w, map_smul, smul_eq_mul, mul_assoc]
  have hder (a : P) : Δ * A a - A a * Δ = A (Δ a) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hA, hΔ, add_sub_cancel_right]
  -- The trace form of the multiplication operators forces skewness of the derivation.
  have hskewΔ (a b : P) : s (Δ a) b = -s a (Δ b) := by
    have hsum : tr (A (Δ a) * A b) + tr (A a * A (Δ b)) = 0 := by
      rw [← hder a, ← hder b]
      simp only [sub_mul, mul_sub, map_sub, mul_assoc]
      rw [LinearMap.trace_mul_comm ℂ Δ (A a * A b), mul_assoc]
      abel
    rw [htrace, htrace, ← mul_add] at hsum
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hsum).resolve_left (by norm_num))
  let ell := skewFunctional hs Δ hskewΔ
  let T := mixedOperator hn t B D
  have heigen : ell.comp T = τ • ell := by
    apply wedge_ext
    intro a b
    have hcomm := LinearMap.congr_fun hmixed (wedge a b)
    change commutator A (wedge a b) = (-W s) (T (wedge a b)) at hcomm
    rw [commutator_wedge] at hcomm
    have h : tr (Δ * (-W s) (T (wedge a b))) = tr (A (Δ a) * A b) := by
      rw [← hcomm, ← hder]
      simpa only [Ring.lie_def] using (LinearMap.trace_lie_mul_eq Δ (A a) (A b)).symm
    rw [trace_mul_negW hs Δ hskewΔ, htrace, ← skewFunctional_wedge hs Δ hskewΔ, mul_assoc] at h
    exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h
  have hzero (u : E) : ell u = 0 := by
    obtain ⟨v, rfl⟩ := mixed_sub_ward_surjective hs w u
    change ell (T v - τ • v) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr (LinearMap.congr_fun heigen v)
  apply LinearMap.ext
  intro a
  apply hn.1
  intro b
  simpa only [ell, skewFunctional_wedge] using hzero (wedge a b)

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
