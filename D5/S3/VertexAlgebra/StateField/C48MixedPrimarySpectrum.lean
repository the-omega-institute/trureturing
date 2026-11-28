/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The complementary eigenspaces and full Jacobi rank of the c=48 mixed primary OPE. -/

import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import OmegaBuild.Commands

/-! The projected mode pairings and two-point contractions are explicit inputs.
The decomposition uses complex bilinear forms and requires no positivity. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P U R : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup R] [Module ℂ R]

local notation "E" => (⋀[ℂ]^2 P)

section Pairing

variable [FiniteDimensional ℂ P] {s : BilinForm ℂ P}

/-- The transpose of a map out of the exterior square with respect to the
determinant form and the target pairing. -/
def exteriorAdjoint (hn : s.Nondegenerate) (t : BilinForm ℂ R)
    (f : E →ₗ[ℂ] R) : R →ₗ[ℂ] E :=
  (LinearEquiv.ofBijective _ (s.bijective_exteriorPower 2 (s.toDual hn).bijective)).symm.toLinearMap
    ∘ₗ f.dualMap ∘ₗ t

@[simp] theorem exteriorAdjoint_pairing (hn : s.Nondegenerate) (t : BilinForm ℂ R)
    (f : E →ₗ[ℂ] R) (r : R) (u : E) :
    s.exteriorPower 2 (exteriorAdjoint hn t f r) u = t r (f u) := by
  let e := LinearEquiv.ofBijective _ (s.bijective_exteriorPower 2 (s.toDual hn).bijective)
  exact LinearMap.congr_fun (e.apply_symm_apply (f.dualMap (t r))) u

omit [FiniteDimensional ℂ P] in
private theorem determinant_pairing (v w : Fin 2 → P) :
    s.exteriorPower 2 (exteriorPower.ιMulti ℂ 2 v) (exteriorPower.ιMulti ℂ 2 w) =
      (Matrix.of fun i j => s (v j) (w i)).det := by
  rw [BilinForm.exteriorPower, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  rfl

omit [FiniteDimensional ℂ P] in
private theorem exteriorPairing_symm (hs : s.IsSymm) (u v : E) :
    s.exteriorPower 2 u v = s.exteriorPower 2 v u := by
  have h : s.exteriorPower 2 = (s.exteriorPower 2).flip := by
    apply wedge_ext
    intro a b
    change s.exteriorPower 2 (wedge a b) = (s.exteriorPower 2).flip (wedge a b)
    apply wedge_ext
    intro x y
    change s.exteriorPower 2 (wedge a b) (wedge x y) =
      s.exteriorPower 2 (wedge x y) (wedge a b)
    simp only [wedge, determinant_pairing, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs.eq x a, hs.eq y b, hs.eq x b, hs.eq y a]
    ring
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

variable {F : StateFieldVertexAlgebra V}
variable {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P}
variable {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
variable (ope : LocalOPE (Q := U) F s B D)

/-- Pairing identities for the two projected primary zero modes. -/
structure ModePairings (ope : LocalOPE (Q := U) F s B D) (t : BilinForm ℂ R) : Prop where
  bracket : ∀ a x y, s (ope.primaryAction a x) y = s a (B (wedge x y))
  weightFive : ∀ r x y, s (ope.weightFiveAction r x) y = t r (D (wedge x y))

variable (hn : s.Nondegenerate) (t : BilinForm ℂ R)

/-- The reviewed two-point Ward contractions of the weight-three and weight-five maps. -/
structure WardContractions (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R)
    (hn : s.Nondegenerate) (t : BilinForm ℂ R) : Prop where
  bracket : B.comp (exteriorAdjoint hn s B) = (104725 / 8 : ℂ) • LinearMap.id
  weightFive : D.comp (exteriorAdjoint hn t D) = (41 : ℂ) • LinearMap.id
  mixed : D.comp (exteriorAdjoint hn s B) = 0

/-- The Gram operator of the alternating bracket. -/
def bracketGram (B : E →ₗ[ℂ] P) : Module.End ℂ E := (exteriorAdjoint hn s B).comp B

/-- The Gram operator of the projected weight-five product. -/
def weightFiveGram (D : E →ₗ[ℂ] R) : Module.End ℂ E := (exteriorAdjoint hn t D).comp D

/-- The exterior-square operator representing the commutator of the weight-three modes. -/
def mixedOperator (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R) : Module.End ℂ E :=
  (2 / 25 : ℂ) • bracketGram hn B + weightFiveGram hn t D + (-3 / 8 : ℂ) • LinearMap.id

/-- The exterior-square operator representing the Jacobi defect. -/
def jacobiOperator (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R) : Module.End ℂ E :=
  (-23 / 25 : ℂ) • bracketGram hn B + weightFiveGram hn t D + (-3 / 8 : ℂ) • LinearMap.id

/-- Both primary zero modes factor through the exterior adjoints and the negative of W. -/
theorem mode_factorizations (hp : ModePairings ope t) :
    ope.primaryAction = (-W s).comp (exteriorAdjoint hn s B) ∧
      ope.weightFiveAction = (-W s).comp (exteriorAdjoint hn t D) := by
  constructor
  · ext a x
    apply (s.toDual hn).injective
    ext y
    change s (ope.primaryAction a x) y = s (-W s ((exteriorAdjoint hn s B) a) x) y
    simp only [map_neg, LinearMap.neg_apply, W_pairing, neg_neg, exteriorAdjoint_pairing, hp.bracket]
  · ext r x
    apply (s.toDual hn).injective
    ext y
    change s (ope.weightFiveAction r x) y = s (-W s ((exteriorAdjoint hn t D) r) x) y
    simp only [map_neg, LinearMap.neg_apply, W_pairing, neg_neg, exteriorAdjoint_pairing, hp.weightFive]

/-- The mixed OPE identifies the commutator with ΦQ and the Jacobi defect
with Φ(Q − C), where Φ is the negative of W. -/
theorem operator_factorizations (hs : s.IsSymm) (hp : ModePairings ope t) :
    commutator ope.primaryAction = (-W s).comp (mixedOperator hn t B D) ∧
      ope.jacobiDefect = (-W s).comp (jacobiOperator hn t B D) ∧
      jacobiOperator hn t B D = mixedOperator hn t B D - bracketGram hn B := by
  obtain ⟨hB, hD⟩ := mode_factorizations ope hn t hp
  have jac := ope.mixed_primary_factorization hs
  rw [hB, hD, LinearMap.comp_assoc, LinearMap.comp_assoc] at jac
  have hJ : ope.jacobiDefect = (-W s).comp (jacobiOperator hn t B D) := by
    simp only [jacobiOperator, bracketGram, weightFiveGram, LinearMap.comp_add,
      LinearMap.comp_smul, LinearMap.comp_id, LinearMap.neg_comp] at jac ⊢
    linear_combination (norm := module) -jac
  refine ⟨?_, hJ, ?_⟩
  · have defJac : ope.jacobiDefect = commutator ope.primaryAction - ope.primaryAction.comp B := rfl
    rw [hB, LinearMap.comp_assoc, hJ] at defJac
    rw [hB]
    simp only [mixedOperator, jacobiOperator, bracketGram, weightFiveGram,
      LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_id] at defJac ⊢
    linear_combination (norm := module) -defJac
  · unfold jacobiOperator mixedOperator
    module

variable {hn t}
variable (hs : s.IsSymm)
variable (w : WardContractions B D hn t)

/-- The common kernel of the two alternating products. -/
abbrev commonKernel (B : E →ₗ[ℂ] P) (D : E →ₗ[ℂ] R) : Submodule ℂ E :=
  LinearMap.ker B ⊓ LinearMap.ker D
local notation "τ" => (104725 / 8 : ℂ)

include w

private theorem bracket_adjoint (p : P) : B ((exteriorAdjoint hn s B) p) = τ • p :=
  LinearMap.congr_fun w.bracket p

private theorem weightFive_adjoint (r : R) : D ((exteriorAdjoint hn t D) r) = (41 : ℂ) • r :=
  LinearMap.congr_fun w.weightFive r

private theorem mixed_adjoint (p : P) : D ((exteriorAdjoint hn s B) p) = 0 :=
  LinearMap.congr_fun w.mixed p

include hs

private theorem reverse_mixed_adjoint (r : R) : B ((exteriorAdjoint hn t D) r) = 0 := by
  apply (s.toDual hn).injective
  ext p
  change s (B ((exteriorAdjoint hn t D) r)) p = s 0 p
  rw [hs.eq (B _) p, ← exteriorAdjoint_pairing hn s B, exteriorPairing_symm hs,
    exteriorAdjoint_pairing, mixed_adjoint w]
  simp

/-- The two adjoint images and the common kernel give complementary coordinates.
The forward map takes (p, r, k) to B*p + D*r + k. -/
def wardDecomposition : (P × R × (commonKernel B D)) ≃ₗ[ℂ] E := by
  let split : E →ₗ[ℂ] E :=
    LinearMap.id - τ⁻¹ • bracketGram hn B - (41 : ℂ)⁻¹ • weightFiveGram hn t D
  have split_apply (u : E) :
      split u = u - τ⁻¹ • exteriorAdjoint hn s B (B u) -
        (41 : ℂ)⁻¹ • exteriorAdjoint hn t D (D u) := rfl
  have split_mem (u : E) : split u ∈ (commonKernel B D) := by
    change B (split u) = 0 ∧ D (split u) = 0
    rw [split_apply]
    simp only [map_sub, map_smul, bracket_adjoint w, reverse_mixed_adjoint hs w,
      weightFive_adjoint w, mixed_adjoint w, smul_zero, sub_zero]
    constructor <;> module
  let tail := LinearMap.snd ℂ P (R × commonKernel B D)
  let restore : P × R × commonKernel B D →ₗ[ℂ] E :=
    (exteriorAdjoint hn s B).comp (LinearMap.fst ℂ P (R × commonKernel B D)) +
      (exteriorAdjoint hn t D).comp ((LinearMap.fst ℂ R (commonKernel B D)).comp tail) +
      (commonKernel B D).subtype.comp ((LinearMap.snd ℂ R (commonKernel B D)).comp tail)
  let coords : E →ₗ[ℂ] P × R × (commonKernel B D) :=
    (τ⁻¹ • B).prod (((41 : ℂ)⁻¹ • D).prod (split.codRestrict (commonKernel B D) split_mem))
  refine LinearEquiv.ofLinearMap restore coords ?_ ?_
  · apply LinearMap.ext
    intro u
    change exteriorAdjoint hn s B (τ⁻¹ • B u) +
      exteriorAdjoint hn t D ((41 : ℂ)⁻¹ • D u) + split u = u
    rw [split_apply, map_smul, map_smul]
    abel
  · apply LinearMap.ext
    rintro ⟨p, r, k⟩
    have hkB : B (k : E) = 0 := k.property.1
    have hkD : D (k : E) = 0 := k.property.2
    have hb : B ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = τ • p := by
      simp [bracket_adjoint w, reverse_mixed_adjoint hs w, hkB]
    have hd : D ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = (41 : ℂ) • r := by
      simp [mixed_adjoint w, weightFive_adjoint w, hkD]
    apply Prod.ext
    · change τ⁻¹ • B ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = p
      rw [hb]
      module
    · apply Prod.ext
      · change (41 : ℂ)⁻¹ • D ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = r
        rw [hd]
        module
      · apply Subtype.ext
        change split ((exteriorAdjoint hn s B) p + (exteriorAdjoint hn t D) r + (k : E)) = (k : E)
        rw [split_apply, hb, hd, map_smul, map_smul]
        module

private theorem wardDecomposition_apply (v : P × R × (commonKernel B D)) :
    wardDecomposition hs w v = (exteriorAdjoint hn s B) v.1 + (exteriorAdjoint hn t D) v.2.1 + (v.2.2 : E) := rfl

private theorem ward_block_action (a b c : ℂ) (v : P × R × (commonKernel B D)) :
    ((a • bracketGram hn B + b • weightFiveGram hn t D + c • LinearMap.id : Module.End ℂ E))
      (wardDecomposition hs w v) =
      wardDecomposition hs w ((a * τ + c) • v.1, (b * 41 + c) • v.2.1, c • v.2.2) := by
  rcases v with ⟨p, r, k⟩
  have hkB : B (k : E) = 0 := k.property.1
  have hkD : D (k : E) = 0 := k.property.2
  simp only [wardDecomposition_apply, bracketGram, weightFiveGram, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    bracket_adjoint w, reverse_mixed_adjoint hs w, mixed_adjoint w, weightFive_adjoint w,
    hkB, hkD, map_zero, smul_zero, zero_add, add_zero, map_smul, Submodule.coe_smul,
    smul_smul, add_smul]

private theorem mixed_block_action (v : P × R × (commonKernel B D)) :
    (mixedOperator hn t B D) (wardDecomposition hs w v) =
      wardDecomposition hs w ((8375 / 8 : ℂ) • v.1, (325 / 8 : ℂ) • v.2.1, (-3 / 8 : ℂ) • v.2.2) := by
  unfold mixedOperator
  simpa only [one_smul, show (2 / 25 : ℂ) * τ + -3 / 8 = 8375 / 8 by norm_num,
    show (1 : ℂ) * 41 + -3 / 8 = 325 / 8 by norm_num] using
      ward_block_action hs w (2 / 25) 1 (-3 / 8) v

private theorem jacobi_block_action (v : P × R × (commonKernel B D)) :
    (jacobiOperator hn t B D) (wardDecomposition hs w v) =
      wardDecomposition hs w ((-48175 / 4 : ℂ) • v.1, (325 / 8 : ℂ) • v.2.1, (-3 / 8 : ℂ) • v.2.2) := by
  unfold jacobiOperator
  simpa only [one_smul, show (-23 / 25 : ℂ) * τ + -3 / 8 = -48175 / 4 by norm_num,
    show (1 : ℂ) * 41 + -3 / 8 = 325 / 8 by norm_num] using
      ward_block_action hs w (-23 / 25) 1 (-3 / 8) v

omit hs w [FiniteDimensional ℂ P] in
private theorem smul_eq_smul_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (d μ : ℂ) (x : M) :
    d • x = μ • x ↔ d = μ ∨ x = 0 := by
  calc
    d • x = μ • x ↔ (d - μ) • x = 0 := by rw [sub_smul, sub_eq_zero]
    _ ↔ _ := by rw [smul_eq_zero, sub_eq_zero]

private theorem diagonal_eigenspaces (T : Module.End ℂ E) (a b c : ℂ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : ∀ v : P × R × (commonKernel B D), T (wardDecomposition hs w v) =
      wardDecomposition hs w (a • v.1, b • v.2.1, c • v.2.2)) :
    T.eigenspace a = LinearMap.range (exteriorAdjoint hn s B) ∧
      T.eigenspace b = LinearMap.range (exteriorAdjoint hn t D) ∧ T.eigenspace c = commonKernel B D ∧
        ∀ μ : ℂ, μ ≠ a → μ ≠ b → μ ≠ c → T.eigenspace μ = ⊥ := by
  have coords (u : E) (μ : ℂ) :
      u ∈ T.eigenspace μ ↔
        (a = μ ∨ ((wardDecomposition hs w).symm u).1 = 0) ∧
        (b = μ ∨ ((wardDecomposition hs w).symm u).2.1 = 0) ∧
        (c = μ ∨ ((wardDecomposition hs w).symm u).2.2 = 0) := by
    obtain ⟨v, rfl⟩ := (wardDecomposition hs w).surjective u
    rw [LinearEquiv.symm_apply_apply, Module.End.mem_eigenspace_iff, hT, ← map_smul,
      (wardDecomposition hs w).injective.eq_iff]
    rcases v with ⟨p, r, k⟩
    simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_smul_iff]
  have coordB (p : P) : wardDecomposition hs w (p, 0, 0) = (exteriorAdjoint hn s B) p := by
    simp [wardDecomposition_apply]
  have coordD (r : R) : wardDecomposition hs w (0, r, 0) = (exteriorAdjoint hn t D) r := by
    simp [wardDecomposition_apply]
  have coordK (k : (commonKernel B D)) : wardDecomposition hs w (0, 0, k) = k := by
    simp [wardDecomposition_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u
    rw [coords]
    simp only [true_or, hab.symm, hac.symm, false_or, true_and]
    constructor
    · obtain ⟨⟨p, r, k⟩, rfl⟩ := (wardDecomposition hs w).surjective u
      intro h
      simp only [LinearEquiv.symm_apply_apply] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p, (coordB p).symm⟩
    · rintro ⟨p, rfl⟩
      rw [← coordB, LinearEquiv.symm_apply_apply]
      exact ⟨rfl, rfl⟩
  · ext u
    rw [coords]
    simp only [true_or, hab, hbc.symm, false_or, true_and]
    constructor
    · obtain ⟨⟨p, r, k⟩, rfl⟩ := (wardDecomposition hs w).surjective u
      intro h
      simp only [LinearEquiv.symm_apply_apply] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, (coordD r).symm⟩
    · rintro ⟨r, rfl⟩
      rw [← coordD, LinearEquiv.symm_apply_apply]
      exact ⟨rfl, rfl⟩
  · ext u
    rw [coords]
    simp only [true_or, hac, hbc, false_or, and_true]
    constructor
    · obtain ⟨⟨p, r, k⟩, rfl⟩ := (wardDecomposition hs w).surjective u
      intro h
      simp only [LinearEquiv.symm_apply_apply] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [coordK]
      exact k.property
    · intro hu
      have hu' : wardDecomposition hs w (0, 0, ⟨u, hu⟩) = u := coordK ⟨u, hu⟩
      rw [← hu', LinearEquiv.symm_apply_apply]
      exact ⟨rfl, rfl⟩
  · intro μ ha hb hc
    ext u
    obtain ⟨⟨p, r, k⟩, rfl⟩ := (wardDecomposition hs w).surjective u
    rw [coords, LinearEquiv.symm_apply_apply, Submodule.mem_bot,
      ← map_zero (wardDecomposition hs w), (wardDecomposition hs w).injective.eq_iff]
    simpa only [ha.symm, hb.symm, hc.symm, false_or, Prod.mk_eq_zero]

/-- The three mixed eigenspaces and the exclusion of every other eigenvalue. -/
theorem mixed_eigenspaces :
    (mixedOperator hn t B D).eigenspace (8375 / 8 : ℂ) = LinearMap.range (exteriorAdjoint hn s B) ∧
    (mixedOperator hn t B D).eigenspace (325 / 8 : ℂ) = LinearMap.range (exteriorAdjoint hn t D) ∧
    (mixedOperator hn t B D).eigenspace (-3 / 8 : ℂ) = (commonKernel B D) ∧
    ∀ μ : ℂ, μ ≠ 8375 / 8 → μ ≠ 325 / 8 → μ ≠ -3 / 8 →
      (mixedOperator hn t B D).eigenspace μ = ⊥ :=
  diagonal_eigenspaces hs w _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (mixed_block_action hs w)

/-- The same complementary spaces diagonalize the Jacobi operator. -/
theorem jacobi_eigenspaces :
    (jacobiOperator hn t B D).eigenspace (-48175 / 4 : ℂ) = LinearMap.range (exteriorAdjoint hn s B) ∧
    (jacobiOperator hn t B D).eigenspace (325 / 8 : ℂ) = LinearMap.range (exteriorAdjoint hn t D) ∧
    (jacobiOperator hn t B D).eigenspace (-3 / 8 : ℂ) = (commonKernel B D) ∧
    ∀ μ : ℂ, μ ≠ -48175 / 4 → μ ≠ 325 / 8 → μ ≠ -3 / 8 →
      (jacobiOperator hn t B D).eigenspace μ = ⊥ :=
  diagonal_eigenspaces hs w _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (jacobi_block_action hs w)

/-- The normalized Jacobi four-form operator recovers the bracket Gram by spectral interpolation. -/
theorem bracketGram_eq_jacobiFourForm_polynomial :
    bracketGram hn B = (8 / 88941 : ℂ) •
      ((-jacobiOperator hn t B D) + (325 / 8 : ℂ) • LinearMap.id).comp
        ((-jacobiOperator hn t B D) - (3 / 8 : ℂ) • LinearMap.id) := by
  let F := -jacobiOperator hn t B D
  have hplus : F + (325 / 8 : ℂ) • LinearMap.id =
      (23 / 25 : ℂ) • bracketGram hn B - weightFiveGram hn t D +
        (41 : ℂ) • LinearMap.id := by
    dsimp only [F, jacobiOperator]
    module
  have hminus : F - (3 / 8 : ℂ) • LinearMap.id =
      (23 / 25 : ℂ) • bracketGram hn B - weightFiveGram hn t D := by
    dsimp only [F, jacobiOperator]
    module
  have hK (u : E) : bracketGram hn B (bracketGram hn B u) = τ • bracketGram hn B u := by
    simp only [bracketGram, LinearMap.comp_apply, bracket_adjoint w, map_smul]
  have hL (u : E) :
      weightFiveGram hn t D (weightFiveGram hn t D u) = (41 : ℂ) • weightFiveGram hn t D u := by
    simp only [weightFiveGram, LinearMap.comp_apply, weightFive_adjoint w, map_smul]
  have hKL (u : E) : bracketGram hn B (weightFiveGram hn t D u) = 0 := by
    simp only [bracketGram, weightFiveGram, LinearMap.comp_apply, reverse_mixed_adjoint hs w, map_zero]
  have hLK (u : E) : weightFiveGram hn t D (bracketGram hn B u) = 0 := by
    simp only [bracketGram, weightFiveGram, LinearMap.comp_apply, mixed_adjoint w, map_zero]
  change bracketGram hn B = (8 / 88941 : ℂ) •
    (F + (325 / 8 : ℂ) • LinearMap.id).comp (F - (3 / 8 : ℂ) • LinearMap.id)
  rw [hplus, hminus]
  apply LinearMap.ext
  intro u
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, map_smul,
    hK, hL, hKL, hLK, smul_zero, sub_zero, zero_sub]
  module

omit hs in
/-- The weight-five map is split surjective, with right inverse D*/41. -/
theorem weightFive_rightInverse :
    Function.RightInverse ((41 : ℂ)⁻¹ • (exteriorAdjoint hn t D)) D := by
  intro r
  change D ((41 : ℂ)⁻¹ • (exteriorAdjoint hn t D) r) = r
  rw [map_smul, weightFive_adjoint w]
  module

/-- The common eigenspace dimensions of the mixed and Jacobi operators. -/
theorem ward_eigenspace_dimensions [FiniteDimensional ℂ R] :
    Module.finrank ℂ (LinearMap.range (exteriorAdjoint hn s B)) = Module.finrank ℂ P ∧
    Module.finrank ℂ (LinearMap.range (exteriorAdjoint hn t D)) = Module.finrank ℂ R ∧
    Module.finrank ℂ (commonKernel B D) =
      (Module.finrank ℂ P).choose 2 - Module.finrank ℂ P - Module.finrank ℂ R := by
  have injB : Function.Injective (exteriorAdjoint hn s B) := by
    intro p q hpq
    have h := congrArg B hpq
    rw [bracket_adjoint w, bracket_adjoint w] at h
    exact smul_right_injective P (by norm_num : τ ≠ 0) h
  have injD : Function.Injective (exteriorAdjoint hn t D) := by
    intro r z hrz
    have h := congrArg D hrz
    rw [weightFive_adjoint w, weightFive_adjoint w] at h
    exact smul_right_injective R (by norm_num : (41 : ℂ) ≠ 0) h
  refine ⟨LinearMap.finrank_range_of_inj injB, LinearMap.finrank_range_of_inj injD, ?_⟩
  have h := (wardDecomposition hs w).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, exteriorPower.finrank_eq] at h
  omega

omit hs w [FiniteDimensional ℂ P] in
private theorem injective_of_zero_eigenspace (T : Module.End ℂ E)
    (h : T.eigenspace 0 = ⊥) : Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  simpa [Module.End.eigenspace_def] using h

/-- The Jacobi defect is injective and has rank dim Λ²P. The commutator map
is injective as well. -/
theorem jacobi_full_rank (hp : ModePairings ope t) :
    Function.Injective (commutator ope.primaryAction) ∧ Function.Injective ope.jacobiDefect ∧
      Module.finrank ℂ (LinearMap.range ope.jacobiDefect) = (Module.finrank ℂ P).choose 2 := by
  obtain ⟨hm, hj, _⟩ := operator_factorizations ope hn t hs hp
  have hinjPhi : Function.Injective (-W s) := fun _ _ h => W_injective s hn (neg_injective h)
  have hQ := injective_of_zero_eigenspace (mixedOperator hn t B D)
    ((mixed_eigenspaces hs w).2.2.2 0 (by norm_num) (by norm_num) (by norm_num))
  have hJ := injective_of_zero_eigenspace (jacobiOperator hn t B D)
    ((jacobi_eigenspaces hs w).2.2.2 0 (by norm_num) (by norm_num) (by norm_num))
  have hi : Function.Injective ope.jacobiDefect := by
    rw [hj]
    exact hinjPhi.comp hJ
  refine ⟨?_, hi, ?_⟩
  · rw [hm]
    exact hinjPhi.comp hQ
  · rw [LinearMap.finrank_range_of_inj hi, exteriorPower.finrank_eq]

/-- The exact Jacobi rank at the weight-three multiplicity of the extremal c=48 character. -/
theorem jacobi_full_rank_c48 (hp : ModePairings ope t) (hd : Module.finrank ℂ P = 42987519) :
    Module.finrank ℂ (LinearMap.range ope.jacobiDefect) = 923963373393921 := by
  rw [(jacobi_full_rank ope hs w hp).2.2, hd, Nat.choose_two_right]

omit w

open Module in
private theorem trace_mixed_eq_trace_bracket (hp : ModePairings ope t) :
    LinearMap.trace ℂ E (mixedOperator hn t B D) = LinearMap.trace ℂ E (bracketGram hn B) := by
  classical
  let G := s.exteriorPower 2
  have diagonal (a b : P) :
      G (mixedOperator hn t B D (wedge a b)) (wedge a b) =
        G (bracketGram hn B (wedge a b)) (wedge a b) := by
    have hq := LinearMap.congr_fun (operator_factorizations ope hn t hs hp).1 (wedge a b)
    have hpair := congrArg (fun T : Module.End ℂ P => s (T a) b) hq
    change s (commutator ope.primaryAction (wedge a b) a) b =
      s (-W s ((mixedOperator hn t B D) (wedge a b)) a) b at hpair
    simp only [map_neg, LinearMap.neg_apply, W_pairing, neg_neg, commutator_wedge,
      LinearMap.sub_apply, Module.End.mul_apply] at hpair
    have haa : ope.primaryAction a a = 0 := by
      rw [ope.primaryAction_apply]
      have hw : wedge a a = 0 :=
        (exteriorPower.ιMulti ℂ 2).map_eq_zero_of_eq ![a, a]
          (i := (0 : Fin 2)) (j := 1) rfl (by decide)
      rw [hw, map_zero]
    have hba : ope.primaryAction b a = -B (wedge a b) := by
      rw [ope.primaryAction_apply, LocalOPE.wedge_swap, map_neg]
    have skew (p x y : P) : s (ope.primaryAction p x) y = -s (ope.primaryAction p y) x := by
      rw [hp.bracket, hp.bracket, LocalOPE.wedge_swap x y]
      simp
    rw [hba, haa, map_zero, sub_zero, map_neg, map_neg, LinearMap.neg_apply,
      skew a, neg_neg, ope.primaryAction_apply] at hpair
    rw [← hpair]
    exact (exteriorAdjoint_pairing hn s B _ _).symm
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (BilinForm.isSymm_iff.mp hs)
  let e := b.exteriorPower 2
  have basis_wedge (i : Set.powersetCard (Fin (finrank ℂ P)) 2) :
      e i = wedge (b (Set.powersetCard.ofFinEmbEquiv.symm i 0))
        (b (Set.powersetCard.ofFinEmbEquiv.symm i 1)) := by
    rw [show e i = exteriorPower.ιMulti_family ℂ 2 b i from exteriorPower.basis_apply _ _ _ _]
    rfl
  have ortho {i j : Set.powersetCard (Fin (finrank ℂ P)) 2} (hij : i ≠ j) : G (e i) (e j) = 0 := by
    change s.exteriorPower 2 (b.exteriorPower 2 i) (b.exteriorPower 2 j) = 0
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, determinant_pairing]
    obtain ⟨x, hx, hy⟩ := Set.powersetCard.exists_mem_notMem_iff_ne i j |>.mp hij
    obtain ⟨l, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem i x).mpr hx
    apply Matrix.det_eq_zero_of_column_eq_zero l
    intro k
    apply hb
    intro h
    apply hy
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem j _).mp ⟨k, h.symm⟩
  have self_ne (i : Set.powersetCard (Fin (finrank ℂ P)) 2) : G (e i) (e i) ≠ 0 := by
    intro h
    have hz : G (e i) = 0 := by
      apply e.ext
      intro j
      by_cases hij : i = j
      · subst j
        exact h
      · exact ortho hij
    have hinj := (s.bijective_exteriorPower 2 (s.toDual hn).bijective).injective
    exact e.ne_zero i (hinj (hz.trans (map_zero G).symm))
  rw [LinearMap.trace_eq_matrix_trace ℂ e, LinearMap.trace_eq_matrix_trace ℂ e]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have coord : G.flip (e i) = G (e i) (e i) • e.coord i := by
    apply e.ext
    intro j
    by_cases hji : j = i
    · subst j
      simp
    · simpa [hji, eq_comm, Module.Basis.coord_apply, Finsupp.single_apply] using
        (ortho hji)
  have hdiag : G ((mixedOperator hn t B D) (e i)) (e i) = G ((bracketGram hn B) (e i)) (e i) := by
    rw [basis_wedge]
    exact diagonal _ _
  change G.flip (e i) ((mixedOperator hn t B D) (e i)) = G.flip (e i) ((bracketGram hn B) (e i)) at hdiag
  rw [coord, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hdiag
  exact mul_left_cancel₀ (self_ne i) hdiag

/-- The diagonal commutator contraction determines the trace of D*D from BB*. -/
theorem weightFiveGram_trace (hp : ModePairings ope t)
    (hBB : B.comp (exteriorAdjoint hn s B) = τ • LinearMap.id) :
    LinearMap.trace ℂ E (weightFiveGram hn t D) = (3 / 8 : ℂ) * ((Module.finrank ℂ P).choose 2 : ℕ) +
      (23 / 25 : ℂ) * τ * (Module.finrank ℂ P : ℂ) := by
  have htrC : LinearMap.trace ℂ E (bracketGram hn B) = τ * (Module.finrank ℂ P : ℂ) := by
    rw [bracketGram, LinearMap.trace_comp_comm', hBB, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htrace := trace_mixed_eq_trace_bracket (hn := hn) ope hs hp
  simp only [mixedOperator, map_add, map_smul, smul_eq_mul, htrC, LinearMap.trace_id,
    exteriorPower.finrank_eq] at htrace
  linear_combination htrace

/-- If DD* is scalar, its trace fixes that scalar at the extremal character dimensions. -/
theorem weightFive_scalar_c48 [FiniteDimensional ℂ R] (hp : ModePairings ope t)
    (hBB : B.comp (exteriorAdjoint hn s B) = τ • LinearMap.id) (δ : ℂ)
    (hDD : D.comp (exteriorAdjoint hn t D) = δ • LinearMap.id)
    (hd : Module.finrank ℂ P = 42987519) (hr : Module.finrank ℂ R = 8463511703277) :
    LinearMap.trace ℂ E (weightFiveGram hn t D) = 347003979834357 ∧ δ = 41 := by
  have htr := weightFiveGram_trace ope hs hp hBB
  rw [hd, Nat.choose_two_right] at htr
  have hnum : LinearMap.trace ℂ E (weightFiveGram hn t D) = 347003979834357 := by
    convert htr using 1 <;> norm_num
  have hcycle := hnum
  rw [weightFiveGram, LinearMap.trace_comp_comm', hDD, map_smul, LinearMap.trace_id,
    smul_eq_mul, hr] at hcycle
  exact ⟨hnum, by linear_combination (norm := ring_nf) hcycle / 8463511703277⟩

#print axioms operator_factorizations
#print axioms mixed_eigenspaces
#print axioms jacobi_eigenspaces
#print axioms bracketGram_eq_jacobiFourForm_polynomial
#print axioms ward_eigenspace_dimensions
#print axioms jacobi_full_rank_c48
#print axioms weightFive_scalar_c48

end Pairing

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
