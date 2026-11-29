/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed primary OPE and the rank of the weight-three Jacobi defect at central charge 48. -/

import D5.S3.VertexAlgebra.StateField.BorcherdsPermutations
import D5.S3.VertexAlgebra.LatticeActualVertexAlgebra
import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import OmegaBuild.Commands

/-! The mixed weight-three and weight-five primary identity uses ordinary modes.
Its conformal input consists of local OPE decompositions and projection laws.
The commutator and normal product are specialized from the bundled Borcherds
identity. The character multiplicities are inputs to the numerical corollary. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators Matrix VertexOperator

noncomputable section

variable {V P Q R : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]

/-- The exterior product of two vectors. -/
def wedge (a b : P) : (⋀[ℂ]^2 P) := exteriorPower.ιMulti ℂ 2 ![a, b]

/-- Linear maps on the exterior square are determined by decomposable wedges. -/
theorem wedge_ext {N : Type*} [AddCommGroup N] [Module ℂ N]
    {f g : (⋀[ℂ]^2 P) →ₗ[ℂ] N} (h : ∀ a b, f (wedge a b) = g (wedge a b)) : f = g := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hv : ![v 0, v 1] = v := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simpa only [wedge, hv, LinearMap.compAlternatingMap_apply] using h (v 0) (v 1)

/-- Extend a bilinear alternating map to the exterior square. -/
def exteriorSquareLift {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : P →ₗ[ℂ] P →ₗ[ℂ] N) (h : ∀ a, f a a = 0) : (⋀[ℂ]^2 P) →ₗ[ℂ] N :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => f (v 0) (v 1)
      map_update_add' := by
        intro _ v i x y
        fin_cases i <;> simp [LinearMap.add_apply]
      map_update_smul' := by
        intro _ v i c x
        fin_cases i <;> simp [LinearMap.smul_apply]
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        fin_cases i <;> fin_cases j <;> simp_all }

@[simp] theorem exteriorSquareLift_wedge {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : P →ₗ[ℂ] P →ₗ[ℂ] N) (h : ∀ a, f a a = 0) (a b : P) :
    exteriorSquareLift f h (wedge a b) = f a b := by
  rw [wedge, exteriorSquareLift, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private def endCommutator : Module.End ℂ P →ₗ[ℂ] Module.End ℂ P →ₗ[ℂ] Module.End ℂ P :=
  LinearMap.mul ℂ _ - (LinearMap.mul ℂ _).flip

/-- The commutator of the projected weight-three modes on the exterior square. -/
def commutator (A : P →ₗ[ℂ] Module.End ℂ P) : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P :=
  exteriorSquareLift ((endCommutator.compl₂ A).comp A) (by
    intro a
    change A a * A a - A a * A a = 0
    exact sub_self _)

/-- Evaluate the exterior-square commutator on a decomposable wedge. -/
@[simp] theorem commutator_wedge (A : P →ₗ[ℂ] Module.End ℂ P) (a b : P) :
    commutator A (wedge a b) = A a * A b - A b * A a := by
  rw [commutator, exteriorSquareLift_wedge]
  rfl

/-- The operator x ↦ s(b,x)a − s(a,x)b on a decomposable exterior product. -/
def W (s : LinearMap.BilinForm ℂ P) : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P :=
  let f := (LinearMap.smulRightₗ (R := ℂ) (M := P) (M₂ := P)).comp s
  exteriorSquareLift (f.flip - f) (by
    intro a
    change f a a - f a a = 0
    exact sub_self _)

@[simp] theorem W_wedge_apply (s : LinearMap.BilinForm ℂ P) (a b x : P) :
    W s (wedge a b) x = s b x • a - s a x • b := by
  rw [W, exteriorSquareLift_wedge]
  rfl

/-- Pairing the image of W with s recovers the negative determinant form. -/
theorem W_pairing (s : LinearMap.BilinForm ℂ P) (u : ⋀[ℂ]^2 P) (x y : P) :
    s (W s u x) y = -s.exteriorPower 2 u (wedge x y) := by
  have pair (x y : P) :
      ((s.flip y).comp ((LinearMap.applyₗ (R := ℂ)) x)).comp (W s) =
        -((s.exteriorPower 2).flip (wedge x y)) := by
    apply wedge_ext
    intro a b
    change s (W s (wedge a b) x) y = -s.exteriorPower 2 (wedge a b) (wedge x y)
    rw [W_wedge_apply, wedge, wedge, LinearMap.BilinForm.exteriorPower,
      LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.of_apply, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  exact LinearMap.congr_fun (pair x y) u

/-- A nondegenerate pairing makes the exterior-square map W injective. -/
theorem W_injective [FiniteDimensional ℂ P] (s : LinearMap.BilinForm ℂ P)
    (hs : s.Nondegenerate) : Function.Injective (W s) := by
  have hs' : Function.Bijective s := (s.toDual hs).bijective
  intro u v huv
  apply (s.bijective_exteriorPower 2 hs').injective
  apply wedge_ext
  intro x y
  have h : s (W s u x) y = s (W s v x) y :=
    congrArg (fun T : Module.End ℂ P => s (T x) y) huv
  rw [W_pairing, W_pairing] at h
  exact neg_injective h

variable (F : StateFieldVertexAlgebra V)

local notation "μ" => modesOfStateField F.stateField
local notation "∂" => F.translation

/-- The raw weight-three self-OPE commutator, with its three Borcherds terms. -/
private theorem mode_two_commutator (a b x : V) :
    μ 2 a (μ 2 b x) - μ 2 b (μ 2 a x) =
      μ 4 (μ 0 a b) x + (2 : ℂ) • μ 3 (μ 1 a b) x + μ 2 (μ 2 a b) x := by
  have h := (F.borcherds a b x 2 2 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial 2 j • μ (2 + 2 - j) (μ (0 + j) a b) x) =
    ∑ᶠ j : ℕ, (((-1 : ℂ)^j) * integerBinomial 0 j) •
      (μ (2 + 0 - j) a (μ (2 + j) b x) - epsilon 0 •
        μ (2 + 0 - j) b (μ (2 + j) a x)) at h
  have sumThree : (∑ᶠ j : ℕ, integerBinomial 2 j • μ (2 + 2 - j) (μ (0 + j) a b) x) =
      ∑ j ∈ Finset.range 3, integerBinomial 2 j • μ (2 + 2 - j) (μ (0 + j) a b) x := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hout
    have hj' : 2 < j := Nat.le_of_not_gt (fun hlt => hout (Finset.mem_range.mpr hlt))
    have hz : integerBinomial 2 j = 0 := by
      unfold integerBinomial
      change ((Ring.choose ((2 : ℕ) : ℤ) j : ℤ) : ℂ) = 0
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hj']
      norm_num
    exact hj (by simp [hz])
  rw [sumThree, finsum_eq_single _ 0] at h
  · have choose22 : Ring.choose (2 : ℤ) 2 = 1 := by decide
    norm_num [integerBinomial, epsilon, Finset.sum_range_succ, choose22] at h
    simpa only [zero_add] using h.symm
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]

/-- Local conformal input for the mixed OPE. The maps iP, iQ, and iR
include the primaries of weights 3, 4, and 5. The map π projects onto weight-three
primaries. The weight-three vacuum descendant is L₋₃𝟙.
The final two fields are projected vanishing terms of the normal product
(L₋₂a)₄ on weight-three primaries. -/
structure LocalOPE (s : LinearMap.BilinForm ℂ P)
    (B : (⋀[ℂ]^2 P) →ₗ[ℂ] P) (D : (⋀[ℂ]^2 P) →ₗ[ℂ] R) where
  iP : P →ₗ[ℂ] V
  iQ : Q →ₗ[ℂ] V
  iR : R →ₗ[ℂ] V
  π : V →ₗ[ℂ] P
  conformal : V
  C : P →ₗ[ℂ] P →ₗ[ℂ] Q
  project_primary : ∀ a, π (iP a) = a
  project_vacuum : π (μ (-2) conformal F.vacuum) = 0
  ope_two : ∀ a b, μ 2 (iP a) (iP b) =
    iP (B (wedge a b)) - (s a b / 16) • μ (-2) conformal F.vacuum
  ope_one : ∀ a b, μ 1 (iP a) (iP b) =
    iQ (C a b) + (1 / 2 : ℂ) • ∂ (iP (B (wedge a b))) +
      s a b • ((-(69 / 2096) : ℂ) • μ (-3) conformal F.vacuum -
        (1 / 131 : ℂ) • μ (-1) conformal (μ (-1) conformal F.vacuum))
  ope_zero : ∀ a b, μ 0 (iP a) (iP b) =
    iR (D (wedge a b)) + (1 / 2 : ℂ) • ∂ (iQ (C a b)) +
      (8 / 75 : ℂ) • μ (-1) conformal (iP (B (wedge a b))) +
      (3 / 25 : ℂ) • ∂ (∂ (iP (B (wedge a b)))) +
      s a b • ((-(23 / 1048) : ℂ) • μ (-4) conformal F.vacuum -
        (1 / 131 : ℂ) • μ (-2) conformal (μ (-1) conformal F.vacuum))
  primary_commutator_vacuum : ∀ a,
    μ (-2) conformal (μ 2 (iP a) F.vacuum) -
      μ 2 (iP a) (μ (-2) conformal F.vacuum) = (-6 : ℂ) • μ (-1) (iP a) F.vacuum
  translation_mode : ∀ (n : ℤ) (v x : V), μ n (∂ v) x = -(n : ℂ) • μ (n - 1) v x
  conformal_translation : ∀ x, μ 0 conformal (iP x) = ∂ (iP x)
  conformal_weight : ∀ x, μ 1 conformal (iP x) = (3 : ℂ) • iP x
  project_translation : ∀ v, π (∂ v) = 0
  normal_left_zero : ∀ (a x : P) (j : ℕ),
    π (μ (-1 - j) conformal (μ (4 + j) (iP a) (iP x))) = 0
  normal_right_tail : ∀ (a x : P) (j : ℕ), 2 ≤ j →
    π (μ (3 - j) (iP a) (μ j conformal (iP x))) = 0

namespace LocalOPE

variable {F} {s : LinearMap.BilinForm ℂ P} {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
variable (H : LocalOPE (Q := Q) F s B D)

/-- The projected weight-three mode a₂ on the weight-three primaries. -/
def primaryAction : P →ₗ[ℂ] Module.End ℂ P :=
  (((μ 2).compr₂ H.π).compl₂ H.iP).comp H.iP

/-- The projected weight-five mode r₄ on the weight-three primaries. -/
def weightFiveAction : R →ₗ[ℂ] Module.End ℂ P :=
  (((μ 4).compr₂ H.π).compl₂ H.iP).comp H.iR

@[simp] theorem primaryAction_apply (a x : P) : H.primaryAction a x = B (wedge a x) := by
  change H.π (μ 2 (H.iP a) (H.iP x)) = _
  simp [H.ope_two, H.project_primary, H.project_vacuum]

/-- The Jacobi defect of the alternating primary product. -/
def jacobiDefect : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P :=
  commutator H.primaryAction - H.primaryAction.comp B

/-- The weight-three zero mode sends the grade-three vacuum descendant to
six times the corresponding primary state. -/
theorem mode_vacuum_descendant (a : P) :
    μ 2 (H.iP a) (μ (-2) H.conformal F.vacuum) = (6 : ℂ) • H.iP a := by
  have h := H.primary_commutator_vacuum a
  have hc : μ 2 (H.iP a) F.vacuum = 0 := F.creativity _ _ (by norm_num)
  have hv : μ (-1) (H.iP a) F.vacuum = H.iP a := F.creation _
  rw [hc, hv, map_zero, zero_sub, neg_smul] at h
  exact neg_injective h

private theorem project_mode_composition (a b x : P) :
    H.π (μ 2 (H.iP a) (μ 2 (H.iP b) (H.iP x))) =
      H.primaryAction a (H.primaryAction b x) - (3 / 8 : ℂ) • (s b x • a) := by
  rw [H.ope_two b x, map_sub, map_smul, map_sub, map_smul, H.mode_vacuum_descendant,
    map_smul, H.project_primary, H.primaryAction_apply b x]
  change H.primaryAction a (B (wedge b x)) - _ = _
  module

private theorem project_normal_product (a x : P) :
    H.π (μ 4 (μ (-1) H.conformal (H.iP a)) (H.iP x)) =
      (6 : ℂ) • H.primaryAction a x := by
  have h := F.borcherds H.conformal (H.iP a) (H.iP x) 0 4 (-1)
  let first (j : ℕ) := μ (-1 - j) H.conformal (μ (4 + j) (H.iP a) (H.iP x))
  let second (j : ℕ) := μ (3 - j) (H.iP a) (μ j H.conformal (H.iP x))
  let weight (j : ℕ) := (-1 : ℂ)^j * integerBinomial (-1) j
  have raw := h.2.2.2
  change (∑ᶠ j : ℕ, integerBinomial 0 j •
      μ (0 + 4 - j) (μ (-1 + j) H.conformal (H.iP a)) (H.iP x)) =
    ∑ᶠ j : ℕ, weight j •
      (μ (0 + (-1) - j) H.conformal (μ (4 + j) (H.iP a) (H.iP x)) -
        epsilon (-1) • μ (4 + (-1) - j) (H.iP a) (μ (0 + j) H.conformal (H.iP x))) at raw
  have hsum : (∑ᶠ j : ℕ, integerBinomial 0 j •
      μ (4 - j) (μ (-1 + j) H.conformal (H.iP a)) (H.iP x)) =
        ∑ᶠ j : ℕ, weight j • (first j + second j) := by
    simpa only [first, second, weight, zero_add, show (4 : ℤ) + -1 = 3 by decide,
      show epsilon (-1) = -1 by norm_num [epsilon], neg_one_smul, sub_neg_eq_add]
      using raw
  rw [finsum_eq_single _ 0 (fun j hj => by
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)])] at hsum
  have finite : Function.HasFiniteSupport (fun j => weight j • (first j + second j)) := by
    have hfinite := h.2.1.sub h.2.2.1
    change Function.HasFiniteSupport (fun j : ℕ =>
      weight j • μ (0 + (-1) - j) H.conformal (μ (4 + j) (H.iP a) (H.iP x)) -
      weight j • (epsilon (-1) • μ (4 + (-1) - j) (H.iP a)
        (μ (0 + j) H.conformal (H.iP x)))) at hfinite
    simpa only [first, second, ← smul_sub, zero_add,
      show (4 : ℤ) + -1 = 3 by decide, show epsilon (-1) = -1 by norm_num [epsilon],
      neg_one_smul, sub_neg_eq_add] using hfinite
  have hh := congrArg H.π hsum
  rw [map_finsum H.π finite, finsum_eq_sum_of_support_subset _ (s := Finset.range 2)] at hh
  · have hc := congrArg H.π (congrArg (fun m : Module.End ℂ V => m (H.iP x))
      (F.covariance (H.iP a) 3))
    change H.π (∂ (μ 3 (H.iP a) (H.iP x)) - μ 3 (H.iP a) (∂ (H.iP x))) =
      H.π ((-((3 : ℤ) : ℂ)) • μ (3 - 1) (H.iP a) (H.iP x)) at hc
    have hc' : H.π (μ 3 (H.iP a) (∂ (H.iP x))) =
        (3 : ℂ) • H.π (μ 2 (H.iP a) (H.iP x)) := by
      apply neg_injective
      simpa only [map_sub, map_smul, H.project_translation, zero_sub,
        show (3 : ℤ) - 1 = 2 by decide, neg_smul, map_neg, Int.cast_ofNat] using hc
    norm_num [Finset.sum_range_succ, first, second, weight, integerBinomial,
      Ring.choose_one_right, H.normal_left_zero, H.conformal_translation,
      H.conformal_weight, map_smul, hc'] at hh
    change _ = (6 : ℂ) • H.π (μ 2 (H.iP a) (H.iP x))
    linear_combination (norm := module) hh
  · intro j hj
    by_contra hout
    have htail : 2 ≤ j := Nat.le_of_not_gt (fun hlt => hout (Finset.mem_range.mpr hlt))
    exact hj (by simp [first, second, H.normal_left_zero, H.normal_right_tail a x j htail])

/-- Interchanging the two entries of a wedge negates it. -/
theorem wedge_swap (a b : P) : wedge b a = -wedge a b := by
  change exteriorPower.ιMulti ℂ 2 ![b, a] = -exteriorPower.ιMulti ℂ 2 ![a, b]
  have h := (exteriorPower.ιMulti ℂ 2 (M := P)).map_swap ![a, b]
    (i := (0 : Fin 2)) (j := 1) (by decide)
  rw [show ![a, b] ∘ Equiv.swap 0 1 = ![b, a] from
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)] at h
  exact h

/-- The mixed projected mode identity with both descendant corrections. -/
theorem mixed_primary_ope (hs : s.IsSymm) (a b : P) :
    H.weightFiveAction (D (wedge a b)) =
      H.primaryAction a * H.primaryAction b - H.primaryAction b * H.primaryAction a -
        (2 / 25 : ℂ) • H.primaryAction (B (wedge a b)) -
        (3 / 8 : ℂ) • W s (wedge a b) := by
  let u₄ := (-(69 / 2096) : ℂ) • μ (-3) H.conformal F.vacuum -
    (1 / 131 : ℂ) • μ (-1) H.conformal (μ (-1) H.conformal F.vacuum)
  let u₅ := (-(23 / 1048) : ℂ) • μ (-4) H.conformal F.vacuum -
    (1 / 131 : ℂ) • μ (-2) H.conformal (μ (-1) H.conformal F.vacuum)
  apply LinearMap.ext
  intro x
  have projected (a b : P) :
      H.primaryAction a (H.primaryAction b x) - H.primaryAction b (H.primaryAction a x) -
          (3 / 8 : ℂ) • (s b x • a - s a x • b) =
        H.weightFiveAction (D (wedge a b)) x +
          (2 / 25 : ℂ) • H.primaryAction (B (wedge a b)) x +
          s a b • (H.π (μ 4 u₅ (H.iP x)) + (2 : ℂ) • H.π (μ 3 u₄ (H.iP x)) -
            (1 / 16 : ℂ) • H.π (μ 2 (μ (-2) H.conformal F.vacuum) (H.iP x))) := by
    have h := congrArg H.π (mode_two_commutator F (H.iP a) (H.iP b) (H.iP x))
    simp only [map_add, map_sub, map_smul, H.project_mode_composition] at h
    rw [H.ope_zero, H.ope_one, H.ope_two] at h
    refold_let u₅ u₄ at h
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, H.translation_mode, H.project_normal_product,
      show (4 : ℤ) - 1 = 3 by decide, show (3 : ℤ) - 1 = 2 by decide] at h
    have proj₄ (r : R) : H.π (μ 4 (H.iR r) (H.iP x)) = H.weightFiveAction r x := rfl
    have proj₂ (p : P) : H.π (μ 2 (H.iP p) (H.iP x)) = H.primaryAction p x := rfl
    simp only [proj₄, proj₂, Int.cast_ofNat] at h
    linear_combination (norm := module) h
  have hab := projected a b
  have hba := projected b a
  simp only [wedge_swap a b, map_neg, LinearMap.neg_apply, hs.eq b a] at hba
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, W_wedge_apply]
  linear_combination (norm := module) (1 / 2 : ℂ) • hba - (1 / 2 : ℂ) • hab

/-- The mixed constraint as a linear map, expressed through the Jacobi defect. -/
theorem mixed_primary_factorization (hs : s.IsSymm) :
    (3 / 8 : ℂ) • W s =
      H.jacobiDefect + (23 / 25 : ℂ) • H.primaryAction.comp B +
        -(H.weightFiveAction.comp D) := by
  apply wedge_ext
  intro a b
  simp only [jacobiDefect, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, commutator_wedge]
  rw [H.mixed_primary_ope hs]
  module

/-- The rank defect forced by the mixed OPE and the nondegenerate pairing. -/
theorem jacobi_rank_bound [FiniteDimensional ℂ P] [FiniteDimensional ℂ R]
    (hs : s.IsSymm) (hn : s.Nondegenerate) :
    (Module.finrank ℂ P).choose 2 - Module.finrank ℂ P - Module.finrank ℂ R ≤
      Module.finrank ℂ (LinearMap.range H.jacobiDefect) := by
  have rankAdd (f g : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P) :
      Module.finrank ℂ (LinearMap.range (f + g)) ≤
        Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.range g) :=
    (Submodule.finrank_mono (LinearMap.range_add_le f g)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have rankB : Module.finrank ℂ
      (LinearMap.range ((23 / 25 : ℂ) • H.primaryAction.comp B)) ≤ Module.finrank ℂ P :=
    (Submodule.finrank_mono ((LinearMap.range_smul_le_range _ _).trans
      (LinearMap.range_comp_le_range _ _))).trans (LinearMap.finrank_range_le H.primaryAction)
  have rankD : Module.finrank ℂ (LinearMap.range (-(H.weightFiveAction.comp D))) ≤
      Module.finrank ℂ R := by
    rw [LinearMap.range_neg]
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      (LinearMap.finrank_range_le H.weightFiveAction)
  have rankW : Module.finrank ℂ (LinearMap.range ((3 / 8 : ℂ) • W s)) =
      (Module.finrank ℂ P).choose 2 := by
    rw [LinearMap.range_smul _ _ (by norm_num), LinearMap.finrank_range_of_inj (W_injective s hn),
      exteriorPower.finrank_eq]
  rw [H.mixed_primary_factorization hs] at rankW
  have h := (rankAdd _ _).trans
    (Nat.add_le_add ((rankAdd H.jacobiDefect _).trans (Nat.add_le_add_left rankB _)) rankD)
  rw [rankW] at h
  omega

/-- The obstruction at the primary multiplicities of the extremal c = 48 character. -/
theorem jacobi_rank_c48 [FiniteDimensional ℂ P] [FiniteDimensional ℂ R]
    (hs : s.IsSymm) (hn : s.Nondegenerate)
    (hp : Module.finrank ℂ P = 42987519) (hr : Module.finrank ℂ R = 8463511703277) :
    915499818703125 ≤ Module.finrank ℂ (LinearMap.range H.jacobiDefect) := by
  have h := H.jacobi_rank_bound hs hn
  rw [hp, hr] at h
  have hnum : (42987519 : ℕ).choose 2 - 42987519 - 8463511703277 = 915499818703125 := by
    rw [Nat.choose_two_right]
  rwa [hnum] at h

#print axioms mixed_primary_ope
#print axioms mixed_primary_factorization
#print axioms jacobi_rank_bound
#print axioms jacobi_rank_c48

end LocalOPE

#print axioms W_injective

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
