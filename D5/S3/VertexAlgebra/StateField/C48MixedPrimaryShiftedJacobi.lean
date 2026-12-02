/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MixedPrimaryShiftedJacobi
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The shifted Borcherds coefficient factors the c=48 weight-five coupling through D. -/

import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
import D5.S3.VertexAlgebra.StateField.C48CasimirVacuumProjection
import D5.S3.VertexAlgebra.StateField.SkewSymmetry
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! The ordinary Borcherds coefficient (2,1,0), antisymmetrized on the
weight-three primaries and projected onto the weight-four primaries. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open C48CasimirVacuumProjection (primary_commutator translation_mode_of_conformal)
open C48VacuumWard (borcherds_iterate_zero)
open scoped BigOperators

noncomputable section

variable {V P Q R : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  {F : StateFieldVertexAlgebra V} {s : LinearMap.BilinForm ℂ P}
  {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}

local notation "μ" => modesOfStateField F.stateField
local notation "∂" => F.translation

variable (H : LocalOPE (Q := Q) F s B D) (π₄ : V →ₗ[ℂ] Q)

private theorem mode_two_one_commutator (a b x : V) :
    μ 2 a (μ 1 b x) - μ 1 b (μ 2 a x) =
      μ 3 (μ 0 a b) x + (2 : ℂ) • μ 2 (μ 1 a b) x + μ 1 (μ 2 a b) x := by
  have raw := (F.borcherds a b x 2 1 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial 2 j • μ (2 + 1 - j) (μ (0 + j) a b) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ)^j * integerBinomial 0 j) •
      (μ (2 + 0 - j) a (μ (1 + j) b x) -
        epsilon 0 • μ (1 + 0 - j) b (μ (2 + j) a x)) at raw
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3), finsum_eq_single _ 0] at raw
  · have choose22 : Ring.choose (2 : ℤ) 2 = 1 := by decide
    norm_num [integerBinomial, epsilon, Finset.sum_range_succ, choose22] at raw
    exact raw.symm
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun h => hj ?_)
    have hz : Ring.choose (2 : ℤ) j = 0 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (show 2 < j by omega), Nat.cast_zero]
    simp [integerBinomial, hz]

private theorem mode_one_two_commutator (a b x : V) :
    μ 1 a (μ 2 b x) - μ 2 b (μ 1 a x) =
      μ 3 (μ 0 a b) x + μ 2 (μ 1 a b) x := by
  have raw := (F.borcherds a b x 1 2 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial 1 j • μ (1 + 2 - j) (μ (0 + j) a b) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ)^j * integerBinomial 0 j) •
      (μ (1 + 0 - j) a (μ (2 + j) b x) -
        epsilon 0 • μ (2 + 0 - j) b (μ (1 + j) a x)) at raw
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2), finsum_eq_single _ 0] at raw
  · norm_num [integerBinomial, epsilon, Finset.sum_range_succ] at raw
    exact raw.symm
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun h => hj ?_)
    have hz : Ring.choose (1 : ℤ) j = 0 := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (show 1 < j by omega), Nat.cast_zero]
    simp [integerBinomial, hz]

/-- The grade-four projection of the weight-three mode on a weight-four primary. -/
def shiftedAction : P →ₗ[ℂ] Q →ₗ[ℂ] Q :=
  (((μ 2).compr₂ π₄).compl₂ H.iQ).comp H.iP

/-- The grade-four projection of the weight-five mode on a weight-three primary. -/
def shiftedWeightFiveAction : R →ₗ[ℂ] P →ₗ[ℂ] Q :=
  (((μ 3).compr₂ π₄).compl₂ H.iP).comp H.iR

variable
  (translate : F.translation = modesOfStateField F.stateField 0 H.conformal)
  (highest : ∀ (a : P) (m : ℤ), 0 < m →
    modesOfStateField F.stateField (m + 1) H.conformal (H.iP a) = 0)
  (project_primary : ∀ q, π₄ (H.iQ q) = q)
  (project_negative : ∀ (n : ℤ), n ≤ 0 →
    ∀ v, π₄ (modesOfStateField F.stateField n H.conformal v) = 0)

include translate highest in
private theorem primary_vacuum_modes (a : P) :
    μ 2 (H.iP a) (μ (-3) H.conformal F.vacuum) = (8 : ℂ) • ∂ (H.iP a) ∧
    μ 2 (H.iP a) (μ (-1) H.conformal (μ (-1) H.conformal F.vacuum)) =
      (8 : ℂ) • ∂ (H.iP a) ∧
    μ 1 (H.iP a) (μ (-2) H.conformal F.vacuum) = (5 : ℂ) • ∂ (H.iP a) := by
  have ward := primary_commutator (translation_mode_of_conformal translate)
    (H.conformal_translation a) (h := 3) (H.conformal_weight a) (highest a)
  have creative (j : ℤ) (hj : 0 ≤ j) : μ j (H.iP a) F.vacuum = 0 :=
    F.creativity _ _ hj
  have creationMinusTwo : μ (-2) (H.iP a) F.vacuum = ∂ (H.iP a) := by
    have h := translation_mode_of_conformal translate (-1) (H.iP a) F.vacuum
    norm_num at h
    exact h.symm.trans (F.creation _)
  have move (m j : ℤ) (hj : 0 ≤ j) :
      μ j (H.iP a) (μ (m + 1) H.conformal F.vacuum) =
        -((((m + 1) * (3 - 1) - j : ℤ) : ℂ) • μ (m + j) (H.iP a) F.vacuum) := by
    have h := ward m j F.vacuum
    rw [creative j hj, map_zero, zero_sub] at h
    simpa only [neg_neg] using congrArg Neg.neg h
  have onConformal : μ 0 (H.iP a) (μ (-1) H.conformal F.vacuum) =
      (2 : ℂ) • ∂ (H.iP a) := by
    simpa [creationMinusTwo, ← neg_smul] using move (-2) 0 (by norm_num)
  have vanishes : μ 2 (H.iP a) (μ (-1) H.conformal F.vacuum) = 0 := by
    simpa [creative 0 (by norm_num)] using move (-2) 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simpa [creationMinusTwo, ← neg_smul] using move (-4) 2 (by norm_num)
  · have h := ward (-2) 2 (μ (-1) H.conformal F.vacuum)
    norm_num at h
    rw [vanishes, map_zero, zero_sub, onConformal] at h
    linear_combination (norm := module) -h
  · simpa [creationMinusTwo, ← neg_smul] using move (-3) 1 (by norm_num)

include translate project_negative in
private theorem project_mode_translation (a x : V) :
    π₄ (μ 2 a (∂ x)) = (2 : ℂ) • π₄ (μ 1 a x) := by
  have h := congrArg (fun t : Module.End ℂ V => π₄ (t x)) (F.covariance a 2)
  change π₄ (∂ (μ 2 a x) - μ 2 a (∂ x)) =
    π₄ ((-((2 : ℤ) : ℂ)) • μ (2 - 1) a x) at h
  have hz : π₄ (∂ (μ 2 a x)) = 0 := by
    rw [translate, project_negative 0 le_rfl]
  change π₄ (∂ (μ 2 a x) - μ 2 a (∂ x)) = π₄ ((-2 : ℂ) • μ 1 a x) at h
  rw [map_sub, hz, zero_sub, map_smul, neg_smul] at h
  exact neg_injective h

include project_primary project_negative in
private theorem project_mode_one (a b : P) :
    π₄ (μ 1 (H.iP a) (H.iP b)) = H.C a b := by
  rw [H.ope_one, ← H.conformal_translation]
  simp only [map_add, map_sub, map_smul, project_primary, project_negative 0 le_rfl,
    project_negative (-3) (by norm_num), project_negative (-1) (by norm_num),
    smul_zero, sub_zero, add_zero]

include translate highest project_primary project_negative in
private theorem project_normal_product (a b : P) :
    π₄ (μ 3 (μ (-1) H.conformal (H.iP a)) (H.iP b)) = (5 : ℂ) • H.C a b := by
  let first (j : ℕ) := μ (-1 - j) H.conformal (μ (3 + j) (H.iP a) (H.iP b))
  let second (j : ℕ) := μ (2 - j) (H.iP a) (μ j H.conformal (H.iP b))
  let weight (j : ℕ) := (-1 : ℂ)^j * integerBinomial (-1) j
  have raw := borcherds_iterate_zero (F := F) H.conformal (H.iP a) (H.iP b) 3 (-1)
  have h : μ 3 (μ (-1) H.conformal (H.iP a)) (H.iP b) =
      ∑ᶠ j, weight j • (first j + second j) := by
    simpa only [first, second, weight, show (3 : ℤ) + -1 = 2 by decide,
      show epsilon (-1) = -1 by norm_num [epsilon], neg_one_smul, sub_neg_eq_add] using raw
  have hf := F.borcherds H.conformal (H.iP a) (H.iP b) 0 3 (-1)
  have finite := hf.2.1.sub hf.2.2.1
  change Function.HasFiniteSupport (fun j : ℕ =>
    weight j • μ (0 + (-1) - j) H.conformal (μ (3 + j) (H.iP a) (H.iP b)) -
    weight j • (epsilon (-1) • μ (3 + (-1) - j) (H.iP a)
      (μ (0 + j) H.conformal (H.iP b)))) at finite
  have finite' : Function.HasFiniteSupport (fun j => weight j • (first j + second j)) := by
    simpa only [first, second, weight, ← smul_sub, zero_add,
      show (3 : ℤ) + -1 = 2 by decide,
      show epsilon (-1) = -1 by norm_num [epsilon], neg_one_smul, sub_neg_eq_add] using finite
  have left_zero (j : ℕ) : π₄ (first j) = 0 :=
    project_negative _ (by omega) _
  have right_zero (j : ℕ) (hj : 2 ≤ j) : second j = 0 := by
    have hz := highest b ((j : ℤ) - 1) (by omega)
    simpa [second, show ((j : ℤ) - 1) + 1 = j by omega] using
      congrArg (μ (2 - j) (H.iP a)) hz
  have projected := congrArg π₄ h
  rw [map_finsum π₄ finite', finsum_eq_sum_of_support_subset (s := Finset.range 2)] at projected
  · rw [projected]
    norm_num [Finset.sum_range_succ, second, weight, integerBinomial, Ring.choose_one_right,
      left_zero, H.conformal_translation, H.conformal_weight, map_smul,
      project_mode_translation H π₄ translate project_negative,
      project_mode_one H π₄ project_primary project_negative, ← add_smul]
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun hj₂ => hj ?_)
    simp [left_zero, right_zero j hj₂]

include translate highest project_primary project_negative in
private theorem project_product_two_one (a b c : P) :
    π₄ (μ 2 (H.iP a) (μ 1 (H.iP b) (H.iP c))) =
      H.shiftedAction π₄ a (H.C b c) + H.C a (B (wedge b c)) := by
  obtain ⟨vac₄, vac₂₂, _⟩ := H.primary_vacuum_modes translate highest a
  have ht : π₄ (∂ (H.iP a)) = 0 := by rw [translate, project_negative 0 le_rfl]
  rw [H.ope_one]
  simp only [map_add, map_sub, map_smul, vac₄, vac₂₂, ht, smul_zero, sub_self, add_zero,
    project_mode_translation H π₄ translate project_negative,
    project_mode_one H π₄ project_primary project_negative]
  change H.shiftedAction π₄ a (H.C b c) + _ = _
  module

include translate highest project_primary project_negative in
private theorem project_product_one_two (a b c : P) :
    π₄ (μ 1 (H.iP a) (μ 2 (H.iP b) (H.iP c))) = H.C a (B (wedge b c)) := by
  have vac₃ := (H.primary_vacuum_modes translate highest a).2.2
  have ht : π₄ (∂ (H.iP a)) = 0 := by rw [translate, project_negative 0 le_rfl]
  simp [H.ope_two, vac₃, ht, project_mode_one H π₄ project_primary project_negative]

include translate project_negative in
private theorem project_mode_skew (n : ℤ) (a b : V) :
    π₄ (μ n a b) = (-1 : ℂ) ^ (n + 1) • π₄ (μ n b a) := by
  let term (j : ℕ) : V :=
    (((-1 : ℂ) ^ (n + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (∂ ^ j) (μ (n + j) b a)
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F a b).1 n
  change Function.HasFiniteSupport term at finite
  change μ n a b = ∑ᶠ j, term j at skew
  rw [skew, map_finsum π₄ finite, finsum_eq_single _ 0]
  · simp [term, Module.End.one_apply]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have killsTranslation (x : V) : π₄ (∂ x) = 0 := by
      rw [translate, project_negative 0 le_rfl]
    simp only [term, pow_succ', Module.End.mul_apply, map_smul, killsTranslation, smul_zero]

include translate highest project_primary project_negative in
/-- The projected weight-three action vanishes on the diagonal of the weight-four product. -/
theorem shifted_action_diagonal (a : P) :
    H.shiftedAction π₄ a (H.C a a) = 0 := by
  have self_wedge : wedge a a = 0 :=
    (exteriorPower.ιMulti ℂ 2 (M := P)).map_eq_zero_of_eq ![a, a]
      (i := 0) (j := 1) rfl (by decide)
  have forward := H.project_product_two_one π₄ translate highest project_primary project_negative a a a
  have reverse := H.project_product_one_two π₄ translate highest project_primary project_negative a a a
  simp only [self_wedge, map_zero, add_zero] at forward reverse
  have p₁ : π₄ (μ 2 (μ 1 (H.iP a) (H.iP a)) (H.iP a)) =
      -H.shiftedAction π₄ a (H.C a a) := by
    rw [H.project_mode_skew π₄ translate project_negative, forward]
    norm_num
  have p₂ : π₄ (μ 1 (μ 2 (H.iP a) (H.iP a)) (H.iP a)) = 0 := by
    rw [H.project_mode_skew π₄ translate project_negative, reverse, smul_zero]
  have comm₂₁ := congrArg π₄ (mode_two_one_commutator (F := F) (H.iP a) (H.iP a) (H.iP a))
  have comm₁₂ := congrArg π₄ (mode_one_two_commutator (F := F) (H.iP a) (H.iP a) (H.iP a))
  simp only [map_sub, map_add, map_smul, forward, reverse, p₁, p₂, sub_zero, zero_sub,
    add_zero] at comm₂₁ comm₁₂
  linear_combination (norm := module) (1 / 3 : ℂ) • (comm₂₁ - comm₁₂)

include translate highest project_primary project_negative in
/-- The fully symmetric part of the projected action on the weight-four product vanishes. -/
theorem shifted_action_symmetric (hC : ∀ a b, H.C a b = H.C b a) (a b c : P) :
    H.shiftedAction π₄ a (H.C b c) + H.shiftedAction π₄ b (H.C c a) +
      H.shiftedAction π₄ c (H.C a b) = 0 := by
  let diagonal := H.shifted_action_diagonal π₄ translate highest project_primary project_negative
  have habc := diagonal (a + b + c)
  have hab := diagonal (a + b)
  have hac := diagonal (a + c)
  have hbc := diagonal (b + c)
  simp only [map_add, LinearMap.add_apply, hC b a, hC c a, hC c b] at habc hab hac hbc ⊢
  linear_combination (norm := module) (1 / 2 : ℂ) •
    (habc - hab - hac - hbc + diagonal a + diagonal b + diagonal c)

#print axioms shifted_action_diagonal
#print axioms shifted_action_symmetric

include translate highest project_primary project_negative in
/-- The antisymmetrized shifted Jacobi coefficient identifies the actual
weight-five coupling on the image of the weight-five primary product. -/
theorem shifted_jacobi (hs : s.IsSymm) (hC : ∀ a b, H.C a b = H.C b a) (a b c : P) :
    π₄ (μ 3 (H.iR (D (wedge a b))) (H.iP c)) =
      (1 / 2 : ℂ) • (H.shiftedAction π₄ a (H.C b c) - H.shiftedAction π₄ b (H.C a c)) +
        H.C a (B (wedge b c)) - H.C b (B (wedge a c)) -
        (19 / 75 : ℂ) • H.C (B (wedge a b)) c := by
  have alt₂ : μ 2 (H.iP a) (H.iP b) - μ 2 (H.iP b) (H.iP a) =
      (2 : ℂ) • H.iP (B (wedge a b)) := by
    rw [H.ope_two, H.ope_two, wedge_swap a b, map_neg, map_neg, hs.eq b a]
    module
  have alt₁ : μ 1 (H.iP a) (H.iP b) - μ 1 (H.iP b) (H.iP a) =
      ∂ (H.iP (B (wedge a b))) := by
    rw [H.ope_one, H.ope_one, wedge_swap a b, map_neg, map_neg, map_neg, hs.eq b a, hC b a]
    module
  have alt₀ : μ 0 (H.iP a) (H.iP b) - μ 0 (H.iP b) (H.iP a) =
      (2 : ℂ) • H.iR (D (wedge a b)) +
      (2 : ℂ) • ((8 / 75 : ℂ) • μ (-1) H.conformal (H.iP (B (wedge a b))) +
        (3 / 25 : ℂ) • ∂ (∂ (H.iP (B (wedge a b))))) := by
    rw [H.ope_zero, H.ope_zero, wedge_swap a b, hs.eq b a, hC b a]
    simp only [map_neg]
    module
  have alternating :
      (μ 2 (H.iP a) (μ 1 (H.iP b) (H.iP c)) - μ 1 (H.iP b) (μ 2 (H.iP a) (H.iP c))) -
        (μ 2 (H.iP b) (μ 1 (H.iP a) (H.iP c)) - μ 1 (H.iP a) (μ 2 (H.iP b) (H.iP c))) =
      μ 3 (μ 0 (H.iP a) (H.iP b) - μ 0 (H.iP b) (H.iP a)) (H.iP c) +
        (2 : ℂ) • μ 2 (μ 1 (H.iP a) (H.iP b) - μ 1 (H.iP b) (H.iP a)) (H.iP c) +
        μ 1 (μ 2 (H.iP a) (H.iP b) - μ 2 (H.iP b) (H.iP a)) (H.iP c) := by
    simp only [map_sub, LinearMap.sub_apply]
    linear_combination (norm := module)
      mode_two_one_commutator (F := F) (H.iP a) (H.iP b) (H.iP c) -
      mode_two_one_commutator (F := F) (H.iP b) (H.iP a) (H.iP c)
  rw [alt₀, alt₁, alt₂] at alternating
  have projected := congrArg π₄ alternating
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    project_product_two_one H π₄ translate highest project_primary project_negative,
    project_product_one_two H π₄ translate highest project_primary project_negative,
    project_normal_product H π₄ translate highest project_primary project_negative,
    translation_mode_of_conformal translate, show (3 : ℤ) - 1 = 2 by decide,
    show (2 : ℤ) - 1 = 1 by decide, Int.cast_ofNat,
    project_mode_one H π₄ project_primary project_negative] at projected
  linear_combination (norm := module) (-1 / 2 : ℂ) • projected

#print axioms shifted_jacobi

private def bracket (B : (⋀[ℂ]^2 P) →ₗ[ℂ] P) : P →ₗ[ℂ] P →ₗ[ℂ] P :=
  (MultilinearMap.ofSubsingletonₗ ℂ ℂ P P (0 : Fin 1)).symm.toLinearMap.comp
    (B.compAlternatingMap (exteriorPower.ιMulti ℂ 2)).toMultilinearMap.curryLeft

private theorem bracket_apply (a b : P) : bracket B a b = B (wedge a b) := by
  change B (exteriorPower.ιMulti ℂ 2 (Fin.cons a (fun _ : Fin 1 => b))) =
    B (exteriorPower.ιMulti ℂ 2 ![a, b])
  rw [show Fin.cons a (fun _ : Fin 1 => b) = ![a, b] from
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]

/-- The alternating tensor in the shifted identity, extended to the exterior square. -/
def shiftedJacobiTensor : (⋀[ℂ]^2 P) →ₗ[ℂ] P →ₗ[ℂ] Q :=
  let action := ((LinearMap.llcomp ℂ P Q Q).compl₂ H.C).comp (H.shiftedAction π₄)
  let nested := ((LinearMap.llcomp ℂ P P Q).compl₂ (bracket B)).comp H.C
  let f := (1 / 2 : ℂ) • (action - action.flip) + (nested - nested.flip)
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => f (v 0) (v 1)
      map_update_add' := by
        intro _ v i x y
        fin_cases i <;> simp [LinearMap.add_apply]
      map_update_smul' := by
        intro _ v i k x
        fin_cases i <;> simp [LinearMap.smul_apply]
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        fin_cases i <;> fin_cases j <;> simp_all [f, LinearMap.flip_apply] } -
    (19 / 75 : ℂ) • H.C.comp B

include translate highest project_primary project_negative in
/-- On the full exterior square the explicit shifted tensor is the mixed mode
composed with the weight-five primary product. -/
theorem shifted_jacobi_factorization (hs : s.IsSymm) (hC : ∀ a b, H.C a b = H.C b a) :
    H.shiftedJacobiTensor π₄ = (H.shiftedWeightFiveAction π₄).comp D := by
  apply wedge_ext
  intro a b
  apply LinearMap.ext
  intro c
  have expanded :
      H.shiftedJacobiTensor π₄ (wedge a b) c =
        (1 / 2 : ℂ) • (H.shiftedAction π₄ a (H.C b c) - H.shiftedAction π₄ b (H.C a c)) +
          (H.C a (B (wedge b c)) - H.C b (B (wedge a c))) -
          (19 / 75 : ℂ) • H.C (B (wedge a b)) c := by
    rw [shiftedJacobiTensor, LinearMap.sub_apply, wedge,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change
      (1 / 2 : ℂ) • (H.shiftedAction π₄ a (H.C b c) - H.shiftedAction π₄ b (H.C a c)) +
        (H.C a (bracket B b c) - H.C b (bracket B a c)) -
        (19 / 75 : ℂ) • H.C (B (wedge a b)) c = _
    simp only [bracket_apply, wedge]
  rw [expanded]
  change _ = π₄ (μ 3 (H.iR (D (wedge a b))) (H.iP c))
  rw [H.shifted_jacobi π₄ translate highest project_primary project_negative hs hC]
  abel

#print axioms shifted_jacobi_factorization

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE
