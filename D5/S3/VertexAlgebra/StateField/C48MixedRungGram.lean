/- GID: D5/S3/VertexAlgebra/StateField/C48MixedRungGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MixedRungGram
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Pointwise weight-four rung crossing for the c=48 mixed primary OPE. -/

import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
import D5.S3.VertexAlgebra.StateField.C48CasimirVacuumProjection
import Lean.Util.CollectAxioms

/-! The pointwise crossing of the weight-four rung pairing follows from the
actual Borcherds commutators and the lower weight-three self-OPE. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations)
open C48CasimirVacuumProjection (primary_commutator)
open C48VacuumWard (vacuumWord primaryEigenvalue vacuumWord_zero_mode_on_primary)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (F : StateFieldVertexAlgebra V)

local notation "μ" => modesOfStateField F.stateField

private theorem mode_commutator_sum (m : ℕ) (n : ℤ) (a b x : V) :
    μ m a (μ n b x) - μ n b (μ m a x) =
      ∑ j ∈ Finset.range (m + 1), integerBinomial m j • μ ((m : ℤ) + n - j) (μ j a b) x := by
  have h := (F.borcherds a b x m n 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial m j • μ ((m : ℤ) + n - j) (μ (0 + j) a b) x) =
    ∑ᶠ j : ℕ, (((-1 : ℂ) ^ j) * integerBinomial 0 j) •
      (μ ((m : ℤ) + 0 - j) a (μ (n + j) b x) -
        epsilon 0 • μ (n + 0 - j) b (μ ((m : ℤ) + j) a x)) at h
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)), finsum_eq_single _ 0] at h
  · simpa [integerBinomial, epsilon] using h.symm
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun hjm => hj ?_)
    have hz : Ring.choose (m : ℤ) j = 0 := by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : m < j), Nat.cast_zero]
    simp [integerBinomial, hz]

/-- Subtracting the two Borcherds commutators cancels the zeroth iterate. -/
theorem shifted_mode_commutator (a b : V) :
    (μ 3 a * μ 1 b - μ 1 b * μ 3 a) - (μ 2 a * μ 2 b - μ 2 b * μ 2 a) =
      μ 3 (μ 1 a b) + (2 : ℂ) • μ 2 (μ 2 a b) + μ 1 (μ 3 a b) := by
  apply LinearMap.ext
  intro x
  have h31 := mode_commutator_sum F 3 1 a b x
  have h22 := mode_commutator_sum F 2 2 a b x
  have choose32 : Ring.choose (3 : ℤ) 2 = 3 := by decide
  have choose33 : Ring.choose (3 : ℤ) 3 = 1 := by decide
  have choose22 : Ring.choose (2 : ℤ) 2 = 1 := by decide
  norm_num [integerBinomial, Finset.sum_range_succ, choose32, choose33, choose22] at h31 h22
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply]
  linear_combination (norm := module) h31 - h22

#print axioms shifted_mode_commutator

variable {F} {P Q R : Type*}
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  {s : BilinForm ℂ P} {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
  (H : LocalOPE (Q := Q) F s B D) {form : BilinForm ℂ V}

local notation "ω" => H.conformal
local notation "∂" => F.translation

private theorem pair_mode_skew (u a b : V) (n : ℤ) (orthogonal : ∀ v, form u (∂ v) = 0) :
    form u (μ n a b) = (-1 : ℂ) ^ (n + 1) * form u (μ n b a) := by
  let term (j : ℕ) : V :=
    (((-1 : ℂ) ^ (n + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (∂ ^ j) (μ (n + j) b a)
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F a b).1 n
  change Function.HasFiniteSupport term at finite
  change μ n a b = ∑ᶠ j, term j at skew
  rw [skew, map_finsum (form u) finite, finsum_eq_single _ 0]
  · simp [term, Module.End.one_apply]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [term, pow_succ', Module.End.mul_apply, map_smul, orthogonal, smul_zero]

section Conformal

variable {G : Grading F} (grades : LowerGrades G H.conformal form)
  (vir : VirasoroRelations F H.conformal)
  (translate : F.translation = modesOfStateField F.stateField 0 H.conformal)
  (gradeThree : ∀ a : P, H.iP a ∈ G.grade 3)
  (highestThree : ∀ (a : P) (r : ℤ), 0 < r →
    modesOfStateField F.stateField (r + 1) H.conformal (H.iP a) = 0)
  (highestFour : ∀ (q : Q) (r : ℤ), 0 < r →
    modesOfStateField F.stateField (r + 1) H.conformal (H.iQ q) = 0)
  (adjointThree : ∀ (a : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (H.iP a) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (H.iP a) y))
  (adjointVirasoro : ∀ (r : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - r) H.conformal x) y =
      form x (modesOfStateField F.stateField (r + 1) H.conformal y))
  (pairingThree : ∀ a b : P, form (H.iP a) (H.iP b) = s a b)

include highestThree in
private theorem primary_mode_one_on_conformal (a : P) :
    μ 1 (H.iP a) ω = (3 : ℂ) • H.iP a := by
  have h := primary_commutator H.translation_mode (H.conformal_translation a)
    (h := 3) (H.conformal_weight a) (highestThree a) (-2) 1 F.vacuum
  have creative : μ 1 (H.iP a) F.vacuum = 0 := F.creativity _ _ (by decide)
  have creation (x : V) : μ (-1) x F.vacuum = x := F.creation x
  norm_num [creative, creation, neg_smul] at h
  exact h

include grades gradeThree highestThree adjointThree pairingThree in
private theorem primary_ope_three (a b : P) :
    μ 3 (H.iP a) (H.iP b) = -(s a b / 8) • ω := by
  have h₂ : μ 3 (H.iP a) (H.iP b) ∈ G.grade 2 := by
    simpa only [show (3 : ℤ) + 3 - 3 - 1 = 2 by decide] using
      G.mode_mem (gradeThree a) (gradeThree b) 3
  rw [grades.conformal_span, Submodule.mem_span_singleton] at h₂
  obtain ⟨z, hz⟩ := h₂
  have h := adjointThree a 3 (H.iP b) ω
  rw [← hz, map_smul, LinearMap.smul_apply, grades.conformal_norm, show (4 : ℤ) - 3 = 1 by decide,
    H.primary_mode_one_on_conformal highestThree, map_smul,
    grades.symmetric.eq (H.iP b) (H.iP a), pairingThree] at h
  have hz' : z = -(s a b / 8) := by
    simp only [smul_eq_mul] at h
    linear_combination (1 / 24 : ℂ) * h
  rw [← hz, hz']

include vir translate highestThree in
private theorem vacuum_modes (d : P) :
    μ 3 (μ (-3) ω F.vacuum) (H.iP d) = (9 : ℂ) • H.iP d ∧
    μ 3 (μ (-1) ω (μ (-1) ω F.vacuum)) (H.iP d) = (15 : ℂ) • H.iP d ∧
    μ 2 (μ (-2) ω F.vacuum) (H.iP d) = (-6 : ℂ) • H.iP d := by
  have word (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r) :=
    vacuumWord_zero_mode_on_primary vir translate (highestThree d) (H.conformal_weight d) rs valid
  refine ⟨?_, ?_, ?_⟩
  · have h := word [4] (by simp)
    norm_num [vacuumWord, primaryEigenvalue] at h
    exact h
  · have h := word [2, 2] (by simp)
    norm_num [vacuumWord, primaryEigenvalue] at h
    exact h
  · have h := word [3] (by simp)
    norm_num [vacuumWord, primaryEigenvalue] at h
    simpa only [neg_smul] using h

include grades adjointVirasoro in
private theorem pair_virasoro_zero (r : ℤ) (u v : V) (highest : μ (r + 1) ω u = 0) :
    form u (μ (1 - r) ω v) = 0 := by
  rw [grades.symmetric.eq u, adjointVirasoro, highest, map_zero]

include grades pairingThree in
private theorem primary_pairing_symm (p q : P) : s p q = s q p := by
  rw [← pairingThree p q, ← pairingThree q p, grades.symmetric.eq (H.iP p)]

include grades highestThree adjointThree adjointVirasoro pairingThree in
private theorem pair_bracket_mode (p c d : P) :
    form (H.iP c) (μ 2 (H.iP p) (H.iP d)) = -s (B (wedge c d)) p := by
  have orthogonal (q : P) : form (H.iP q) (μ (-2) ω F.vacuum) = 0 := by
    exact H.pair_virasoro_zero grades adjointVirasoro 3 (H.iP q) F.vacuum
      (highestThree q 3 (by decide))
  calc
    _ = -form (H.iP c) (μ 2 (H.iP d) (H.iP p)) := by
      rw [H.ope_two p d, H.ope_two d p, wedge_swap d p, map_neg, map_neg]
      simp [orthogonal]
    _ = form (μ 2 (H.iP d) (H.iP c)) (H.iP p) := by
      simpa using (adjointThree d 2 (H.iP c) (H.iP p)).symm
    _ = _ := by
      have orthogonal' : form (μ (-2) ω F.vacuum) (H.iP p) = 0 :=
        (grades.symmetric.eq _ _).trans (orthogonal p)
      simp only [H.ope_two d c, wedge_swap d c, map_neg, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, pairingThree,
        orthogonal', smul_zero, sub_zero, neg_neg]

include grades translate highestThree highestFour adjointThree adjointVirasoro in
private theorem pair_weight_four_mode (q : Q) (c d : P) :
    form (H.iP c) (μ 3 (H.iQ q) (H.iP d)) =
      -form (H.iQ q) (H.iQ (H.C c d)) := by
  have orthogonalThree (v : V) : form (H.iP c) (∂ v) = 0 := by
    rw [translate]
    exact H.pair_virasoro_zero grades adjointVirasoro 1 (H.iP c) v (highestThree c 1 (by decide))
  have orthogonalFour (v : V) : form (H.iQ q) (∂ v) = 0 := by
    rw [translate]
    exact H.pair_virasoro_zero grades adjointVirasoro 1 (H.iQ q) v (highestFour q 1 (by decide))
  have vac₄ : form (H.iQ q) (μ (-3) ω F.vacuum) = 0 := by
    exact H.pair_virasoro_zero grades adjointVirasoro 4 (H.iQ q) F.vacuum
      (highestFour q 4 (by decide))
  have vac₂₂ : form (H.iQ q) (μ (-1) ω (μ (-1) ω F.vacuum)) = 0 := by
    exact H.pair_virasoro_zero grades adjointVirasoro 2 (H.iQ q) (μ (-1) ω F.vacuum)
      (highestFour q 2 (by decide))
  calc
    _ = form (H.iP c) (μ 3 (H.iP d) (H.iQ q)) := by
      simpa only [show (-1 : ℂ) ^ ((3 : ℤ) + 1) = 1 by norm_num, one_mul] using
        pair_mode_skew (H.iP c) (H.iQ q) (H.iP d) 3 orthogonalThree
    _ = -form (H.iQ q) (μ 1 (H.iP d) (H.iP c)) := by
      rw [grades.symmetric.eq (H.iP c), adjointThree d 3, show (4 : ℤ) - 3 = 1 by decide]
    _ = -form (H.iQ q) (μ 1 (H.iP c) (H.iP d)) := by
      rw [show form (H.iQ q) (μ 1 (H.iP d) (H.iP c)) =
        form (H.iQ q) (μ 1 (H.iP c) (H.iP d)) by
          simpa only [show (-1 : ℂ) ^ ((1 : ℤ) + 1) = 1 by norm_num, one_mul] using
            pair_mode_skew (H.iQ q) (H.iP d) (H.iP c) 1 orthogonalFour]
    _ = _ := by
      rw [H.ope_one c d]
      simp [orthogonalFour, vac₄, vac₂₂]

include grades vir translate gradeThree highestThree highestFour adjointThree adjointVirasoro
  pairingThree in
/-- The full rung pairing in terms of the raw weight-preserving commutator. -/
theorem pointwise_mixed_rung_gram_raw (a b c d : P) :
    form (μ 1 (H.iP a) (H.iP c)) (μ 1 (H.iP b) (H.iP d)) =
      -form (H.iP c) ((μ 2 (H.iP a) * μ 2 (H.iP b) -
        μ 2 (H.iP b) * μ 2 (H.iP a)) (H.iP d)) +
      form (H.iQ (H.C a b)) (H.iQ (H.C c d)) +
      (1 / 2 : ℂ) * s (B (wedge a b)) (B (wedge c d)) +
      (75 / 2096 : ℂ) * s a b * s c d + (3 / 8 : ℂ) * s a d * s b c := by
  obtain ⟨vac₄, vac₂₂, vac₃⟩ := H.vacuum_modes vir translate highestThree d
  have ope₃ := H.primary_ope_three grades gradeThree highestThree adjointThree pairingThree
  have comm := LinearMap.congr_fun (shifted_mode_commutator F (H.iP a) (H.iP b)) (H.iP d)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply] at comm
  have shift := congrArg (form (H.iP c)) comm
  have idx : (3 : ℤ) - 1 = 2 := by decide
  rw [H.ope_one a b, H.ope_two a b, ope₃ a b, ope₃ a d] at shift
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply,
    H.translation_mode, idx, vac₄, vac₂₂, vac₃, H.conformal_weight,
    H.primary_mode_one_on_conformal highestThree b, pairingThree,
    H.pair_weight_four_mode grades translate highestThree highestFour adjointThree adjointVirasoro,
    H.pair_bracket_mode grades highestThree adjointThree adjointVirasoro pairingThree,
    Int.cast_ofNat, smul_eq_mul] at shift
  rw [adjointThree a 1]
  simp only [show (4 : ℤ) - 1 = 3 by decide, LinearMap.sub_apply, Module.End.mul_apply,
    map_sub]
  rw [H.primary_pairing_symm grades pairingThree (B (wedge a b)) (B (wedge c d)),
    H.primary_pairing_symm grades pairingThree b c]
  linear_combination -shift

include grades vir translate gradeThree highestThree highestFour adjointThree adjointVirasoro
  pairingThree in
/-- Projecting the middle weight-three line moves the surviving crossed pairing
to the (a,c) and (b,d) contraction. -/
theorem pointwise_mixed_rung_gram (a b c d : P) :
    form (μ 1 (H.iP a) (H.iP c)) (μ 1 (H.iP b) (H.iP d)) =
      -s c ((H.primaryAction a * H.primaryAction b -
        H.primaryAction b * H.primaryAction a) d) +
      form (H.iQ (H.C a b)) (H.iQ (H.C c d)) +
      (1 / 2 : ℂ) * s (B (wedge a b)) (B (wedge c d)) +
      (75 / 2096 : ℂ) * s a b * s c d + (3 / 8 : ℂ) * s a c * s b d := by
  have raw := H.pointwise_mixed_rung_gram_raw grades vir translate gradeThree highestThree
    highestFour adjointThree adjointVirasoro pairingThree a b c d
  have orthogonal : form (H.iP c) (μ (-2) ω F.vacuum) = 0 := by
    exact H.pair_virasoro_zero grades adjointVirasoro 3 (H.iP c) F.vacuum
      (highestThree c 3 (by decide))
  have composed (u v : P) :
      form (H.iP c) (μ 2 (H.iP u) (μ 2 (H.iP v) (H.iP d))) =
        s c (H.primaryAction u (H.primaryAction v d)) - (3 / 8 : ℂ) * s v d * s c u := by
    rw [H.ope_two v d, map_sub, map_smul, H.mode_vacuum_descendant, H.ope_two]
    simp only [map_sub, map_smul, pairingThree, orthogonal, smul_eq_mul, mul_zero,
      sub_zero, H.primaryAction_apply]
    ring
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, composed] at raw ⊢
  rw [raw, H.primary_pairing_symm grades pairingThree c a,
    H.primary_pairing_symm grades pairingThree b c]
  ring

#print axioms pointwise_mixed_rung_gram_raw
#print axioms pointwise_mixed_rung_gram

end Conformal

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``shifted_mode_commutator, ``pointwise_mixed_rung_gram_raw,
      ``pointwise_mixed_rung_gram] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE
