/- GID: D5/S3/VertexAlgebra/StateField/C2PoissonQuotient
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C2PoissonQuotient
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The literal C2 quotient of an arbitrary state-field vertex algebra is Poisson. -/

import D5.S3.VertexAlgebra.StateField.PositiveIndecomposableLieQuotient
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Lie.Quotient
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Isomorphisms

/-! The product and bracket come from modes -1 and 0 of the actual field map.
The C2 subspace is the span of a_(-2)b for all states. No ideal stability,
commutative product, associative product, Lie law or Poisson law is assumed.
The standard C2 construction is described by Li, Abelianizing vertex algebras.
The imported state-field and residue constructions retain their supplier attribution.
proof_shape: higher_mem, mode_mem, mode_stability, quotientRing, instLieRingQuotient,
squareSpan_eq_ideal_square, c1CotangentEquiv, augmentation,
augmentation_kernel, augmentation_bracket: content
proof_shape: normalProduct_mk, bracket_mk, normal_comm, zero_skew,
translation_creation, translation_zero, generator_mem,
quotientAlgebra, instLieAlgebraComplexQuotient, leibniz: bind-only
consumers: mode_stability -> normalProduct, bracketMap;
normalProduct_mk -> quotientRing, leibniz;
normal_comm -> normal_left, quotientRing;
bracket_mk -> instLieRingQuotient, positiveImage, c1CotangentEquiv, augmentation_bracket;
zero_skew -> zero_left, instLieRingQuotient;
translation_creation -> translated_negative, translation_mem;
generator_mem -> higher_mem, translation_mem, normal_right, zero_right, normal_assoc;
higher_mem -> mode_mem;
mode_mem -> normal_right, normal_assoc;
translation_zero -> quotient_skew, image_c1_eq_square;
quotientAlgebra -> square_left_mul, augmentation;
instLieAlgebraComplexQuotient -> positiveImage, squareLieIdeal, c1CotangentEquiv;
leibniz -> square_bracket -> squareLieIdeal -> c1CotangentEquiv;
squareSpan_eq_ideal_square -> squareLieIdeal, cotangent_kernel;
augmentation -> augmentation_kernel, augmentation_bracket
escape_witness: Translation and finite-support Borcherds give both C2 stability
proofs and the associator corrections. Skew symmetry kills the translation
corrections, and the actual zero-mode derivation supplies Jacobi and Leibniz.
The C1 image is identified with the ordinary ideal square to compute the
cotangent kernel. The independent vacuum coefficient descends to an algebra
augmentation with the stated positive kernel and zero bracket value.
admission_basis: escape-witness
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.C2PoissonQuotient

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped VertexOperator

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (F : StateFieldVertexAlgebra V)
local notation "μ" => modesOfStateField F.stateField

/-- The literal span uses arbitrary states in both inputs. -/
def c2 : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ a b : V, μ (-2) a b = x}

/-- The actual C2 quotient of the state space. -/
abbrev Quotient := V ⧸ c2 F

private theorem identity_modes (n : ℤ) :
    ((FieldNormalProduct.identityField : VertexOperator ℂ V)[[n]]) =
      if n = -1 then LinearMap.id else 0 := by
  rw [FieldNormalProduct.identityField, VertexOperator.ncoeff_of_coeff]
  by_cases hn : n = -1
  · simp [hn]
  · simp [hn, show -n - 1 ≠ 0 by omega]

private theorem translation_creation (a : V) : μ (-2) a F.vacuum = F.translation a := by
  simpa [modesOfStateField] using (SkewSymmetry.creation_coeff F a 1)

private theorem minus_two_weight (j : ℕ) :
    (-1 : ℂ)^j * ((Ring.choose (-2) j : ℤ) : ℂ) = (j + 1 : ℂ) := by
  have choose : ((Ring.choose (-2) j : ℤ) : ℂ) =
      (-1 : ℂ)^j * (j + 1 : ℂ) := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, Ring.choose_neg,
      show (2 : ℤ) + j - 1 = ((j + 1 : ℕ) : ℤ) by omega,
      Ring.choose_natCast, Nat.choose_succ_self_right]
    simp only [Units.smul_def, smul_eq_mul, Int.cast_mul,
      Int.cast_negOnePow_natCast, Nat.cast_add, Nat.cast_one]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
  have square : (-1 : ℂ)^j * (-1 : ℂ)^j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [choose, ← mul_assoc, square, one_mul]

private theorem translated_negative (a b : V) (n : ℤ) (hn : n < 0) :
    μ n (F.translation a) b = -(n : ℂ) • μ (n - 1) a b := by
  classical
  have h := (StateFieldResidueReconstruction.stateField_iterate_of_creation_translation_locality
    F.stateField F.vacuum F.translation F.translation_vacuum F.creation F.creativity
    F.covariance F.locality a F.vacuum b (-2) n).2.2
  dsimp only at h
  rw [F.vacuum_field] at h
  simp_rw [minus_two_weight] at h
  rw [show (-1 : ℂ)^(-2 : ℤ) = 1 by norm_num, one_smul] at h
  let left (j : ℕ) : V := (j + 1 : ℂ) •
    ((F.stateField a)[[-2 - j]])
      (((FieldNormalProduct.identityField : VertexOperator ℂ V)[[n + j]]) b)
  let right (j : ℕ) : V := (j + 1 : ℂ) •
    ((FieldNormalProduct.identityField : VertexOperator ℂ V)[[-2 + n - j]])
      (((F.stateField a)[[j]]) b)
  change μ n (μ (-2) a F.vacuum) b = (∑ᶠ j, left j) - (∑ᶠ j, right j) at h
  rw [translation_creation] at h
  have hr : ∀ j : ℕ, right j = 0 := by
    intro j
    simp [right, identity_modes, show (-2 : ℤ) + n - j ≠ -1 by omega]
  simp only [hr, finsum_zero, sub_zero] at h
  let k : ℕ := (-n - 1).toNat
  have hk : n + (k : ℤ) = -1 := by dsimp [k]; omega
  have hi : (-2 : ℤ) - k = n - 1 := by dsimp [k]; omega
  have hs : (k + 1 : ℂ) = -(n : ℂ) := by
    exact_mod_cast (show (k : ℤ) + 1 = -n by dsimp [k]; omega)
  rw [finsum_eq_single _ k] at h
  · simpa only [left, identity_modes, ite_eq_left hk, LinearMap.id_apply, hi, hs,
      modesOfStateField, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply] using h
  · intro j hj
    simp [left, identity_modes, show n + (j : ℤ) ≠ -1 by dsimp [k] at hj; omega]

private theorem generator_mem (a b : V) : μ (-2) a b ∈ c2 F :=
  Submodule.subset_span ⟨a, b, rfl⟩

private theorem higher_mem (k : ℕ) (a b : V) :
    μ (-((k : ℤ) + 2)) a b ∈ c2 F := by
  induction k generalizing a with
  | zero => exact generator_mem F a b
  | succ k ih =>
      have h := ih (F.translation a)
      rw [translated_negative F _ _ _ (by omega)] at h
      have hs : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      rw [show -((-((k : ℤ) + 2) : ℤ) : ℂ) = (k + 2 : ℂ) by push_cast; ring] at h
      have scaled := (c2 F).smul_mem (k + 2 : ℂ)⁻¹ h
      simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul,
        show -((k : ℤ) + 2) - 1 = -(((k + 1 : ℕ) : ℤ) + 2) by omega] using scaled

private theorem mode_mem (n : ℤ) (hn : n ≤ -2) (a b : V) : μ n a b ∈ c2 F := by
  have hi : -(((-n - 2).toNat : ℤ) + 2) = n := by omega
  simpa only [hi] using higher_mem F (-n - 2).toNat a b

private theorem translation_mem (a : V) : F.translation a ∈ c2 F := by
  rw [← translation_creation]
  exact generator_mem F a F.vacuum

private theorem translation_zero (a : V) : (c2 F).mkQ (F.translation a) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (translation_mem F a)

private theorem quotient_skew (n : ℤ) (a b : V) :
    (c2 F).mkQ (μ n a b) = (-1 : ℂ)^(n + 1) • (c2 F).mkQ (μ n b a) := by
  let π := (c2 F).mkQ
  have kill (v : V) : π (F.translation v) = 0 := translation_zero F v
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F a b).1 n
  change μ n a b = _ at skew
  rw [skew, map_finsum π finite, finsum_eq_single _ 0]
  · simp [Module.End.one_apply, π, modesOfStateField]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [map_smul, pow_succ', Module.End.mul_apply, kill, smul_zero]

private theorem normal_comm (a b : V) :
    (c2 F).mkQ (μ (-1) a b) = (c2 F).mkQ (μ (-1) b a) := by
  simpa using quotient_skew F (-1) a b

private theorem zero_skew (a b : V) :
    (c2 F).mkQ (μ 0 a b) = -(c2 F).mkQ (μ 0 b a) := by
  simpa using quotient_skew F 0 a b

private theorem finite_sum_mem {f : ℕ → V} (finite : Function.HasFiniteSupport f)
    (hf : ∀ i, f i ∈ c2 F) : (∑ᶠ i, f i) ∈ c2 F := by
  rw [finsum_eq_sum _ finite]
  exact (c2 F).sum_mem fun i _ => hf i

private theorem normal_right (a : V) {b : V} (hb : b ∈ c2 F) : μ (-1) a b ∈ c2 F := by
  have stable : c2 F ≤ (c2 F).comap (μ (-1) a) := by
    apply Submodule.span_le.mpr
    rintro z ⟨u, v, rfl⟩
    change μ (-1) a (μ (-2) u v) ∈ c2 F
    obtain ⟨finite, _, _, law⟩ := F.borcherds a u v (-1) (-2) 0
    dsimp only at finite law
    have correction := finite_sum_mem F finite (fun i =>
      (c2 F).smul_mem _ (mode_mem F _ (by omega) (μ (0 + i) a u) v))
    rw [law, finsum_eq_single _ 0] at correction
    · have comm : μ (-1) a (μ (-2) u v) - μ (-2) u (μ (-1) a v) ∈ c2 F := by
        simpa [integerBinomial, epsilon, modesOfStateField] using correction
      simpa only [sub_add_cancel] using (c2 F).add_mem comm
        (generator_mem F u (μ (-1) a v))
    · intro i hi
      simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]
  exact stable hb

private theorem zero_right (a : V) {b : V} (hb : b ∈ c2 F) : μ 0 a b ∈ c2 F := by
  have stable : c2 F ≤ (c2 F).comap (μ 0 a) := by
    apply Submodule.span_le.mpr
    rintro z ⟨u, v, rfl⟩
    change μ 0 a (μ (-2) u v) ∈ c2 F
    rw [PositiveIndecomposableLieQuotient.zero_mode_derivation]
    exact (c2 F).add_mem (generator_mem F (μ 0 a u) v)
      (generator_mem F u (μ 0 a v))
  exact stable hb

private theorem normal_left {a : V} (ha : a ∈ c2 F) (b : V) : μ (-1) a b ∈ c2 F := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (c2 F).mkQ (μ (-1) a b) = 0
  rw [normal_comm]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (normal_right F b ha)

private theorem zero_left {a : V} (ha : a ∈ c2 F) (b : V) : μ 0 a b ∈ c2 F := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (c2 F).mkQ (μ 0 a b) = 0
  have hz : (c2 F).mkQ (μ 0 b a) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (zero_right F b ha)
  rw [zero_skew, hz, neg_zero]

/-- C2 is stable in both arguments of the two quotient operations. -/
theorem mode_stability (a b : V) (hb : b ∈ c2 F) :
    μ (-1) a b ∈ c2 F ∧ μ (-1) b a ∈ c2 F ∧
      μ 0 a b ∈ c2 F ∧ μ 0 b a ∈ c2 F :=
  ⟨normal_right F a hb, normal_left F hb a, zero_right F a hb, zero_left F hb a⟩

/-- Multiplication descended from the actual normal product. -/
def normalProduct : Quotient F →ₗ[ℂ] Quotient F →ₗ[ℂ] Quotient F :=
  let f := (μ (-1)).compr₂ (c2 F).mkQ
  f.liftQ₂ (c2 F) (c2 F)
    (by
      intro a ha
      ext b
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mode_stability F b a ha).2.1))
    (by
      intro b hb
      ext a
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mode_stability F a b hb).1))

/-- Bracket descended from the actual ordinary zero mode. -/
def bracketMap : Quotient F →ₗ[ℂ] Quotient F →ₗ[ℂ] Quotient F :=
  let f := (μ 0).compr₂ (c2 F).mkQ
  f.liftQ₂ (c2 F) (c2 F)
    (by
      intro a ha
      ext b
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mode_stability F b a ha).2.2.2))
    (by
      intro b hb
      ext a
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mode_stability F a b hb).2.2.1))

@[simp] theorem normalProduct_mk (a b : V) :
    normalProduct F ((c2 F).mkQ a) ((c2 F).mkQ b) = (c2 F).mkQ (μ (-1) a b) := rfl

instance : Bracket (Quotient F) (Quotient F) := ⟨fun x y => bracketMap F x y⟩

@[simp] theorem bracket_mk (a b : V) :
    ⁅(c2 F).mkQ a, (c2 F).mkQ b⁆ = (c2 F).mkQ (μ 0 a b) := rfl

private theorem normal_assoc (a b c : V) :
    (c2 F).mkQ (μ (-1) (μ (-1) a b) c) =
      (c2 F).mkQ (μ (-1) a (μ (-1) b c)) := by
  let π := (c2 F).mkQ
  let f (i : ℕ) : V := ((-1 : ℂ)^i * integerBinomial (-1) i) •
    (μ (-1 - i) a (μ (-1 + i) b c) -
      epsilon (-1) • μ (-2 - i) b (μ i a c))
  obtain ⟨_, hf, hs, law⟩ := F.borcherds a b c 0 (-1) (-1)
  dsimp only at hf hs law
  have finite : Function.HasFiniteSupport f := by
    apply (hf.sub hs).subset
    intro i hi
    contrapose! hi
    rw [Function.notMem_support] at hi ⊢
    simpa [f, modesOfStateField, smul_sub] using hi
  have eq : μ (-1) (μ (-1) a b) c = ∑ᶠ i, f i := by
    rw [finsum_eq_single _ 0] at law
    · simpa [f, integerBinomial, modesOfStateField] using law
    · intro i hi
      simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]
  rw [eq, map_finsum π finite, finsum_eq_single _ 0]
  · have kill : π (μ (-2) b (μ 0 a c)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (generator_mem F b (μ 0 a c))
    simp [f, integerBinomial, map_sub, map_smul, kill, π] at *
  · intro i hi
    have hl : π (μ (-1 - (i : ℤ)) a (μ (-1 + (i : ℤ)) b c)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (mode_mem F _ (by omega) _ _)
    have hr : π (μ (-2 - (i : ℤ)) b (μ (i : ℤ) a c)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (mode_mem F _ (by omega) _ _)
    simp only [f, map_smul, map_sub, hl, hr, smul_zero, sub_self]

/-- The quotient carries the usual Mathlib commutative ring, with vacuum unit. -/
instance quotientRing : CommRing (Quotient F) where
  __ := (inferInstance : AddCommGroup (Quotient F))
  mul := fun x y => normalProduct F x y
  one := (c2 F).mkQ F.vacuum
  mul_assoc x y z := by
    obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (c2 F).mkQ_surjective y
    obtain ⟨c, rfl⟩ := (c2 F).mkQ_surjective z
    change normalProduct F (normalProduct F ((c2 F).mkQ a) ((c2 F).mkQ b))
      ((c2 F).mkQ c) = normalProduct F ((c2 F).mkQ a)
        (normalProduct F ((c2 F).mkQ b) ((c2 F).mkQ c))
    simp only [normalProduct_mk]
    exact normal_assoc F a b c
  one_mul x := by
    obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
    change normalProduct F ((c2 F).mkQ F.vacuum) ((c2 F).mkQ a) = (c2 F).mkQ a
    rw [normalProduct_mk]
    congr 1
    change ((F.stateField F.vacuum)[[-1]]) a = a
    rw [F.vacuum_field, identity_modes]
    simp
  mul_one x := by
    obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
    change normalProduct F ((c2 F).mkQ a) ((c2 F).mkQ F.vacuum) = (c2 F).mkQ a
    rw [normalProduct_mk]
    exact congrArg (c2 F).mkQ (F.creation a)
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (c2 F).mkQ_surjective y
    change normalProduct F ((c2 F).mkQ a) ((c2 F).mkQ b) =
      normalProduct F ((c2 F).mkQ b) ((c2 F).mkQ a)
    simp only [normalProduct_mk]
    exact normal_comm F a b
  left_distrib x y z := (normalProduct F x).map_add y z
  right_distrib x y z := LinearMap.congr_fun ((normalProduct F).map_add x y) z
  zero_mul x := LinearMap.congr_fun (map_zero (normalProduct F)) x
  mul_zero x := map_zero (normalProduct F x)

/-- The inherited complex module and the actual product form a Mathlib algebra. -/
instance quotientAlgebra : Algebra ℂ (Quotient F) :=
  Algebra.ofModule
    (fun r x y => LinearMap.congr_fun ((normalProduct F).map_smul r x) y)
    (fun r x y => (normalProduct F x).map_smul r y)

instance : LieRing (Quotient F) where
  __ := (inferInstance : AddCommGroup (Quotient F))
  add_lie x y z := LinearMap.congr_fun ((bracketMap F).map_add x y) z
  lie_add x y z := (bracketMap F x).map_add y z
  lie_self x := by
    obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
    rw [bracket_mk]
    have htwo : (2 : ℂ) • (c2 F).mkQ (μ 0 a a) = 0 := by
      simpa only [two_smul] using (eq_neg_iff_add_eq_zero.mp (zero_skew F a a))
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  leibniz_lie x y z := by
    obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (c2 F).mkQ_surjective y
    obtain ⟨c, rfl⟩ := (c2 F).mkQ_surjective z
    simp only [bracket_mk]
    rw [← map_add]
    exact congrArg (c2 F).mkQ
      (PositiveIndecomposableLieQuotient.zero_mode_derivation F 0 a b c)

instance : LieAlgebra ℂ (Quotient F) where
  lie_smul r x y := (bracketMap F x).map_smul r y

/-- The zero-mode bracket is a derivation of the normal-product multiplication. -/
theorem leibniz (x y z : Quotient F) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
  obtain ⟨b, rfl⟩ := (c2 F).mkQ_surjective y
  obtain ⟨c, rfl⟩ := (c2 F).mkQ_surjective z
  change bracketMap F ((c2 F).mkQ a)
    (normalProduct F ((c2 F).mkQ b) ((c2 F).mkQ c)) = _
  simp only [normalProduct_mk, show ∀ u v : V,
    bracketMap F ((c2 F).mkQ u) ((c2 F).mkQ v) = (c2 F).mkQ (μ 0 u v) from fun _ _ => rfl]
  change (c2 F).mkQ (μ 0 a (μ (-1) b c)) =
    normalProduct F ((c2 F).mkQ (μ 0 a b)) ((c2 F).mkQ c) +
      normalProduct F ((c2 F).mkQ b) ((c2 F).mkQ (μ 0 a c))
  rw [normalProduct_mk, normalProduct_mk, ← map_add]
  exact congrArg (c2 F).mkQ
    (PositiveIndecomposableLieQuotient.zero_mode_derivation F (-1) a b c)

section Cotangent

open PositiveIndecomposableLieQuotient (PositiveSector ambientC1 c1 Classes positiveProduct)
variable (P : PositiveSector F)

private theorem translation_positive (a : V) : F.translation a ∈ P.carrier := by
  obtain ⟨c, p, rfl⟩ := P.vacuum_positive a
  simpa only [map_add, map_smul, F.translation_vacuum, smul_zero, zero_add] using
    P.translation_mem p p.property

private theorem c2_le_c1 : c2 F ≤ ambientC1 F P := by
  apply Submodule.span_le.mpr
  rintro z ⟨a, b, rfl⟩
  have ht : μ (-1) (F.translation a) b = μ (-2) a b := by
    simpa using translated_negative F a b (-1) (by omega)
  rw [← ht]
  obtain ⟨c, p, rfl⟩ := P.vacuum_positive b
  rw [map_add, map_smul]
  change c • μ (-1) (F.translation a) F.vacuum + μ (-1) (F.translation a) p ∈ _
  rw [show μ (-1) (F.translation a) F.vacuum = F.translation a from F.creation _]
  exact (ambientC1 F P).add_mem
    ((ambientC1 F P).smul_mem c
      (PositiveIndecomposableLieQuotient.translation_mem_c1 F P a))
    (Submodule.subset_span (Or.inr
      ⟨F.translation a, translation_positive F P a, p, p.property, rfl⟩))

/-- The image of the positive states, as a Lie subalgebra of the Poisson quotient. -/
def positiveImage : LieSubalgebra ℂ (Quotient F) where
  toSubmodule := P.carrier.map (c2 F).mkQ
  lie_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨μ 0 a b, P.zero_mem a ha b hb, (bracket_mk F a b).symm⟩

private theorem positive_left_mul (r : Quotient F) {x : Quotient F}
    (hx : x ∈ positiveImage F P) : r * x ∈ positiveImage F P := by
  obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective r
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨c, p, rfl⟩ := P.vacuum_positive a
  have hv : μ (-1) F.vacuum b = b := by
    change ((F.stateField F.vacuum)[[-1]]) b = b
    rw [F.vacuum_field, identity_modes]
    simp
  change (c2 F).mkQ (μ (-1) (c • F.vacuum + p) b) ∈ _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv]
  exact ⟨c • b + μ (-1) p b,
    P.carrier.add_mem (P.carrier.smul_mem c hb) (P.normal_mem p p.property b hb), rfl⟩

/-- The positive image is a ring ideal, using the vacuum-plus-positive spanning law. -/
def positiveIdeal : Ideal (Quotient F) where
  carrier := positiveImage F P
  zero_mem' := (positiveImage F P).zero_mem
  add_mem' := (positiveImage F P).add_mem
  smul_mem' r _ hx := positive_left_mul F P r hx

/-- The complex span of products of two elements of the positive image. -/
def squareSpan : Submodule ℂ (Quotient F) :=
  Submodule.span ℂ {z | ∃ x ∈ positiveImage F P, ∃ y ∈ positiveImage F P, x * y = z}

private theorem square_left_mul (r : Quotient F) {x : Quotient F}
    (hx : x ∈ squareSpan F P) : r * x ∈ squareSpan F P := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [← mul_assoc]
      exact Submodule.subset_span ⟨r * a, positive_left_mul F P r ha, b, hb, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => simpa only [mul_add] using (squareSpan F P).add_mem ha hb
  | smul c a _ ha => simpa only [mul_smul_comm] using (squareSpan F P).smul_mem c ha

private def squareIdeal : Ideal (Quotient F) where
  carrier := squareSpan F P
  zero_mem' := (squareSpan F P).zero_mem
  add_mem' := (squareSpan F P).add_mem
  smul_mem' r _ hx := square_left_mul F P r hx

/-- The product span is exactly the ordinary ring-theoretic square of the ideal. -/
theorem squareSpan_eq_ideal_square :
    squareSpan F P = ((positiveIdeal F P)^2).restrictScalars ℂ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨a, ha, b, hb, rfl⟩
    exact (pow_two (positiveIdeal F P)).symm ▸ Ideal.mul_mem_mul ha hb
  · have h : (positiveIdeal F P)^2 ≤ squareIdeal F P := by
      rw [pow_two]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    exact h

private theorem square_bracket (x : Quotient F) (hx : x ∈ positiveImage F P)
    {y : Quotient F} (hy : y ∈ squareSpan F P) : ⁅x, y⁆ ∈ squareSpan F P := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [leibniz]
      exact (squareSpan F P).add_mem
        (Submodule.subset_span ⟨⁅x, a⁆, (positiveImage F P).lie_mem hx ha, b, hb, rfl⟩)
        (Submodule.subset_span ⟨a, ha, ⁅x, b⁆, (positiveImage F P).lie_mem hx hb, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => simpa only [lie_add] using (squareSpan F P).add_mem ha hb
  | smul r a _ ha => simpa only [lie_smul] using (squareSpan F P).smul_mem r ha

/-- The square is a Lie ideal in the positive image, by the Poisson Leibniz law. -/
def squareLieIdeal : LieIdeal ℂ (positiveImage F P) where
  toSubmodule := (((positiveIdeal F P)^2).restrictScalars ℂ).comap
    (positiveImage F P).toSubmodule.subtype
  lie_mem := by
    intro x y hy
    have hy' : (y : Quotient F) ∈ squareSpan F P := by
      rw [squareSpan_eq_ideal_square]
      exact hy
    have h := square_bracket F P x x.property hy'
    rw [squareSpan_eq_ideal_square] at h
    exact h

/-- First-order Poisson classes of the positive image. -/
abbrev Cotangent := (positiveImage F P) ⧸ squareLieIdeal F P

private theorem image_c1_eq_square :
    (ambientC1 F P).map (c2 F).mkQ = squareSpan F P := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro z (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · change (c2 F).mkQ (F.translation a) ∈ squareSpan F P
      rw [translation_zero]
      exact (squareSpan F P).zero_mem
    · exact Submodule.subset_span
        ⟨(c2 F).mkQ a, ⟨a, ha, rfl⟩, (c2 F).mkQ b, ⟨b, hb, rfl⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨μ (-1) a b, Submodule.subset_span (Or.inr ⟨a, ha, b, hb, rfl⟩), rfl⟩

private def positiveProjection : P.carrier →ₗ[ℂ] positiveImage F P :=
  ((c2 F).mkQ.comp P.carrier.subtype).codRestrict (positiveImage F P).toSubmodule
    (fun a => ⟨a, a.property, rfl⟩)

private def toCotangent : P.carrier →ₗ[ℂ] Cotangent F P :=
  (squareLieIdeal F P).toSubmodule.mkQ.comp (positiveProjection F P)

private theorem cotangent_kernel : (toCotangent F P).ker = c1 F P := by
  ext a
  change (squareLieIdeal F P).toSubmodule.mkQ (positiveProjection F P a) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (c2 F).mkQ a ∈ ((positiveIdeal F P)^2).restrictScalars ℂ ↔
    (a : V) ∈ ambientC1 F P
  rw [← squareSpan_eq_ideal_square, ← image_c1_eq_square]
  change (a : V) ∈ ((ambientC1 F P).map (c2 F).mkQ).comap (c2 F).mkQ ↔ _
  rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (c2_le_c1 F P)]

private theorem cotangent_surjective : Function.Surjective (toCotangent F P) := by
  intro x
  obtain ⟨y, rfl⟩ := (squareLieIdeal F P).toSubmodule.mkQ_surjective x
  obtain ⟨a, ha, eq⟩ := y.property
  refine ⟨⟨a, ha⟩, ?_⟩
  apply congrArg (squareLieIdeal F P).toSubmodule.mkQ
  exact Subtype.ext eq

private def cotangentLinearEquiv : Classes F P ≃ₗ[ℂ] Cotangent F P :=
  (Submodule.quotEquivOfEq (c1 F P) (toCotangent F P).ker
    (cotangent_kernel F P).symm).trans
    ((toCotangent F P).quotKerEquivOfSurjective (cotangent_surjective F P))

/-- The positive C1 Lie algebra is the first-order Poisson Lie algebra. -/
def c1CotangentEquiv : Classes F P ≃ₗ⁅ℂ⁆ Cotangent F P :=
  { cotangentLinearEquiv F P with
    map_lie' := by
      intro x y
      obtain ⟨a, rfl⟩ := (c1 F P).mkQ_surjective x
      obtain ⟨b, rfl⟩ := (c1 F P).mkQ_surjective y
      change toCotangent F P (positiveProduct F P a b) =
        ⁅toCotangent F P a, toCotangent F P b⁆
      apply congrArg (squareLieIdeal F P).toSubmodule.mkQ
      apply Subtype.ext
      exact (bracket_mk F a b).symm }

end Cotangent

section VacuumAugmentation

open PositiveIndecomposableLieQuotient (PositiveSector ambientC1)
variable (P : PositiveSector F)

/-- An independent splitting of the vacuum line from the positive sector. -/
structure VacuumCoefficient where
  coefficient : V →ₗ[ℂ] ℂ
  vacuum : coefficient F.vacuum = 1
  positive : ∀ a ∈ P.carrier, coefficient a = 0

private theorem c1_positive : ambientC1 F P ≤ P.carrier := by
  apply Submodule.span_le.mpr
  rintro x (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
  · exact P.translation_mem a ha
  · exact P.normal_mem a ha b hb

private theorem vacuum_normal (a : V) : μ (-1) F.vacuum a = a := by
  change ((F.stateField F.vacuum)[[-1]]) a = a
  rw [F.vacuum_field, identity_modes]
  simp

variable (A : VacuumCoefficient F P)

private theorem coefficient_kills_c2 : c2 F ≤ A.coefficient.ker := by
  intro a ha
  exact A.positive a (c1_positive F P (c2_le_c1 F P ha))

private theorem coefficient_normal (a b : V) :
    A.coefficient (μ (-1) a b) = A.coefficient a * A.coefficient b := by
  obtain ⟨c, p, rfl⟩ := P.vacuum_positive a
  obtain ⟨d, q, rfl⟩ := P.vacuum_positive b
  have created (v : V) : μ (-1) v F.vacuum = v := F.creation v
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    vacuum_normal, created, A.vacuum, A.positive p p.property,
    A.positive q q.property, A.positive _ (P.normal_mem p p.property q q.property),
    smul_eq_mul, mul_one, add_zero, mul_zero]
  exact mul_comm d c

/-- The algebra augmentation is derived from the vacuum coefficient. -/
def augmentation : Quotient F →ₐ[ℂ] ℂ where
  __ := ((c2 F).liftQ A.coefficient (coefficient_kills_c2 F P A)).toAddMonoidHom
  map_one' := A.vacuum
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (c2 F).mkQ_surjective y
    exact coefficient_normal F P A a b
  commutes' r := by
    change A.coefficient (r • F.vacuum) = r
    rw [map_smul, A.vacuum, smul_eq_mul, mul_one]

/-- The positive image is precisely the kernel of the derived augmentation. -/
theorem augmentation_kernel (x : Quotient F) :
    augmentation F P A x = 0 ↔ x ∈ positiveImage F P := by
  obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
  constructor
  · intro ha
    obtain ⟨c, p, eq⟩ := P.vacuum_positive a
    have hc : c = 0 := by
      change A.coefficient a = 0 at ha
      rw [eq, map_add, map_smul, A.vacuum, A.positive p p.property,
        smul_eq_mul, mul_one, add_zero] at ha
      exact ha
    refine ⟨p, p.property, ?_⟩
    rw [eq, hc, zero_smul, zero_add]
  · rintro ⟨b, hb, eq⟩
    rw [← eq]
    exact A.positive b hb

/-- The augmentation is Poisson: every ordinary zero-mode bracket vanishes there. -/
theorem augmentation_bracket (x y : Quotient F) : augmentation F P A ⁅x, y⁆ = 0 := by
  obtain ⟨a, rfl⟩ := (c2 F).mkQ_surjective x
  obtain ⟨b, rfl⟩ := (c2 F).mkQ_surjective y
  rw [bracket_mk]
  change A.coefficient (μ 0 a b) = 0
  obtain ⟨c, p, rfl⟩ := P.vacuum_positive a
  obtain ⟨d, q, rfl⟩ := P.vacuum_positive b
  have vac (v : V) : μ 0 F.vacuum v = 0 := by
    change ((F.stateField F.vacuum)[[0]]) v = 0
    rw [F.vacuum_field, identity_modes]
    simp
  have rvac (v : V) : μ 0 v F.vacuum = 0 := F.creativity v 0 (le_refl _)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, vac,
    rvac, smul_zero, zero_add, add_zero]
  exact A.positive _ (P.zero_mem p p.property q q.property)

end VacuumAugmentation

#print axioms squareSpan_eq_ideal_square
#print axioms augmentation
#print axioms c1CotangentEquiv
#print axioms augmentation_kernel
#print axioms augmentation_bracket
#print axioms mode_stability
#print axioms quotientRing
#print axioms quotientAlgebra
#print axioms instLieRingQuotient
#print axioms instLieAlgebraComplexQuotient
#print axioms leibniz

end
end D5.S3.VertexAlgebra.StateField.C2PoissonQuotient
