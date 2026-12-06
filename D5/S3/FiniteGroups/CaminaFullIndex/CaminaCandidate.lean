/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_counterexample; premises=D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.singerExponentIndices
   digest: The semilinear group and its Jordan and Singer centralizers. -/
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaFullIndex
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaProjective
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases

/-! The semilinear group and its Jordan and Singer centralizers. -/

set_option autoImplicit false

noncomputable section

/-! The specific semilinear group in issue #40676 and its exact proof obligations. -/

namespace Camina.Counterexample

open scoped MatrixGroups
open SemidirectProduct

instance field64Prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Field64 := GaloisField 2 6
abbrev Linear := GL (Fin 3) Field64
abbrev Projective := PGL(3, Field64)
abbrev PSL := Matrix.ProjectiveSpecialLinearGroup (Fin 3) Field64

instance projectiveFinite : Finite Projective :=
  Finite.of_surjective Matrix.ProjGenLinGroup.mk Matrix.ProjGenLinGroup.mk_surjective

/-- The fourth-power Frobenius on the field with 64 elements. -/
def sigma : Field64 ≃ₐ[ZMod 2] Field64 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) Field64 ^ 2

theorem sigma_apply (x : Field64) : sigma x = x ^ 4 := by
  change ((⇑(FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) Field64))^[2]) x = _
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  rfl

abbrev FieldFactor := Subgroup.zpowers sigma

theorem card_fieldFactor : Nat.card FieldFactor = 3 := by
  rw [Nat.card_zpowers, sigma, orderOf_pow' _ (by decide),
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank 2 (by decide : 6 ≠ 0)]
  decide

instance fieldFactorFinite : Finite FieldFactor :=
  Nat.finite_of_card_ne_zero (by rw [card_fieldFactor]; decide)

private def forgetBase : (Field64 ≃ₐ[ZMod 2] Field64) →* (Field64 ≃+* Field64) where
  toFun := AlgEquiv.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The cyclic field factor acts on PGL by applying Frobenius to each matrix entry. -/
def fieldAction : FieldFactor →* MulAut Projective :=
  (pglAction (Fin 3) Field64).comp (forgetBase.comp (Subgroup.zpowers sigma).subtype)

abbrev Candidate := Projective ⋊[fieldAction] FieldFactor

instance candidateFinite : Finite Candidate := Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- The copy of PSL in the candidate group. -/
def pslEmbedding : PSL →* Candidate :=
  (inl : Projective →* Candidate).comp Matrix.ProjectiveSpecialLinearGroup.toPGL

theorem pslEmbedding_injective : Function.Injective pslEmbedding :=
  inl_injective.comp Matrix.ProjectiveSpecialLinearGroup.toPGL_injective

abbrev pslImage := pslEmbedding.range

theorem card_candidate : Nat.card Candidate = 844215551262720 := by
  let _ := Fintype.ofFinite Field64
  have hF : Fintype.card Field64 = 64 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
    decide
  have h := card_scalar_mul_card_pgl_image (⊤ : Subgroup Linear) le_top
  rw [Subgroup.map_top, Matrix.ProjGenLinGroup.mk.range_eq_top_of_surjective
    Matrix.ProjGenLinGroup.mk_surjective, Subgroup.card_top, Subgroup.card_top] at h
  rw [Nat.card_units, Nat.card_eq_fintype_card (α := Field64), hF, Matrix.card_GL_field,
    hF, Fin.prod_univ_three] at h
  have hPGL : Nat.card Projective = 281405183754240 :=
    (Nat.eq_div_of_mul_eq_right (by decide : 64 - 1 ≠ 0) h).trans (by decide)
  rw [SemidirectProduct.card, hPGL, card_fieldFactor]

/-- The regular unipotent Jordan block, with entries in the prime subfield. -/
private def jordanPrimeField : GL (Fin 3) (ZMod 2) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1, 0; 0, 1, 1; 0, 0, 1] (by
    simp [Matrix.det_fin_three])

def jordan : Linear :=
  Matrix.GeneralLinearGroup.map (algebraMap (ZMod 2) Field64) jordanPrimeField

private theorem jordan_trace : Matrix.trace (jordan : Matrix (Fin 3) (Fin 3) Field64) = 1 := by
  change Matrix.trace ((jordanPrimeField : Matrix (Fin 3) (Fin 3) (ZMod 2)).map
    (algebraMap (ZMod 2) Field64)) = 1
  rw [← AddMonoidHom.map_trace]
  have hp : Matrix.trace (jordanPrimeField : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 1 := by
    rw [Matrix.trace_fin_three]
    change (1 + 1 + 1 : ZMod 2) = 1
    decide
  rw [hp, map_one]

abbrev jordanProjective : Projective := Matrix.ProjGenLinGroup.mk jordan

private theorem fieldAction_fixes_jordan (s : FieldFactor) :
    fieldAction s jordanProjective = jordanProjective := by
  change pglAut s.1.toRingEquiv (Matrix.ProjGenLinGroup.mk jordan) =
    Matrix.ProjGenLinGroup.mk jordan
  rw [pglAut_mk]
  congr 1
  apply Units.ext
  ext i j
  change Matrix.GeneralLinearGroup.map s.1.toRingHom jordan i j = jordan i j
  rw [jordan, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
  exact s.1.commutes _

private theorem card_centralizer_jordan :
    Nat.card (Subgroup.centralizer ({(inl jordanProjective : Candidate)} : Set Candidate)) =
      Nat.card (Subgroup.centralizer ({jordanProjective} : Set Projective)) * 3 := by
  rw [card_centralizer_inl_of_all_outer_conjugacy, card_fieldFactor]
  intro s
  rw [fieldAction_fixes_jordan]

private theorem card_pgl_centralizer_jordan :
    63 * Nat.card (Subgroup.centralizer ({jordanProjective} : Set Projective)) =
      Nat.card (Subgroup.centralizer ({jordan} : Set Linear)) := by
  have hu : Nat.card Field64ˣ = 63 := by
    rw [Nat.card_units, GaloisField.card 2 6 (by decide)]
    decide
  rw [← hu]
  exact card_scalar_mul_card_pgl_centralizer jordan fun b u =>
    scalar_twist_eq_one_of_trace_ne_zero jordan b u (by rw [jordan_trace]; exact one_ne_zero)

/-- The matrix underlying the regular unipotent Jordan element. -/
theorem jordan_matrix :
    (jordan : Matrix (Fin 3) (Fin 3) Field64) = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jordan, jordanPrimeField, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private def jordanCommutantMatrix (a b c : Field64) : Matrix (Fin 3) (Fin 3) Field64 :=
  !![a, b, c; 0, a, b; 0, 0, a]

private theorem det_jordanCommutantMatrix (a b c : Field64) :
    (jordanCommutantMatrix a b c).det = a * a * a := by
  simp [jordanCommutantMatrix, Matrix.det_fin_three]

private theorem commute_jordanCommutantMatrix (a b c : Field64) :
    jordanCommutantMatrix a b c * (jordan : Matrix (Fin 3) (Fin 3) Field64) =
    (jordan : Matrix (Fin 3) (Fin 3) Field64) * jordanCommutantMatrix a b c := by
  rw [jordan_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jordanCommutantMatrix, Matrix.mul_apply, Fin.sum_univ_three, add_comm]

private theorem eq_jordanCommutantMatrix (m : Matrix (Fin 3) (Fin 3) Field64)
    (hm : m * (jordan : Matrix (Fin 3) (Fin 3) Field64) = jordan.val * m) :
    m = jordanCommutantMatrix (m 0 0) (m 0 1) (m 0 2) := by
  rw [jordan_matrix] at hm
  have entry i j := congrArg (fun a : Matrix (Fin 3) (Fin 3) Field64 => a i j) hm
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at entry
  have h10 : m 1 0 = 0 := by simpa using (entry 0 0).symm
  have h20 : m 2 0 = 0 := by simpa using (entry 1 0).symm
  have h21 : m 2 1 = 0 := by simpa [h10] using (entry 1 1).symm
  have h11 : m 1 1 = m 0 0 := by
    apply add_left_cancel (a := m 0 1)
    simpa [add_comm (m 0 0) (m 0 1)] using (entry 0 1).symm
  have h22 : m 2 2 = m 0 0 := by
    apply add_left_cancel (a := m 1 2)
    simpa [h11, add_comm (m 0 0) (m 1 2)] using (entry 1 2).symm
  have h12 : m 1 2 = m 0 1 := by
    apply add_left_cancel (a := m 0 2)
    simpa [add_comm (m 0 1) (m 0 2)] using (entry 0 2).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jordanCommutantMatrix, h10, h20, h21, h11, h22, h12]

/-- The units commuting with the Jordan block are the upper-triangular
Toeplitz matrices with a nonzero diagonal entry. -/
private def jordanCentralizerEquiv :
    (Field64ˣ × Field64 × Field64) ≃ Subgroup.centralizer ({jordan} : Set Linear) := by
  let make : Field64ˣ × Field64 × Field64 → Subgroup.centralizer ({jordan} : Set Linear) :=
    fun ⟨a, b, c⟩ => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
      (jordanCommutantMatrix a b c) (by
        rw [det_jordanCommutantMatrix]
        exact mul_ne_zero (mul_ne_zero a.ne_zero a.ne_zero) a.ne_zero),
      Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext (commute_jordanCommutantMatrix a b c))⟩
  refine Equiv.ofBijective make ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have entry i j := congrArg (fun m : Subgroup.centralizer ({jordan} : Set Linear) =>
      (m.1 : Matrix (Fin 3) (Fin 3) Field64) i j) h
    have ha : a = a' := Units.ext (entry 0 0)
    have hb : b = b' := entry 0 1
    have hc : c = c' := entry 0 2
    rw [ha, hb, hc]
  · intro x
    let m : Matrix (Fin 3) (Fin 3) Field64 := x.1
    have hxmat : m = jordanCommutantMatrix (m 0 0) (m 0 1) (m 0 2) :=
      eq_jordanCommutantMatrix m
        (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp x.2))
    have hdet : m.det ≠ 0 := x.1.det.ne_zero
    have ha : m 0 0 ≠ 0 := by
      intro hzero
      exact hdet (calc
        m.det = (jordanCommutantMatrix (m 0 0) (m 0 1) (m 0 2)).det := congrArg Matrix.det hxmat
        _ = 0 := by simp [det_jordanCommutantMatrix, hzero])
    refine ⟨⟨Units.mk0 (m 0 0) ha, m 0 1, m 0 2⟩, ?_⟩
    exact Subtype.ext (Units.ext hxmat.symm)

private theorem card_linear_centralizer_jordan :
    Nat.card (Subgroup.centralizer ({jordan} : Set Linear)) = 63 * 64 ^ 2 := by
  rw [← Nat.card_congr jordanCentralizerEquiv, Nat.card_prod, Nat.card_prod, Nat.card_units,
    GaloisField.card 2 6 (by decide)]
  decide

theorem card_centralizer_jordan_exact :
    Nat.card (Subgroup.centralizer ({(inl jordanProjective : Candidate)} : Set Candidate)) =
      12288 := by
  have h := card_pgl_centralizer_jordan
  rw [card_linear_centralizer_jordan] at h
  have hPGL := Nat.eq_div_of_mul_eq_right (by decide : 63 ≠ 0) h
  rw [card_centralizer_jordan, hPGL]
  decide

/-- Exact universal base-group obligation for this concrete semidirect product. -/
def BaseCentralizersDivisible : Prop :=
  ∀ x : Projective, 3 ∣ Nat.card (Subgroup.centralizer ({(inl x : Candidate)} : Set Candidate))

/-- For a base-group element it suffices to find the factor three in PGL or
to identify its projective conjugacy class as the regular unipotent class. -/
theorem base_centralizers_divisible_of_cases
    (h : ∀ x : Projective,
      3 ∣ Nat.card (Subgroup.centralizer ({x} : Set Projective)) ∨
        IsConj x jordanProjective) : BaseCentralizersDivisible := by
  intro x
  rcases h x with hd | hc
  · rw [card_centralizer_inl]
    exact hd.mul_right _
  · have hc' : IsConj (inl x : Candidate) (inl jordanProjective) :=
      (inl : Projective →* Candidate).map_isConj hc
    rw [card_centralizer_eq_of_isConj hc', card_centralizer_jordan_exact]
    decide

theorem all_centralizers_divisible_of_base (h : BaseCentralizersDivisible) :
    ∀ x : Candidate, 3 ∣ Nat.card (Subgroup.centralizer ({x} : Set Candidate)) := by
  intro x
  by_cases hx : x.right = 1
  · obtain ⟨n, a⟩ := x
    change a = 1 at hx
    subst a
    exact h n
  · exact prime_dvd_card_centralizer_of_right_ne_one x Nat.prime_three card_fieldFactor hx

theorem not_conjecture_alternative_of_base (h : BaseCentralizersDivisible) :
    ¬ (FullIndex Candidate ∨
      (¬ IsSimpleGroup Candidate ∧ QuasiCentralPrime Candidate 2 ∧
        ∀ r, QuasiCentralPrime Candidate r → r = 2)) :=
  not_fullIndex_or_only_two_of_odd_prime Nat.prime_three (by decide)
    (all_centralizers_divisible_of_base h)

/-- To exhibit almost simplicity with this image of PSL, supply simplicity and
noncommutativity, plus the faithful semilinear action restricting to conjugation. -/
def AlmostSimpleWithPSL : Prop :=
  IsSimpleGroup pslImage ∧ ¬ IsMulCommutative pslImage ∧
    ∃ f : Candidate →* MulAut pslImage,
      Function.Injective f ∧ f.comp pslImage.subtype = MulAut.conj

/-- The Singer witness reduces to three linear statements: the size of the
commutant's units, the exclusion of scalar twists, and exclusion of the
nonidentity field cosets. -/
private theorem card_singer_centralizer_of_linear_data (z : Linear)
    (hcard : Nat.card (Subgroup.centralizer ({z} : Set Linear)) = 64 ^ 3 - 1)
    (hscalar : ∀ (b : Linear) (u : Field64ˣ),
      z * b * Matrix.GeneralLinearGroup.scalar (Fin 3) u = b * z → u = 1)
    (houter : ∀ (s : FieldFactor) (b : Linear) (u : Field64ˣ),
      z * Matrix.GeneralLinearGroup.scalar (Fin 3) u =
        b * Matrix.GeneralLinearGroup.map s.1.toRingHom z * b⁻¹ → s = 1) :
    Nat.card (Subgroup.centralizer
      ({(inl (Matrix.ProjGenLinGroup.mk z) : Candidate)} : Set Candidate)) = 4161 := by
  rw [card_centralizer_inl_of_no_outer_conjugacy]
  · have h := card_scalar_mul_card_pgl_centralizer z hscalar
    rw [hcard, Nat.card_units, GaloisField.card 2 6 (by decide)] at h
    exact (Nat.eq_div_of_mul_eq_right (by decide) h).trans (by decide)
  · intro s hs
    change IsConj (pglAut s.1.toRingEquiv (Matrix.ProjGenLinGroup.mk z))
      (Matrix.ProjGenLinGroup.mk z) at hs
    rw [pglAut_mk, pgl_isConj_mk_iff] at hs
    obtain ⟨b, u, hu⟩ := hs
    exact houter s b u hu

/-- One further centralizer order suffices for the exact numerical conclusions
once the universal base case has been proved. -/
private theorem exact_invariants_of_second_witness (h : BaseCentralizersDivisible) (z : Candidate)
    (hz : Nat.card (Subgroup.centralizer ({z} : Set Candidate)) = 4161) :
    centralizerGcd Candidate = 3 ∧ classSizeLcm Candidate = 281405183754240 ∧
      ∀ p, QuasiCentralPrime Candidate p ↔ p = 3 := by
  have hg : centralizerGcd Candidate = 3 :=
    centralizerGcd_eq_of_two_witnesses (inl jordanProjective) z
      (all_centralizers_divisible_of_base h) (by
      rw [card_centralizer_jordan_exact, hz]
      decide)
  refine ⟨hg, ?_, ?_⟩
  · rw [classSizeLcm_eq_card_div_centralizerGcd, hg, card_candidate]
  · intro p
    constructor
    · rintro ⟨hp, hpdiv⟩
      have hd := dvd_centralizerGcd_iff.mpr hpdiv
      rw [hg] at hd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    · rintro rfl
      exact ⟨Nat.prime_three, all_centralizers_divisible_of_base h⟩

open Algebra Module Polynomial IntermediateField

local instance : NeZero 3 := ⟨by decide⟩

private abbrev SingerExt := FiniteField.Extension Field64 2 3

/-- A generator of the multiplicative group of the cubic extension. -/
private def singerUnit : SingerExtˣ := (IsCyclic.exists_generator (α := SingerExtˣ)).choose

private theorem singerUnit_generator (x : SingerExtˣ) : x ∈ Subgroup.zpowers singerUnit :=
  (IsCyclic.exists_generator (α := SingerExtˣ)).choose_spec x

private theorem card_field64 : Nat.card Field64 = 64 :=
  GaloisField.card 2 6 (by decide)

private theorem card_singerExt : Nat.card SingerExt = 64 ^ 3 := by
  rw [FiniteField.natCard_extension, card_field64]

private theorem orderOf_singerUnit : orderOf singerUnit = 262143 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers singerUnit_generator, Nat.card_units, card_singerExt]
  decide

private theorem singerUnit_adjoin :
    IntermediateField.adjoin Field64 ({(singerUnit : SingerExt)} : Set SingerExt) = ⊤ := by
  rw [_root_.eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact zero_mem _
  obtain ⟨n, hn⟩ := singerUnit_generator (Units.mk0 x hx)
  have he : (singerUnit : SingerExt) ^ n = x := by
    simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using congrArg Units.val hn
  rw [← he]
  exact zpow_mem (mem_adjoin_simple_self Field64 (E := SingerExt) (singerUnit : SingerExt)) n

private def singerPowerBasis : PowerBasis Field64 SingerExt :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (singerUnit : SingerExt))
    singerUnit_adjoin

private theorem singerPowerBasis_gen : singerPowerBasis.gen = (singerUnit : SingerExt) :=
  PowerBasis.ofAdjoinSimpleEqTop_gen _ _

private theorem singerPowerBasis_dim : singerPowerBasis.dim = 3 := by
  rw [← singerPowerBasis.finrank, FiniteField.finrank_extension]

private def singerBasis : Basis (Fin 3) Field64 SingerExt :=
  singerPowerBasis.basis.reindex (finCongr singerPowerBasis_dim)

private abbrev SingerMatrix := Matrix (Fin 3) (Fin 3) Field64

private def singerMultiplication : SingerExtˣ →* Linear :=
  Units.map (Algebra.leftMulMatrix singerBasis).toMonoidHom

/-- Multiplication by the generator, expressed in a basis over the field of order 64. -/
private def singerLinear : Linear := singerMultiplication singerUnit

private abbrev singerToEnd : SingerMatrix ≃ₐ[Field64] Module.End Field64 SingerExt :=
  Matrix.toLinAlgEquiv singerBasis

private theorem singerToEnd_multiplication (u : SingerExtˣ) (x : SingerExt) :
    singerToEnd (singerMultiplication u).val x = (u : SingerExt) * x := by
  change Matrix.toLinAlgEquiv singerBasis (Algebra.leftMulMatrix singerBasis (u : SingerExt)) x = _
  rw [Algebra.leftMulMatrix_apply]
  change Matrix.toLinAlgEquiv singerBasis
    (LinearMap.toMatrixAlgEquiv singerBasis (Algebra.lmul Field64 SingerExt (u : SingerExt))) x = _
  rw [Matrix.toLinAlgEquiv_toMatrixAlgEquiv]
  rfl

/-- Evaluation at one recovers the multiplying unit from any linear centralizer element. -/
private def singerLinearCentralizerEquiv :
    SingerExtˣ ≃ Subgroup.centralizer ({singerLinear} : Set Linear) := by
  let embed : SingerExtˣ → Subgroup.centralizer ({singerLinear} : Set Linear) :=
    fun u => ⟨singerMultiplication u, Subgroup.mem_centralizer_singleton_iff.mpr
      ((Commute.all u singerUnit).map singerMultiplication).eq⟩
  apply Equiv.ofBijective embed
  constructor
  · intro u v h
    have hv := congrArg (fun b : Subgroup.centralizer ({singerLinear} : Set Linear) =>
      singerToEnd b.val.val 1) h
    apply Units.ext
    simpa only [embed, singerToEnd_multiplication, mul_one] using hv
  · intro b
    let f := singerToEnd b.val.val
    have hcomm (u : SingerExtˣ) : Commute b.val (singerMultiplication u) := by
      obtain ⟨n, hn⟩ := singerUnit_generator u
      rw [← hn, map_zpow]
      exact (show Commute b.val singerLinear from
        Subgroup.mem_centralizer_singleton_iff.mp b.property).zpow_right n
    have hmul (x : SingerExt) : f x = f 1 * x := by
      by_cases hx : x = 0
      · simp [hx, f]
      let u := Units.mk0 x hx
      have he := congrArg (fun a : Linear => singerToEnd a.val 1) (hcomm u).eq
      change singerToEnd (b.val.val * (singerMultiplication u).val) 1 =
        singerToEnd ((singerMultiplication u).val * b.val.val) 1 at he
      simp only [map_mul, Module.End.mul_apply, singerToEnd_multiplication, mul_one] at he
      exact he.trans (mul_comm _ _)
    have hnz : f 1 ≠ 0 := by
      intro h
      have hinv : singerToEnd b.val⁻¹.val * f = 1 := by
        rw [show f = singerToEnd b.val.val from rfl, ← map_mul]
        exact (congrArg singerToEnd (Units.inv_mul b.val)).trans (map_one singerToEnd)
      have himage : singerToEnd b.val⁻¹.val (f 1) = (1 : SingerExt) :=
        congrArg (fun g : Module.End Field64 SingerExt => g 1) hinv
      rw [h, map_zero] at himage
      exact zero_ne_one himage
    refine ⟨Units.mk0 (f 1) hnz, Subtype.ext (Units.ext (singerToEnd.injective ?_))⟩
    exact LinearMap.ext fun x => (singerToEnd_multiplication _ x).trans (hmul x).symm

private theorem card_linear_centralizer_singer :
    Nat.card (Subgroup.centralizer ({singerLinear} : Set Linear)) = 64 ^ 3 - 1 := by
  rw [← Nat.card_congr singerLinearCentralizerEquiv, Nat.card_units, card_singerExt]

private abbrev alpha : SingerExt := (singerUnit : SingerExt)

private theorem sigma_pow_apply (i : ℕ) (x : Field64) :
    (sigma ^ i) x = x ^ (4 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, sigma_apply, ← pow_mul, pow_succ]

private theorem fieldFactor_has_pow (s : FieldFactor) :
    ∃ i < 3, sigma ^ i = s.val := by
  have ho : orderOf sigma = 3 := by
    simpa only [← Nat.card_zpowers] using card_fieldFactor
  have hs : s.val ∈ Submonoid.powers sigma := mem_powers_iff_mem_zpowers.mpr s.property
  obtain ⟨i, hi⟩ := hs
  refine ⟨i % 3, Nat.mod_lt _ (by decide), ?_⟩
  rw [← ho, pow_mod_orderOf]
  exact hi

/-- Conjugation on matrices, viewed as an algebra map to transport polynomial identities. -/
private def singerConj (b : Linear) : SingerMatrix →ₐ[Field64] SingerMatrix where
  toFun a := b.val * a * b⁻¹.val
  map_zero' := by rw [mul_zero, zero_mul]
  map_one' := by rw [mul_one, Units.mul_inv]
  map_add' a c := by rw [mul_add, add_mul]
  map_mul' a c := by
    symm
    calc
      b.val * a * b⁻¹.val * (b.val * c * b⁻¹.val) =
          b.val * a * (b⁻¹.val * b.val) * c * b⁻¹.val := by
        simp only [mul_assoc]
      _ = b.val * (a * c) * b⁻¹.val := by rw [Units.inv_mul, mul_one, mul_assoc b.val a c]
  commutes' r := by
    calc
      b.val * algebraMap Field64 SingerMatrix r * b⁻¹.val =
          algebraMap Field64 SingerMatrix r * b.val * b⁻¹.val :=
        congrArg (· * b⁻¹.val) (Algebra.commutes r b.val).symm
      _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]

private theorem singerMatrix_scalar (u : Field64ˣ) :
    (Algebra.leftMulMatrix singerBasis) (algebraMap Field64 SingerExt (u : Field64)) =
      (Matrix.GeneralLinearGroup.scalar (Fin 3) u).val := by
  rw [AlgHom.commutes]
  rfl

private theorem singerRoot_of_twisted_conjugacy (s : Field64 ≃ₐ[ZMod 2] Field64)
    (b : Linear) (u : Field64ˣ)
    (h : singerLinear * Matrix.GeneralLinearGroup.scalar (Fin 3) u =
      b * Matrix.GeneralLinearGroup.map s.toRingHom singerLinear * b⁻¹) :
    aeval (alpha * algebraMap Field64 SingerExt (u : Field64))
      ((minpoly Field64 alpha).map s.toRingHom) = 0 := by
  let p := minpoly Field64 alpha
  let f := Algebra.leftMulMatrix singerBasis
  have hroot : aeval singerLinear.val p = 0 := by
    change aeval (f alpha) p = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  let m := s.toRingHom.mapMatrix (m := Fin 3)
  have hmap : (algebraMap Field64 SingerMatrix).comp s.toRingHom =
      m.comp (algebraMap Field64 SingerMatrix) := by
    ext1 x
    ext i j
    change (algebraMap Field64 SingerMatrix (s x)) i j =
      s ((algebraMap Field64 SingerMatrix x) i j)
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  have htwisted : aeval (m singerLinear.val) (p.map s.toRingHom) = 0 := by
    rw [← map_aeval_eq_aeval_map hmap, hroot, map_zero]
  have hconj :
      f (alpha * algebraMap Field64 SingerExt (u : Field64)) =
        singerConj b (m singerLinear.val) := by
    rw [map_mul, singerMatrix_scalar]
    exact congrArg Units.val h
  apply (Algebra.leftMulMatrix_injective singerBasis)
  rw [← aeval_algHom_apply, hconj, aeval_algHom_apply, htwisted, map_zero, map_zero]

private theorem singerRoot_frobenius (x : SingerExt) (h : aeval x (minpoly Field64 alpha) = 0) :
    ∃ j < 3, x = alpha ^ (64 ^ j) := by
  have h' : aeval x (minpoly Field64 singerPowerBasis.gen) = 0 := by
    rwa [singerPowerBasis_gen]
  let f := singerPowerBasis.lift x h'
  let e := AlgEquiv.ofBijective f f.injective.bijective_of_finite
  obtain ⟨j, hj, he⟩ := FiniteField.Extension.exists_frob_pow_eq Field64 2 3 e
  refine ⟨j, hj, ?_⟩
  have hx : e alpha = x := by
    change e (singerUnit : SingerExt) = x
    rw [← singerPowerBasis_gen]
    exact singerPowerBasis.lift_gen x h'
  rw [← hx, ← he, FiniteField.Extension.frob_iterate_apply, card_field64]

private theorem singerScalar_pow (u : Field64ˣ) :
    (algebraMap Field64 SingerExt (u : Field64)) ^ 63 = 1 := by
  rw [← map_pow, ← map_one (algebraMap Field64 SingerExt)]
  congr 1
  have hc : Nat.card Field64ˣ = 63 := by rw [Nat.card_units, card_field64]
  simpa only [hc, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg Units.val (pow_card_eq_one' (x := u))

private theorem singerExponents (i j : ℕ) (u : Field64ˣ)
    (h : alpha * algebraMap Field64 SingerExt (u : Field64) = alpha ^ (64 ^ j * 4 ^ i)) :
    (64 ^ j * 4 ^ i) ≡ 1 [MOD 4161] := by
  have hp := congrArg (fun x : SingerExt => x ^ 63) h
  simp only [mul_pow, singerScalar_pow, mul_one, ← pow_mul] at hp
  rw [Nat.mul_comm (64 ^ j * 4 ^ i) 63, pow_mul] at hp
  have he : (singerUnit ^ 63) ^ (64 ^ j * 4 ^ i) = (singerUnit ^ 63) ^ (1 : ℕ) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, pow_one] using hp.symm
  have hord : orderOf (singerUnit ^ 63) = 4161 := by
    rw [orderOf_pow' _ (by decide), orderOf_singerUnit]
    decide
  simpa only [hord] using (pow_eq_pow_iff_modEq.mp he)

private theorem singerExponentIndices :
    ∀ a b : Fin 3, (64 ^ (b : ℕ) * 4 ^ (a : ℕ)) ≡ 1 [MOD 4161] →
      (a : ℕ) = 0 ∧ (b : ℕ) = 0 := by decide

private theorem singerTwistedConjugacy
    (residueOne : ∀ a b : Fin 3, (64 ^ (b : ℕ) * 4 ^ (a : ℕ)) ≡ 1 [MOD 4161] →
      (a : ℕ) = 0 ∧ (b : ℕ) = 0)
    (i : ℕ) (hi : i < 3) (b : Linear) (u : Field64ˣ)
    (h : singerLinear * Matrix.GeneralLinearGroup.scalar (Fin 3) u =
      b * Matrix.GeneralLinearGroup.map (sigma ^ i).toRingHom singerLinear * b⁻¹) :
    i = 0 ∧ u = 1 := by
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) SingerExt
  let e := (frob ^ (2 * i)).toRingEquiv
  let y := alpha * algebraMap Field64 SingerExt (u : Field64)
  have he (x : SingerExt) : e x = x ^ (4 ^ i) := by
    change (frob ^ (2 * i)) x = _
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card, pow_mul]
    rfl
  have hmap :
      (algebraMap Field64 SingerExt).comp (sigma ^ i).toRingHom =
        e.toRingHom.comp (algebraMap Field64 SingerExt) := by
    ext1 x
    change algebraMap Field64 SingerExt ((sigma ^ i) x) = e (algebraMap Field64 SingerExt x)
    rw [sigma_pow_apply, he, map_pow]
  have hs : aeval (e.symm y) (minpoly Field64 alpha) = 0 := by
    apply e.injective
    change e.toRingHom (aeval (e.symm y) (minpoly Field64 alpha)) = e 0
    rw [map_aeval_eq_aeval_map hmap, show e.toRingHom (e.symm y) = y from e.apply_symm_apply y,
      map_zero]
    exact singerRoot_of_twisted_conjugacy _ b u h
  obtain ⟨j, hj, hx⟩ := singerRoot_frobenius _ hs
  have hy : y = alpha ^ (64 ^ j * 4 ^ i) := by
    rw [← e.apply_symm_apply y, hx, he, ← pow_mul]
  obtain ⟨rfl, rfl⟩ := residueOne ⟨i, hi⟩ ⟨j, hj⟩ (singerExponents i j u hy)
  have hu : alpha * algebraMap Field64 SingerExt (u : Field64) = alpha * 1 := by
    simpa only [pow_zero, mul_one, pow_one] using hy
  apply And.intro rfl
  apply Units.ext
  apply (algebraMap Field64 SingerExt).injective
  simpa only [Units.val_one, map_one] using mul_left_cancel₀ singerUnit.ne_zero hu

private theorem singer_scalar_twist (b : Linear) (u : Field64ˣ)
    (h : singerLinear * b * Matrix.GeneralLinearGroup.scalar (Fin 3) u = b * singerLinear) :
    u = 1 := by
  apply (singerTwistedConjugacy singerExponentIndices 0 (by decide) b u ?_).2
  have h' : singerLinear * Matrix.GeneralLinearGroup.scalar (Fin 3) u * b =
      b * singerLinear := by
    rwa [mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute u b, ← mul_assoc] at h
  rw [pow_zero]
  have hid : (1 : Field64 ≃ₐ[ZMod 2] Field64).toRingHom = RingHom.id _ := rfl
  rw [hid, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply]
  exact eq_mul_inv_iff_mul_eq.mpr h'

private theorem singer_field_component (s : FieldFactor) (b : Linear) (u : Field64ˣ)
    (h : singerLinear * Matrix.GeneralLinearGroup.scalar (Fin 3) u =
      b * Matrix.GeneralLinearGroup.map s.val.toRingHom singerLinear * b⁻¹) : s = 1 := by
  obtain ⟨i, hi, he⟩ := fieldFactor_has_pow s
  have h' := h
  rw [← he] at h'
  have hi' := (singerTwistedConjugacy singerExponentIndices i hi b u h').1
  exact Subtype.ext (he.symm.trans (hi' ▸ pow_zero sigma))

/-- The Singer element in the semilinear candidate group. -/
def singer : Candidate := inl (Matrix.ProjGenLinGroup.mk singerLinear)

theorem card_centralizer_singer_exact :
    Nat.card (Subgroup.centralizer ({singer} : Set Candidate)) = 4161 :=
  card_singer_centralizer_of_linear_data singerLinear card_linear_centralizer_singer
    singer_scalar_twist singer_field_component

theorem exact_invariants_of_base (h : BaseCentralizersDivisible) :
    centralizerGcd Candidate = 3 ∧ classSizeLcm Candidate = 281405183754240 ∧
      ∀ p, QuasiCentralPrime Candidate p ↔ p = 3 :=
  exact_invariants_of_second_witness h singer card_centralizer_singer_exact

end Camina.Counterexample
