import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.FixedCarrierGramRank.Lower
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Ring

/-! A bias in the cross-overlap reading can make a low-rank kernel appear to realize
the forbidden saturated pair. The reflected Gram and contrast readouts audit the quadratic
expansion and field inequality used by the saturation proof. -/

namespace Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open LeanInformationAudit
open scoped Matrix BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private def generator : unitary (Plane 3) :=
  rotation 3 (1 / 7) (4 / 7) (by norm_num)

private theorem generator_infinite_order : ¬ IsOfFinOrder generator :=
  fun horder => Admissible.two_mul_not_integral (r := 1 / 7) (by norm_num [Admissible]) (by
    obtain ⟨n, hn, hp⟩ := (Submonoid.isOfFinOrder_coe.mpr horder).exists_pow_eq_one
    have hi : IsIntegral ℤ generator.val := IsIntegral.of_pow hn (hp ▸ isIntegral_one)
    have ht := ((isIntegral_iff_trace_norm (A := ℤ) _).mp hi).1
    simpa only [QuadraticAlgebra.trace_def, zero_mul, add_zero, generator, rotation] using ht)

private theorem calibrationCharacter_injective : Function.Injective (character generator) := by
  have hvalues : ∀ i j : ZMod 6, (cyclic i).val = (cyclic j).val → i = j := by
    decide +kernel
  have hroots : ∀ i : ZMod 6, (cyclic i ^ (6 : ℕ)).val = 1 := by decide +kernel
  have hroot (i : ZMod 6) : cyclic i ^ (6 : ℕ) = 1 := Subtype.ext (hroots i)
  change Function.Injective (fun x : Carrier => cyclic x.1 * generator ^ x.2)
  refine (injective_mul_zpow_iff cyclic generator).mpr ⟨generator_infinite_order, ?_⟩
  intro i j hij hmem
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hperiod : generator ^ (n * (6 : ℤ)) = generator ^ (0 : ℤ) := by
    rw [zpow_mul, hn]
    simp [mul_pow, inv_pow, hroot]
  have hzero := injective_zpow_iff_not_isOfFinOrder.mpr generator_infinite_order hperiod
  have hnzero : n = 0 := (mul_eq_zero.mp hzero).resolve_right (by decide)
  exact hij (hvalues i j (congrArg Subtype.val
    (inv_mul_eq_one.mp (by simpa [hnzero] using hn.symm))))

/-- A separating kernel with one constant feature and two real phase features. -/
private def calibrationKernel (x y : Carrier) : ℚ :=
  (17 + (character generator (x - y)).val.re) / 18

private theorem calibrationKernel_apply (x y : Carrier) :
    calibrationKernel x y = (17 + (character generator x).val.re * (character generator y).val.re +
      3 * (character generator x).val.im * (character generator y).val.im) / 18 := by
  rw [calibrationKernel, character_sub, ← plane_re_div]
  ring

private theorem calibrationGram {n : ℕ} (v : Fin n → Carrier) :
    let M := Matrix.of fun i j => (calibrationKernel (v i) (v j) : ℝ)
    M.PosSemidef ∧ M.rank ≤ 4 := by
  classical
  let F : Matrix (Fin n) (Fin 3) ℝ := Matrix.of fun i =>
    ![1, (character generator (v i)).val.re, (character generator (v i)).val.im]
  let w : Fin 3 → ℝ := ![17 / 18, 1 / 18, 3 / 18]
  let M := Matrix.of fun i j => (calibrationKernel (v i) (v j) : ℝ)
  have hM : M = F * Matrix.diagonal w * Fᵀ := by
    ext i j
    simp [M, F, w, calibrationKernel_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  have hw : ∀ k, 0 ≤ w k := by
    intro k
    fin_cases k <;> norm_num [w]
  change M.PosSemidef ∧ M.rank ≤ 4
  rw [hM]
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hw).mul_mul_conjTranspose_same F
  · exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width F).trans (by simp)))

private theorem admissibleCalibration : IsGramKernel 4 calibrationKernel where
  symmetric x y := by simp only [calibrationKernel_apply]; ring
  translate x y z := by simp only [calibrationKernel, add_sub_add_right_eq_sub]
  normalized x := by
    rw [calibrationKernel_apply]
    have h := plane_norm (character generator x)
    rw [pow_two, pow_two] at h
    linear_combination h / 18
  bounds x y := by
    obtain ⟨hl, hu⟩ := abs_le.mp (plane_re_bound (by norm_num) (character generator (x - y)))
    unfold calibrationKernel
    constructor <;> linarith
  separates x y h := by
    let u := character generator (x - y)
    have hr : u.val.re = 1 := by
      change (17 + u.val.re) / 18 = 1 at h
      linarith
    have hn := plane_norm u
    have hi : u.val.im = 0 := by nlinarith
    have he : u = 1 := by
      apply Subtype.ext
      ext <;> simp [hr, hi, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    have hzero : character generator 0 = 1 := by decide +kernel
    exact sub_eq_zero.mp (calibrationCharacter_injective
      (he.trans hzero.symm))
  psd _ v := (calibrationGram v).1
  rank _ v := (calibrationGram v).2

private abbrev probe : Carrier := (3, 0)

private theorem calibrationOverlap : calibrationKernel 0 probe = 8 / 9 := by
  decide +kernel

private theorem noPhaseAtThird : ¬ ∃ b : ℚ, (1 / 3 : ℚ) ^ 2 + 3 * b ^ 2 = 1 := by
  rintro ⟨b, hb⟩
  have hs : IsSquare (8 / 27 : ℚ) := ⟨b, by nlinarith⟩
  exact (by norm_num : ¬ IsSquare (8 / 27 : ℚ)) hs

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : Carrier → Carrier → ℚ, Carrier) (fun _ => Carrier) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ p h => p.1 p.2 h) (fun e => nomatch e)

private def biased : Realization signature :=
  realize signature (fun _ p h => p.1 p.2 h - 2 / 9) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨calibrationKernel, probe⟩, 0, probe, ?_⟩
  change calibrationKernel probe 0 ≠ calibrationKernel probe probe
  rw [admissibleCalibration.symmetric probe 0, calibrationOverlap, admissibleCalibration.normalized]
  norm_num

private theorem biasedContrast :
    calibrationKernel 0 0 - biased.readout () ⟨calibrationKernel, probe⟩ 0 = 1 / 3 := by
  change calibrationKernel 0 0 - (calibrationKernel probe 0 - 2 / 9) = _
  rw [admissibleCalibration.normalized, admissibleCalibration.symmetric probe 0, calibrationOverlap]
  norm_num

private abbrev phaseArena : Arena where
  signature := signature
  Law R := ∀ {K : Carrier → Carrier → ℚ}, IsGramKernel 4 K →
    ∀ g h : Carrier, ∀ {d : ℚ}, d ≠ 0 → K 0 g = 1 - d ^ 2 →
    K 0 h - R.readout () ⟨K, g⟩ h = d → ∃ b : ℚ, d ^ 2 + 3 * b ^ 2 = 1

private theorem phaseRejected : ¬ phaseArena.Law biased := by
  intro law
  exact noPhaseAtThird (law admissibleCalibration probe 0 (d := 1 / 3) (by norm_num)
    (calibrationOverlap.trans (by norm_num)) biasedContrast)

private abbrev rankArena : Arena where
  signature := signature
  Law R := ∀ {K : Carrier → Carrier → ℚ}, IsGramKernel 4 K →
    ∀ g h : Carrier, K 0 g = 8 / 9 → K 0 h - R.readout () ⟨K, g⟩ h = 1 / 3 → False

private theorem rankRejected : ¬ rankArena.Law biased := by
  intro law
  exact law admissibleCalibration probe 0 calibrationOverlap biasedContrast

def phaseFamily : Registration phaseArena (type_of% @saturated_phase_constraint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@saturated_phase_constraint, biased, phaseRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity phaseArena.Law actual biased
    phaseRejected
  dependence := dependence

def rankFamily : Registration rankArena (type_of% @impossible_rank_four) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@impossible_rank_four, biased, rankRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rankArena.Law actual biased
    rankRejected
  dependence := dependence

def phaseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@saturated_phase_constraint) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.phaseUnit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.phaseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => p.1 p.2 h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Lower
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain",
        "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@impossible_rank_four) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.rankUnit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.rankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankArena ⟨rankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => p.1 p.2 h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Lower
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/- Read the quadratic contribution and perturb its square factor. -/
namespace ReflectedGram

universe g r

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type g, Σ _ : AddCommGroup G, Σ R : Type r, Σ _ : CommRing R,
      Σ _ : G → G → R, Σ _ : G, G)
    (fun p => p.2.2.1) (fun p => p.2.2.1)

private def actual : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, ring, K, g, h⟩ c =>
    letI := group
    letI := ring
    c ^ 2 * (2 * K 0 0 - (K 0 (g - h - h) + K (g - h - h) 0))) (fun e => nomatch e)

private def shifted : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, ring, K, g, h⟩ c =>
    letI := group
    letI := ring
    (c ^ 2 + 1) * (2 * K 0 0 - (K 0 (g - h - h) + K (g - h - h) 0))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{g,r}
  Law A := ∀ {G : Type g} [group : AddCommGroup G] {R : Type r} [ring : CommRing R]
      {K : G → G → R}, (∀ x y z, K (x + z) (y + z) = K x y) → ∀ (g h : G) (c : R),
    gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c] =
      2 * K 0 0 - (K 0 g + K g 0) - 2 * c * ((K 0 h - K g h) + (K h 0 - K h g)) +
        A.readout () ⟨G, group, R, ring, K, g, h⟩ c

private def calibration (x y : ULift.{g} ℤ) : ULift.{r} ℤ :=
  if x = y then 2 else 0

private theorem calibration_translate (x y z : ULift.{g} ℤ) :
    calibration.{g,r} (x + z) (y + z) = calibration.{g,r} x y := by
  simp [calibration]

private theorem calibration_gap :
    2 * calibration.{g,r} 0 0 - (calibration 0 1 + calibration 1 0) = 4 := by
  simp [calibration]
  rfl

private theorem shifted_fails : ¬ arena.{g,r}.Law shifted := by
  intro law
  have h := law (K := calibration.{g,r}) calibration_translate 1 0 0
  rw [reflected_gram_quadratic calibration_translate] at h
  have hgap : (4 : ULift.{r} ℤ) = 0 := by simpa [shifted, realize, calibration_gap] using h
  have bad := congrArg ULift.down hgap
  change (4 : ℤ) = 0 at bad
  norm_num at bad

private theorem dependence : ObservationalDependence signature.{g,r} actual := by
  intro i
  refine ⟨⟨ULift.{g} ℤ, inferInstance, ULift.{r} ℤ, inferInstance,
    calibration.{g,r}, 1, 0⟩, 0, 1, ?_⟩
  change (0 : ULift.{r} ℤ) ^ 2 *
      (2 * calibration.{g,r} 0 0 - (calibration 0 1 + calibration 1 0)) ≠
    (1 : ULift.{r} ℤ) ^ 2 *
      (2 * calibration.{g,r} 0 0 - (calibration 0 1 + calibration 1 0))
  rw [calibration_gap]
  intro h
  have bad := congrArg ULift.down h
  change (0 : ℤ) = 4 at bad
  norm_num at bad

def family : Registration arena.{g,r}
    (type_of% @Omega.Geometry.FixedCarrierGramRank.reflected_gram_quadratic.{g,r}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@Omega.Geometry.FixedCarrierGramRank.reflected_gram_quadratic.{g,r}, shifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Omega.Geometry.FixedCarrierGramRank.reflected_gram_quadratic.{g,r})
    (Realization signature.{g,r}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.ReflectedGram.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.ReflectedGram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,r}⟩
  objectArena := .source ⟨arena.{g,r}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,r} ⟨family.{g,r}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,r} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Lower
    definition := none
    coordinates := #[0, 2, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReflectedGram

namespace ReflectedContrast

universe g r

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type g, Σ _ : AddCommGroup G, Σ R : Type r, Σ _ : G → G → R, G)
    (fun p => p.1) (fun p => p.2.2.1)

private def actual : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, K, _⟩ x =>
    letI := group
    K 0 x) (fun e => nomatch e)

/- At the diagonal, substitute the overlap with the fixed theorem point. -/
private def overlapAtDiagonal : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, K, g⟩ x =>
    letI := group
    open Classical in
    if x = 0 then K 0 g else K 0 x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{g,r}
  Law A := ∀ {G : Type g} [group : AddCommGroup G] {R : Type r} [Field R]
      [LinearOrder R] [IsStrictOrderedRing R] {K : G → G → R}
      (g h : G), (∀ x y, K x y = K y x) →
      (∀ x y z, K (x + z) (y + z) = K x y) →
      (∀ c : R, 0 ≤ gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c]) →
      (K 0 h - K g h) ^ 2 ≤ (A.readout () ⟨G, group, R, K, g⟩ 0 - K 0 g) *
        (A.readout () ⟨G, group, R, K, g⟩ 0 - K 0 (g - h - h))

private local instance liftedRatOrder : IsStrictOrderedRing (ULift.{r} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl

private def calibration (x y : ULift.{g} ℤ) : ULift.{r} ℚ :=
  if x = y then 2 else 1

private theorem calibration_symm (x y : ULift.{g} ℤ) :
    calibration.{g,r} x y = calibration y x := by
  simp [calibration, eq_comm]

private theorem calibration_translate (x y z : ULift.{g} ℤ) :
    calibration.{g,r} (x + z) (y + z) = calibration x y := by
  simp [calibration]

private theorem overlapAtDiagonal_fails : ¬ arena.{g,r}.Law overlapAtDiagonal := by
  intro law
  have hone : calibration.{g,r} 0 1 = 1 := by simp [calibration]
  have htwo : calibration.{g,r} 0 0 = 2 := by simp [calibration]
  have hpos (c : ULift.{r} ℚ) :
      0 ≤ gramQuadratic calibration.{g,r} ![0, 1, 0, 1 - 0] ![1, -1, -c, c] := by
    rw [reflected_gram_quadratic calibration_translate]
    simp only [sub_zero, htwo, calibration_symm 1 0, hone]
    calc
      _ = 2 * (c - 1) ^ 2 := by ring
      _ ≥ 0 := mul_nonneg (by norm_num) (sq_nonneg _)
  have bad := law (K := calibration.{g,r}) 1 0 calibration_symm calibration_translate hpos
  have hread :
      overlapAtDiagonal.readout () ⟨ULift.{g} ℤ, inferInstance, ULift.{r} ℚ,
        calibration.{g,r}, 1⟩ 0 = 1 := by
    simp [overlapAtDiagonal, realize, hone]
  rw [hread] at bad
  simp only [sub_zero, htwo, calibration_symm 1 0, hone] at bad
  change (2 - 1 : ℚ) ^ 2 ≤ (1 - 1) * (1 - 1) at bad
  norm_num at bad

private theorem dependence : ObservationalDependence signature.{g,r} actual := by
  intro i
  refine ⟨⟨ULift.{g} ℤ, inferInstance, ULift.{r} ℚ, calibration.{g,r}, 1⟩, 0, 1, ?_⟩
  change calibration.{g,r} 0 0 ≠ calibration.{g,r} 0 1
  simp [calibration]

def family : Registration arena.{g,r}
    (type_of% @Omega.Geometry.FixedCarrierGramRank.reflected_contrast_bound.{g,r}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@Omega.Geometry.FixedCarrierGramRank.reflected_contrast_bound.{g,r},
      overlapAtDiagonal, overlapAtDiagonal_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ overlapAtDiagonal_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Omega.Geometry.FixedCarrierGramRank.reflected_contrast_bound.{g,r})
    (Realization signature.{g,r}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.ReflectedContrast.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower.ReflectedContrast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,r}⟩
  objectArena := .source ⟨arena.{g,r}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,r} ⟨family.{g,r}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,r} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Lower
    definition := none
    coordinates := #[0, 2, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReflectedContrast

end
end Reg.D5.S3.Geometry.FixedCarrierGramRank.Lower
