import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import Reg.Support.FixedCarrierGramRank.ProductCriterion
import D5.S3.Geometry.FixedCarrierGramRank.Upper
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Readouts for the fixed-carrier rank-five construction and the reflected Gram identity. -/

namespace Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Carrier → Carrier → ℚ)
    (fun _ => Carrier) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ K x => K 0 x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ K x => K 0 x - 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {t d : ℚ},
    (∃ K : Carrier → Carrier → ℚ, IsGramKernelWithZero 5 K ∧
      R.readout () K (3, 0) = 0 ∧
      ∃ g h : Carrier, K 0 g = t ∧ K 0 h - K g h = d ∧
        K 0 h = (1 + d) / 2 ∧ K g h = (1 - d) / 2) ↔
    0 ≤ t ∧ d ^ 2 ≤ 1 - t

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨K, hK, hzero, _⟩ := (law (t := 1 / 2) (d := 0)).mpr (by norm_num)
  -- The perturbed zero requirement forces the off-diagonal entry outside [0, 1].
  change K 0 (3, 0) - 2 = 0 at hzero
  have hbound := (hK.toIsGramKernel.bounds 0 (3, 0)).2
  rw [sub_eq_zero.mp hzero] at hbound
  norm_num at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨K, hK, hzero, _⟩ :=
    (uniform_rank_five (t := 1 / 2) (d := 0)).mpr (by norm_num)
  refine ⟨K, 0, (3, 0), ?_⟩
  change K 0 0 ≠ K 0 (3, 0)
  rw [hK.toIsGramKernel.normalized 0, hzero]
  norm_num

def family : Registration arena (type_of% @uniform_rank_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_rank_five, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_rank_five) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ K x => K 0 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Character

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (unitary (Plane 3))
    (fun _ => Carrier) (fun _ => unitary (Plane 3))

private def actual : Realization signature :=
  realize signature (fun _ u x => character u x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨1, 0, (3, 0), by
    change character 1 0 ≠ character 1 (3, 0)
    decide +kernel⟩

private abbrev subArena : Arena where
  signature := signature
  Law R := ∀ (u : unitary (Plane 3)) (x y : Carrier),
    R.readout () u (x - y) = character u x / character u y

private theorem subRejected : ¬ subArena.Law rejected := by
  intro law
  have h := law 1 (3, 0) 0
  change 1 = character 1 (3, 0) / character 1 0 at h
  exact (by decide +kernel : 1 ≠ character 1 (3, 0) / character 1 0) h

def subFamily : Registration subArena (type_of% @character_sub) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_sub, rejected, subRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity subArena.Law actual rejected
    subRejected
  dependence := dependence

def subAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@character_sub) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Character.subUnit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Character.subFamily
  realizationSource := none
  generated := false
  arena := .source ⟨subArena⟩
  objectArena := .source ⟨subArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source subArena ⟨subFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ u x => character u x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Character

namespace Faithfulness

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => unitary (Plane 3)) (fun _ => Carrier → unitary (Plane 3))

private def actual : Realization signature :=
  realize signature (fun _ _ u => character u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ u : unitary (Plane 3),
    Function.Injective (R.readout () () u) ↔ ¬ IsOfFinOrder u

private def lag : unitary (Plane 3) := rotation 3 (-11 / 13) (4 / 13) (by norm_num)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hu : ¬ IsOfFinOrder lag := by
    intro horder
    apply Admissible.two_mul_not_integral (r := -11 / 13) (by norm_num [Admissible])
    obtain ⟨n, hn, hp⟩ := (Submonoid.isOfFinOrder_coe.mpr horder).exists_pow_eq_one
    have hi : IsIntegral ℤ lag.val := IsIntegral.of_pow hn (hp ▸ isIntegral_one)
    have ht := ((isIntegral_iff_trace_norm (A := ℤ) _).mp hi).1
    simpa only [QuadraticAlgebra.trace_def, zero_mul, add_zero, lag, rotation] using ht
  have h := (law lag).mpr hu (a₁ := (3, 0)) (a₂ := 0) rfl
  exact (by decide +kernel : ((3, 0) : Carrier) ≠ 0) h

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, lag, ?_⟩
  intro h
  have he := congrFun h ((0, 1) : Carrier)
  change character 1 (0, 1) = character lag (0, 1) at he
  exact (by decide +kernel : character 1 (0, 1) ≠ character lag (0, 1)) he

def family : Registration arena (type_of% @character_faithful) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_faithful, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@character_faithful) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Faithfulness.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.Faithfulness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => character u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Faithfulness

namespace ProductCriterion

open Reg.Support.FixedCarrierGramRank

universe g i

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@injective_mul_zpow_iff.{g,i}) (Realization ProductCriterion.signature.{g,i}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.ProductCriterion.unit
  realizationName := `Reg.Support.FixedCarrierGramRank.ProductCriterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨ProductCriterion.arena.{g,i}⟩
  objectArena := .source ⟨ProductCriterion.arena.{g,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ProductCriterion.arena.{g,i} ⟨ProductCriterion.family.{g,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ProductCriterion.signature.{g,i}
    ProductCriterion.actual.readout ProductCriterion.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductCriterion

/- Read the quadratic contribution and perturb its square factor. -/
namespace ReflectedGram

open scoped Matrix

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

def family : Registration arena.{g,r} (type_of% @reflected_gram_quadratic.{g,r}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflected_gram_quadratic.{g,r}, shifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_gram_quadratic.{g,r}) (Realization signature.{g,r}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.ReflectedGram.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.ReflectedGram.family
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
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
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

open scoped Matrix

universe g r

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type g, Σ _ : AddCommGroup G, Σ R : Type r, G → G → R)
    (fun p => p.1) (fun p => p.2.2.1)

private def actual : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, K⟩ x =>
    letI := group
    K 0 x) (fun e => nomatch e)

private def diagonal : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, K⟩ _ =>
    letI := group
    K 0 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{g,r}
  Law A := ∀ {G : Type g} [group : AddCommGroup G] {R : Type r} [Field R]
      [LinearOrder R] [IsStrictOrderedRing R] {K : G → G → R}
      (g h : G), (∀ x y, K x y = K y x) →
      (∀ x y z, K (x + z) (y + z) = K x y) → K 0 0 = 1 →
      (∀ c : R, 0 ≤ gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c]) →
      (K 0 h - K g h) ^ 2 ≤ (1 - K 0 g) *
        (1 - A.readout () ⟨G, group, R, K⟩ (g - h - h))

private local instance liftedRatOrder : IsStrictOrderedRing (ULift.{r} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl

private def calibration (x y : ULift.{g} ℤ) : ULift.{r} ℚ :=
  if x = y then 1 else 0

private theorem calibration_symm (x y : ULift.{g} ℤ) :
    calibration.{g,r} x y = calibration y x := by
  simp [calibration, eq_comm]

private theorem calibration_translate (x y z : ULift.{g} ℤ) :
    calibration.{g,r} (x + z) (y + z) = calibration x y := by
  simp [calibration]

private theorem diagonal_fails : ¬ arena.{g,r}.Law diagonal := by
  intro law
  have hzero : calibration.{g,r} 0 1 = 0 := by simp [calibration]
  have hone : calibration.{g,r} 0 0 = 1 := by simp [calibration]
  have hpos (c : ULift.{r} ℚ) :
      0 ≤ gramQuadratic calibration.{g,r} ![0, 1, 0, 1 - 0] ![1, -1, -c, c] := by
    rw [reflected_gram_quadratic calibration_translate]
    simp only [sub_zero, hone, calibration_symm 1 0, hzero]
    calc
      _ = 2 * (c - 1) ^ 2 := by ring
      _ ≥ 0 := mul_nonneg (by norm_num) (sq_nonneg _)
  have bad := law (K := calibration.{g,r}) 1 0 calibration_symm calibration_translate hone hpos
  change (calibration.{g,r} 0 0 - calibration 1 0) ^ 2 ≤
    (1 - calibration 0 1) * (1 - calibration 0 0) at bad
  simp only [sub_zero, hone, calibration_symm 1 0, hzero, sub_self, mul_zero] at bad
  change (1 : ℚ) ^ 2 ≤ 0 at bad
  norm_num at bad

private theorem dependence : ObservationalDependence signature.{g,r} actual := by
  intro i
  refine ⟨⟨ULift.{g} ℤ, inferInstance, ULift.{r} ℚ, calibration.{g,r}⟩, 0, 1, ?_⟩
  change calibration.{g,r} 0 0 ≠ calibration.{g,r} 0 1
  simp [calibration]

def family : Registration arena.{g,r} (type_of% @reflected_contrast_bound.{g,r}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflected_contrast_bound.{g,r}, diagonal, diagonal_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ diagonal_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_contrast_bound.{g,r}) (Realization signature.{g,r}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.ReflectedContrast.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper.ReflectedContrast.family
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
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Upper
    definition := none
    coordinates := #[0, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReflectedContrast

end
end Reg.D5.S3.Geometry.FixedCarrierGramRank.Upper
