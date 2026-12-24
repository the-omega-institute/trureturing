import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the composition of the readings of a consistent family.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the value at
three flipped cells in the two bounds, in the equality case and in the criteria for composition,
the parameter of the two-cell rule that the operation equals, and the upper end of the two sets
of values at three flipped cells. The counterexamples use the readings of the point mass at `0`,
with the values `0` and `0` at two and three flipped cells, and the iterated two-cell rule with
parameter `1 / 2`, with the values `1 / 2` and `1 / 4`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition

open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open _root_.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory
open scoped Quaternion InnerProductSpace NNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- A family of functions of two configurations, one for every number of cells. -/
abbrev Family := (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ

/-- The readings of the point mass at `0`. -/
def zeroFamily : Family := exchangeableReading (Measure.dirac 0)

/-- The iterated two-cell rule with parameter `1 / 2`. -/
def halfFamily : Family := iteratedReading (1 / 2)

/-- The readings of the point mass at `0` form a consistent family. -/
private theorem zero_consistent : IsConsistentFamily zeroFamily :=
  (isConsistentFamily_exchangeableReading_iff
    ((ae_dirac_iff measurableSet_Icc).2 (by norm_num))).2 ⟨by simp, by simp [integral_dirac]⟩

/-- The readings of the point mass at `0` have the value zero at two flipped cells. -/
private theorem zero_two : flipValue zeroFamily 2 = 0 := by
  rw [flipValue, zeroFamily, exchangeableReading_one_signFlip, integral_dirac, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- The readings of the point mass at `0` have the value zero at three flipped cells. -/
private theorem zero_three : flipValue zeroFamily 3 = 0 := by
  rw [flipValue, zeroFamily, exchangeableReading_one_signFlip, integral_dirac, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- The iterated two-cell rule with parameter `1 / 2` is a consistent family. -/
private theorem half_consistent : IsConsistentFamily halfFamily := by
  have hε : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  have hμ := (ae_mem_Icc_twoPointLaw_iff (1 / 2)).2 (by norm_num)
  have h : halfFamily = exchangeableReading (twoPointLaw (1 / 2)) :=
    funext fun N => by rw [exchangeableReading_twoPointLaw, hε]; rfl
  have hM := (forall_isMarginalReading_iteratedReading_iff (1 / 2)).2 (by norm_num) 1
  change IsMarginalReading (halfFamily 1) at hM
  rw [h, isConsistentFamily_exchangeableReading_iff hμ]
  rw [h, isMarginalReading_exchangeableReading_iff hμ] at hM
  exact hM.resolve_left one_ne_zero

/-- The single-cell reading of `1` against `-1` is zero. -/
private theorem kappa_one_neg_one : quaternionModel.kappa (1 : unitary ℍ[ℝ]) (-1) = 0 := by
  change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
  norm_num [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq]

/-- The iterated two-cell rule with parameter `1 / 2` has the value `1 / 2` at two flipped
cells. -/
private theorem half_two : flipValue halfFamily 2 = 1 / 2 := by
  rw [flipValue, halfFamily, iteratedReading_eq_div (by norm_num)]
  norm_num [signFlip, kappa_one_neg_one]

/-- The iterated two-cell rule with parameter `1 / 2` has the value `1 / 4` at three flipped
cells. -/
private theorem half_three : flipValue halfFamily 3 = 1 / 4 := by
  rw [flipValue, halfFamily, iteratedReading_eq_div (by norm_num)]
  norm_num [signFlip, kappa_one_neg_one]

/-! The value at three flipped cells in the upper bound, as a function of the family. -/
namespace Upper

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 3) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f →
    r.readout () () f ≤ flipValue f 2 * (1 - flipValue f 2)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (1 : ℝ) ≤ flipValue zeroFamily 2 * (1 - flipValue zeroFamily 2) := h zero_consistent
  rw [zero_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, halfFamily, fun h => ?_⟩
  have h' : flipValue zeroFamily 3 = flipValue halfFamily 3 := h
  rw [zero_three, half_three] at h'
  norm_num at h'

def source : Registration arena (type_of% @flipValue_three_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flipValue_three_le, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Upper

def flipValue_three_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@flipValue_three_le)
      (Realization Upper.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Upper.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Upper.source
  realizationSource := none
  generated := false
  arena := .source ⟨Upper.arena⟩
  objectArena := .source ⟨Upper.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Upper.arena ⟨Upper.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Upper.signature (fun _ _ f => flipValue f 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value at three flipped cells in the lower bound, as a function of the family. -/
namespace Lower

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 3) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f →
    -(flipValue f 2 * (1 - flipValue f 2)) ≤ r.readout () () f

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : -(flipValue zeroFamily 2 * (1 - flipValue zeroFamily 2)) ≤ (-1 : ℝ) :=
    h zero_consistent
  rw [zero_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, halfFamily, fun h => ?_⟩
  have h' : flipValue zeroFamily 3 = flipValue halfFamily 3 := h
  rw [zero_three, half_three] at h'
  norm_num at h'

def source : Registration arena (type_of% @neg_le_flipValue_three) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@neg_le_flipValue_three, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Lower

def neg_le_flipValue_three_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@neg_le_flipValue_three)
      (Realization Lower.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Lower.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Lower.source
  realizationSource := none
  generated := false
  arena := .source ⟨Lower.arena⟩
  objectArena := .source ⟨Lower.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Lower.arena ⟨Lower.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Lower.signature (fun _ _ f => flipValue f 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value at three flipped cells in the equality case. -/
namespace Equality

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 3) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f →
    (r.readout () () f = flipValue f 2 * (1 - flipValue f 2) ↔
      ∀ N, f N = iteratedReading (flipValue f 2) N)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) = flipValue halfFamily 2 * (1 - flipValue halfFamily 2) :=
    (h half_consistent).2 fun N => by rw [half_two]; rfl
  rw [half_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, halfFamily, fun h => ?_⟩
  have h' : flipValue zeroFamily 3 = flipValue halfFamily 3 := h
  rw [zero_three, half_three] at h'
  norm_num at h'

def source : Registration arena (type_of% @flipValue_three_eq_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flipValue_three_eq_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Equality

def flipValue_three_eq_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@flipValue_three_eq_iff)
      (Realization Equality.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Equality.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Equality.source
  realizationSource := none
  generated := false
  arena := .source ⟨Equality.arena⟩
  objectArena := .source ⟨Equality.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Equality.arena ⟨Equality.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Equality.signature (fun _ _ f => flipValue f 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value at three flipped cells in the criteria for composition. -/
namespace Criteria

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 3) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f → List.TFAE [
    IsPairReplaceable f,
    IsCompositional f,
    ∀ N, f N = iteratedReading (flipValue f 2) N,
    ∀ N, f N = exchangeableReading (twoPointLaw (flipValue f 2).toNNReal) N,
    r.readout () () f = flipValue f 2 * (1 - flipValue f 2)]

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) = flipValue halfFamily 2 * (1 - flipValue halfFamily 2) :=
    ((h half_consistent).out 3 5).1 fun N => by rw [half_two]; rfl
  rw [half_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, halfFamily, fun h => ?_⟩
  have h' : flipValue zeroFamily 3 = flipValue halfFamily 3 := h
  rw [zero_three, half_three] at h'
  norm_num at h'

def source : Registration arena (type_of% @tfae_compositional) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tfae_compositional, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Criteria

def tfae_compositional_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tfae_compositional)
      (Realization Criteria.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Criteria.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Criteria.source
  realizationSource := none
  generated := false
  arena := .source ⟨Criteria.arena⟩
  objectArena := .source ⟨Criteria.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Criteria.arena ⟨Criteria.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Criteria.signature (fun _ _ f => flipValue f 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The parameter of the two-cell rule that the operation equals, as a function of the family. -/
namespace Operation

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f → ∀ {F : ℝ → ℝ → ℝ},
    (∀ (N M : ℕ) (x y : Fin N → unitary ℍ[ℝ]) (x' y' : Fin M → unitary ℍ[ℝ]),
      f (N + M) (Fin.append x x') (Fin.append y y') = F (f N x y) (f M x' y')) →
    ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      F a b = twoCellRule (r.readout () () f) a b

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨F, hF⟩ := ((tfae_compositional half_consistent).out 3 2).1 fun N => by
    rw [half_two]; rfl
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h0 : F 0 0 = twoCellRule 0 0 0 := h half_consistent hF hz hz
  rw [operation_eq_twoCellRule half_consistent hF hz hz, half_two] at h0
  norm_num [twoCellRule] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, halfFamily, fun h => ?_⟩
  have h' : flipValue zeroFamily 2 = flipValue halfFamily 2 := h
  rw [zero_two, half_two] at h'
  norm_num at h'

def source : Registration arena (type_of% @operation_eq_twoCellRule) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@operation_eq_twoCellRule, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Operation

def operation_eq_twoCellRule_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@operation_eq_twoCellRule)
      (Realization Operation.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Operation.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Operation.source
  realizationSource := none
  generated := false
  arena := .source ⟨Operation.arena⟩
  objectArena := .source ⟨Operation.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Operation.arena ⟨Operation.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Operation.signature (fun _ _ f => flipValue f 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The upper end of the set of values at three flipped cells, as a function of the parameter. -/
namespace Range

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ ε => ε * (1 - ε)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {ε : ℝ},
    {t : ℝ | ∃ f, IsConsistentFamily f ∧ flipValue f 2 = ε ∧ flipValue f 3 = t} =
      Set.Icc (-(ε * (1 - ε))) (r.readout () () ε)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : {t : ℝ | ∃ f, IsConsistentFamily f ∧ flipValue f 2 = 0 ∧ flipValue f 3 = t} =
      Set.Icc (-(0 * (1 - 0))) 1 := h
  obtain ⟨f, hf, h2, h3⟩ := h0.symm.subset (show (1 : ℝ) ∈ _ by norm_num)
  have h4 := flipValue_three_le hf
  rw [h2, h3] at h4
  norm_num at h4

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 0, 1 / 2, fun h => ?_⟩
  have h' : (0 : ℝ) * (1 - 0) = 1 / 2 * (1 - 1 / 2) := h
  norm_num at h'

def source : Registration arena (type_of% @flipValue_three_range) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flipValue_three_range, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Range

def flipValue_three_range_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@flipValue_three_range)
      (Realization Range.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Range.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.Range.source
  realizationSource := none
  generated := false
  arena := .source ⟨Range.arena⟩
  objectArena := .source ⟨Range.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Range.arena ⟨Range.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Range.signature (fun _ _ ε => ε * (1 - ε)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The upper end of the set of values for the nonnegative families. -/
namespace NonnegRange

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ ε => ε * (1 - ε)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {ε : ℝ},
    {t : ℝ | ∃ f, IsConsistentFamily f ∧ (∀ N x y, 0 ≤ f N x y) ∧ flipValue f 2 = ε ∧
      flipValue f 3 = t} = Set.Icc 0 (r.readout () () ε)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : {t : ℝ | ∃ f, IsConsistentFamily f ∧ (∀ N x y, 0 ≤ f N x y) ∧ flipValue f 2 = 0 ∧
      flipValue f 3 = t} = Set.Icc 0 1 := h
  obtain ⟨f, hf, -, h2, h3⟩ := h0.symm.subset (show (1 : ℝ) ∈ _ by norm_num)
  have h4 := flipValue_three_le hf
  rw [h2, h3] at h4
  norm_num at h4

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 0, 1 / 2, fun h => ?_⟩
  have h' : (0 : ℝ) * (1 - 0) = 1 / 2 * (1 - 1 / 2) := h
  norm_num at h'

def source : Registration arena (type_of% @flipValue_three_range_of_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flipValue_three_range_of_nonneg, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end NonnegRange

def flipValue_three_range_of_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@flipValue_three_range_of_nonneg)
      (Realization NonnegRange.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.NonnegRange.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition.NonnegRange.source
  realizationSource := none
  generated := false
  arena := .source ⟨NonnegRange.arena⟩
  objectArena := .source ⟨NonnegRange.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source NonnegRange.arena ⟨NonnegRange.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize NonnegRange.signature (fun _ _ ε => ε * (1 - ε)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingComposition
