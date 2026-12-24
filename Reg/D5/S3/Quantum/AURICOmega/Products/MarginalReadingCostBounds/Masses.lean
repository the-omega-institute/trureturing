import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the statements about the excess of the rank and the weights of the large
and of the small sets, and of the two elementary facts about numbers behind the lower bounds.

Each audited observation is a term of the source statement, as a function of one of its variables,
and each rejected law replaces it by a constant. The observations are the excess, the weight of the
small sets and the weight of the large sets as functions of the weights, the power `2 ^ (j + 1)`,
and the factor `rankFactor N`. The counterexamples use zero weights, the numbers `5` and `4`, and
the law with weight one half on the empty set and on the set of all cells, which is studied
here. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Finset symmDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- Weight one half on the empty set and on the set of all cells. -/
def halfLaw (N : ℕ) : Finset (Fin N) → ℝ := codeLaw {∅, Finset.univ}

private theorem univ_ne_empty {N : ℕ} (hN : 1 ≤ N) : (Finset.univ : Finset (Fin N)) ≠ ∅ :=
  (Finset.card_ne_zero.mp (by rw [Finset.card_fin]; omega)).ne_empty

/-- The family of the empty set and the set of all cells is closed under symmetric difference. -/
private theorem half_closed (N : ℕ) : ∀ S ∈ ({∅, Finset.univ} : Finset (Finset (Fin N))),
    ∀ T ∈ ({∅, Finset.univ} : Finset (Finset (Fin N))), S ∆ T ∈
      ({∅, Finset.univ} : Finset (Finset (Fin N))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro S (rfl | rfl) T (rfl | rfl) <;> simp [symmDiff_def]

/-- The law is fair and its flip values are nonnegative. -/
theorem half_facts (N : ℕ) :
    IsFairLaw (halfLaw N) ∧ ∀ A, 0 ≤ mixture (halfLaw N) 1 (signFlip A) := by
  refine ⟨(isFairLaw_codeLaw_iff (half_closed N)).2 fun a => ⟨Finset.univ, by simp, by simp⟩,
    fun A => ?_⟩
  rw [halfLaw, mixture_one_flip_codeLaw (by simp) (half_closed N)]
  split_ifs <;> norm_num

/-- No set carries more weight than the empty set. -/
theorem half_le (N : ℕ) (S : Finset (Fin N)) : halfLaw N S ≤ halfLaw N ∅ :=
  le_empty (half_facts N).2 S

private theorem half_pos_iff {N : ℕ} (S : Finset (Fin N)) :
    0 < halfLaw N S ↔ S = ∅ ∨ S = Finset.univ := by
  have h : 0 < #({∅, Finset.univ} : Finset (Finset (Fin N))) := Finset.card_pos.mpr ⟨∅, by simp⟩
  have h' : (0 : ℝ) < #({∅, Finset.univ} : Finset (Finset (Fin N))) := by exact_mod_cast h
  unfold halfLaw codeLaw
  split_ifs with hS
  · exact iff_of_true (by positivity) (by simpa using hS)
  · exact iff_of_false (lt_irrefl _) (by simpa using hS)

/-- For at least one cell the only large set is the set of all cells. -/
theorem half_largeSets {N : ℕ} (hN : 1 ≤ N) : largeSets (halfLaw N) = {Finset.univ} := by
  ext S
  simp only [largeSets, Finset.mem_filter, Finset.mem_univ, true_and, half_pos_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | h, h2⟩
    · rw [Finset.card_empty] at h2
      omega
    · exact h
  · rintro rfl
    exact ⟨Or.inr rfl, by rw [Finset.card_fin]; omega⟩

/-- There are no small sets. -/
theorem half_smallMass (N : ℕ) : smallMass (halfLaw N) = 0 := by
  have h : smallSets (halfLaw N) = ∅ := by
    ext S
    simp only [smallSets, Finset.mem_filter, Finset.mem_univ, true_and, half_pos_iff,
      Finset.notMem_empty, iff_false]
    rintro ⟨h | rfl, h1, h2⟩
    · exact h1 h
    · rw [Finset.card_fin] at h2
      omega
  rw [smallMass, h, Finset.sum_empty]

/-- For at least one cell the large sets carry the weight of the empty set. -/
theorem half_largeMass {N : ℕ} (hN : 1 ≤ N) : largeMass (halfLaw N) = 1 := by
  have h1 : halfLaw N Finset.univ = halfLaw N ∅ := by simp [halfLaw, codeLaw]
  rw [largeMass, half_largeSets hN, Finset.sum_singleton, h1,
    div_self ((half_pos_iff ∅).2 (Or.inl rfl)).ne']

/-- For at least one cell the rank is `1 + 4 ^ N`. -/
theorem half_rankExcess {N : ℕ} (hN : 1 ≤ N) :
    rankExcess (halfLaw N) = (4 ^ N - 2 ^ (N - 1) * rankFactor N) / 2 ^ (N - 1) := by
  have h : ∑ S with 0 < halfLaw N S, (4 : ℝ) ^ #S = 1 + 4 ^ N := by
    have h1 : ({S | 0 < halfLaw N S} : Finset (Finset (Fin N))) = {∅, Finset.univ} := by
      ext S
      simp [half_pos_iff]
    rw [h1, Finset.sum_pair (univ_ne_empty hN).symm, Finset.card_empty, Finset.card_fin, pow_zero]
  rw [rankExcess, h]
  ring

/-! The excess, as a function of the weights, in the formula for the rank. -/
namespace RankExcess

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun N => Finset (Fin N) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ c => rankExcess c) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ),
    ((∑ S with 0 < c S, 4 ^ #S : ℕ) : ℝ) =
      1 + 2 ^ (N - 1) * rankFactor N + 2 ^ (N - 1) * r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : ((∑ S : Finset (Fin 0) with (0 : ℝ) < 0, 4 ^ #S : ℕ) : ℝ) =
      1 + 2 ^ (0 - 1) * rankFactor 0 + 2 ^ (0 - 1) * 0 := h (fun _ => 0)
  simp [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨0, fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : rankExcess (fun _ : Finset (Fin 0) => (0 : ℝ)) = rankExcess fun _ => 1 := h
  norm_num [rankExcess, rankFactor, show #(default : Finset (Fin 0)) = 0 from rfl] at h'

def source : Registration arena (type_of% @rank_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_eq, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end RankExcess

def rank_eq_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_eq)
      (Realization RankExcess.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.RankExcess.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.RankExcess.source
  realizationSource := none
  generated := false
  arena := .source ⟨RankExcess.arena⟩
  objectArena := .source ⟨RankExcess.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankExcess.arena ⟨RankExcess.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankExcess.signature (fun _ _ c => rankExcess c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The excess, as a function of the weights, in the inequality of natural numbers for
the rank. -/
namespace RankIff

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun N => Finset (Fin N) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ c => rankExcess c) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (a b : ℕ),
    b * (1 + 2 ^ (N - 1) * rankFactor N) + a * 2 ^ (N - 1) ≤ b * ∑ S with 0 < c S, 4 ^ #S ↔
      (a : ℝ) ≤ b * r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 1 * (1 + 2 ^ (0 - 1) * rankFactor 0) + 0 * 2 ^ (0 - 1) ≤
      1 * ∑ S : Finset (Fin 0) with (0 : ℝ) < 0, 4 ^ #S :=
    (h (fun _ => 0) 0 1).mpr (show ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) * 0 by norm_num)
  simp [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨0, fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : rankExcess (fun _ : Finset (Fin 0) => (0 : ℝ)) = rankExcess fun _ => 1 := h
  norm_num [rankExcess, rankFactor, show #(default : Finset (Fin 0)) = 0 from rfl] at h'

def source : Registration arena (type_of% @add_le_mul_rank_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@add_le_mul_rank_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end RankIff

def add_le_mul_rank_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@add_le_mul_rank_iff)
      (Realization RankIff.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.RankIff.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.RankIff.source
  realizationSource := none
  generated := false
  arena := .source ⟨RankIff.arena⟩
  objectArena := .source ⟨RankIff.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankIff.arena ⟨RankIff.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankIff.signature (fun _ _ c => rankExcess c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight of the small sets, as a function of the weights. -/
namespace SmallMass

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun N => Finset (Fin N) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ c => smallMass c) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, 0 ≤ c ∅ → 0 ≤ r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) ≤ -1 := h (N := 0) (c := fun _ => 0) le_rfl
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨3, fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : smallMass (fun _ : Finset (Fin 3) => (0 : ℝ)) =
      smallMass fun _ : Finset (Fin 3) => (1 : ℝ) := h
  have h1 : (0 : ℝ) < smallMass fun _ : Finset (Fin 3) => (1 : ℝ) :=
    Finset.sum_pos (fun _ _ => by norm_num) ⟨{0}, by simp [smallSets]⟩
  rw [← h'] at h1
  simp [smallMass] at h1

def source : Registration arena (type_of% @smallMass_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@smallMass_nonneg, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end SmallMass

def smallMass_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@smallMass_nonneg)
      (Realization SmallMass.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.SmallMass.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.SmallMass.source
  realizationSource := none
  generated := false
  arena := .source ⟨SmallMass.arena⟩
  objectArena := .source ⟨SmallMass.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SmallMass.arena ⟨SmallMass.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SmallMass.signature (fun _ _ c => smallMass c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight of the large sets, as a function of the weights, in the bound by their number. -/
namespace LargeMassCard

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun N => Finset (Fin N) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ c => largeMass c) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, c S ≤ c ∅) →
    r.readout () N c ≤ #(largeSets c)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (1 : ℝ) ≤ #(largeSets fun _ : Finset (Fin 0) => (0 : ℝ)) :=
    h fun _ => le_rfl
  norm_num [largeSets] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨1, fun _ => 0, halfLaw 1, fun h => ?_⟩
  have h' : largeMass (fun _ : Finset (Fin 1) => (0 : ℝ)) = largeMass (halfLaw 1) := h
  rw [half_largeMass le_rfl] at h'
  simp [largeMass] at h'

def source : Registration arena (type_of% @largeMass_le_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@largeMass_le_card, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end LargeMassCard

def largeMass_le_card_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@largeMass_le_card)
      (Realization LargeMassCard.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.LargeMassCard.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.LargeMassCard.source
  realizationSource := none
  generated := false
  arena := .source ⟨LargeMassCard.arena⟩
  objectArena := .source ⟨LargeMassCard.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LargeMassCard.arena ⟨LargeMassCard.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LargeMassCard.signature (fun _ _ c => largeMass c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight of the large sets, as a function of the weights, in the bound by the weight of the
small sets. -/
namespace LargeMassSmall

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun N => Finset (Fin N) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ c => largeMass c) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → ∀ {p : ℕ}, #(largeSets c) + 1 < 2 * 2 ^ p →
      r.readout () N c ≤ 2 ^ p - 1 + 2 ^ p / (2 * 2 ^ p - 1 - #(largeSets c)) * smallMass c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (2 : ℝ) ≤ 2 ^ 1 - 1 +
      2 ^ 1 / (2 * 2 ^ 1 - 1 - #(largeSets (halfLaw 1))) * smallMass (halfLaw 1) :=
    h (half_facts 1).1.nonneg (half_facts 1).2 (by rw [half_largeSets le_rfl]; simp)
  rw [half_smallMass] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨1, fun _ => 0, halfLaw 1, fun h => ?_⟩
  have h' : largeMass (fun _ : Finset (Fin 1) => (0 : ℝ)) = largeMass (halfLaw 1) := h
  rw [half_largeMass le_rfl] at h'
  simp [largeMass] at h'

def source : Registration arena (type_of% @largeMass_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@largeMass_le, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end LargeMassSmall

def largeMass_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@largeMass_le)
      (Realization LargeMassSmall.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.LargeMassSmall.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.LargeMassSmall.source
  realizationSource := none
  generated := false
  arena := .source ⟨LargeMassSmall.arena⟩
  objectArena := .source ⟨LargeMassSmall.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LargeMassSmall.arena ⟨LargeMassSmall.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LargeMassSmall.signature (fun _ _ c => largeMass c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The power of two, as a function of the exponent, in the bound on a linear function. -/
namespace PowerBound

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ j => 2 ^ (j + 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {j : ℕ}, 5 ≤ j → (12 * j + 4 : ℝ) ≤ r.readout () () j

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (12 * (5 : ℕ) + 4 : ℝ) ≤ 0 := h le_rfl
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 0, 1, fun h => ?_⟩
  have h' : (2 : ℝ) ^ (0 + 1) = 2 ^ (1 + 1) := h
  norm_num at h'

def source : Registration arena (type_of% @twelve_mul_add_four_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@twelve_mul_add_four_le, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end PowerBound

def twelve_mul_add_four_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@twelve_mul_add_four_le)
      (Realization PowerBound.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.PowerBound.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.PowerBound.source
  realizationSource := none
  generated := false
  arena := .source ⟨PowerBound.arena⟩
  objectArena := .source ⟨PowerBound.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source PowerBound.arena ⟨PowerBound.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PowerBound.signature (fun _ _ j => 2 ^ (j + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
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

/-! The factor of the rank bound, as a function of the number of cells, in the formula for `N`
divisible by four. -/
namespace FactorCast

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => rankFactor N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N →
    (N % 4 = 0 → ((r.readout () () N : ℕ) : ℝ) = 5 * N - 2 ∧ (windowModulus N : ℝ) = N) ∧
    (N % 4 = 1 → (rankFactor N : ℝ) = 5 * N - 1 ∧ 2 * (windowModulus N : ℝ) = N + 3) ∧
    (N % 4 = 2 → (rankFactor N : ℝ) = 4 * N ∧ 2 * (windowModulus N : ℝ) = N + 2) ∧
    (N % 4 = 3 → (rankFactor N : ℝ) = 4 * N ∧ (windowModulus N : ℝ) = N + 1)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : ((0 : ℕ) : ℝ) = 5 * (4 : ℕ) - 2 := ((h (N := 4) (by norm_num)).1 rfl).1
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 2, fun h => ?_⟩
  have h' : rankFactor 1 = rankFactor 2 := h
  exact absurd h' (by decide)

def source : Registration arena (type_of% @rankFactor_windowModulus_cast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rankFactor_windowModulus_cast, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FactorCast

def rankFactor_windowModulus_cast_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rankFactor_windowModulus_cast)
      (Realization FactorCast.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.FactorCast.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.FactorCast.source
  realizationSource := none
  generated := false
  arena := .source ⟨FactorCast.arena⟩
  objectArena := .source ⟨FactorCast.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FactorCast.arena ⟨FactorCast.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FactorCast.signature (fun _ _ N => rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
