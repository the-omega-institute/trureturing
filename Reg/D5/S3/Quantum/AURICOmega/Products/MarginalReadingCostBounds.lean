import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
import Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.Masses
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the lower bounds for the excess of the rank of a fair law.

The audited observations are the factor `rankFactor N` in the general lower bound, and the number
`windowModulus N` in the two count bounds and the three weight bounds, each as a function of the
number `N` of cells. Each rejected law replaces the observation by a constant. It fails for the law
with weight one half on the empty set and on the set of all cells, for one, two or four cells. The
audits of the statements on the excess, on the weights of the large and small sets and on the two
elementary facts about numbers are in the imported module `Masses`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Finset symmDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-! The factor of the rank bound, as a function of the number of cells, in the general lower bound
for the excess. -/
namespace Certificate

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => rankFactor N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c →
    (∀ S, c S ≤ c ∅) → ∀ {y₁ y₂ y₃ a b : ℝ},
    0 ≤ y₂ * mixture c 1 (signFlip Finset.univ) →
    (∀ k j : ℕ, k ≤ N → 2 * k = N + j → y₃ ≤ 2 ^ (j + 1) ∧
      y₃ + (y₁ * j + y₂ * (-1) ^ k - a) ≤ 2 ^ (j + 1)) →
    (∀ k j : ℕ, 1 ≤ k → 2 * k + j = N → 0 < j →
      -(y₁ * j) + y₂ * (-1) ^ k + b ≤ 2 / 2 ^ j) →
      y₃ * #(largeSets c) + y₁ * N - y₂ - a * largeMass c + b * smallMass c -
        ((r.readout () () N : ℕ) : ℝ) ≤ rankExcess c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h2 : ∀ j : ℕ, (2 : ℝ) ≤ 2 ^ (j + 1) := fun j => by
    rw [pow_succ]
    linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := j)]
  have h0 : (2 : ℝ) * #(largeSets (halfLaw 1)) + 0 * (1 : ℕ) - 0 - 0 * largeMass (halfLaw 1) +
      0 * smallMass (halfLaw 1) - ((0 : ℕ) : ℝ) ≤ rankExcess (halfLaw 1) :=
    h (y₁ := 0) (y₂ := 0) (y₃ := 2) (a := 0) (b := 0) le_rfl (half_facts 1).1 (half_le 1)
      (by simp) (fun _ j _ _ => ⟨h2 j, by simpa using h2 j⟩)
      (fun _ j _ _ _ => by
        simp only [zero_mul, neg_zero, add_zero]
        positivity)
  rw [half_largeSets le_rfl, half_rankExcess le_rfl] at h0
  norm_num [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 2, fun h => ?_⟩
  have h' : rankFactor 1 = rankFactor 2 := h
  exact absurd h' (by decide)

def source : Registration arena (type_of% @le_rankExcess) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@le_rankExcess, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Certificate

def le_rankExcess_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@le_rankExcess)
      (Realization Certificate.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.Certificate.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.Certificate.source
  realizationSource := none
  generated := false
  arena := .source ⟨Certificate.arena⟩
  objectArena := .source ⟨Certificate.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Certificate.arena ⟨Certificate.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Certificate.signature (fun _ _ N => rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The number `windowModulus N`, as a function of `N`, in the count bound for even `N`. -/
namespace CountEven

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => windowModulus N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → N % 2 = 0 → ∀ {c : Finset (Fin N) → ℝ},
    IsFairLaw c → (∀ S, c S ≤ c ∅) →
      2 * ((#(largeSets c) : ℝ) + 1 - ((r.readout () () N : ℕ) : ℝ)) ≤ rankExcess c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 2 * ((#(largeSets (halfLaw 2)) : ℝ) + 1 - ((0 : ℕ) : ℝ)) ≤ rankExcess (halfLaw 2) :=
    h (by norm_num) (by norm_num) (half_facts 2).1 (half_le 2)
  rw [half_largeSets (by norm_num), half_rankExcess (by norm_num)] at h0
  norm_num [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 3, fun h => ?_⟩
  have h' : windowModulus 1 = windowModulus 3 := h
  exact absurd h' (by decide)

def source : Registration arena (type_of% @count_bound_even) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@count_bound_even, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end CountEven

def count_bound_even_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@count_bound_even)
      (Realization CountEven.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.CountEven.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.CountEven.source
  realizationSource := none
  generated := false
  arena := .source ⟨CountEven.arena⟩
  objectArena := .source ⟨CountEven.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source CountEven.arena ⟨CountEven.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CountEven.signature (fun _ _ N => windowModulus N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The number `windowModulus N`, as a function of `N`, in the count bound for odd `N`. -/
namespace CountOdd

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => windowModulus N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, N % 2 = 1 → ∀ {c : Finset (Fin N) → ℝ},
    IsFairLaw c → (∀ S, c S ≤ c ∅) → 0 ≤ mixture c 1 (signFlip Finset.univ) →
      4 * ((#(largeSets c) : ℝ) + 1 - ((r.readout () () N : ℕ) : ℝ)) ≤ rankExcess c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 4 * ((#(largeSets (halfLaw 1)) : ℝ) + 1 - ((0 : ℕ) : ℝ)) ≤ rankExcess (halfLaw 1) :=
    h (by norm_num) (half_facts 1).1 (half_le 1) ((half_facts 1).2 _)
  rw [half_largeSets (by norm_num), half_rankExcess (by norm_num)] at h0
  norm_num [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 3, fun h => ?_⟩
  have h' : windowModulus 1 = windowModulus 3 := h
  exact absurd h' (by decide)

def source : Registration arena (type_of% @count_bound_odd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@count_bound_odd, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end CountOdd

def count_bound_odd_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@count_bound_odd)
      (Realization CountOdd.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.CountOdd.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.CountOdd.source
  realizationSource := none
  generated := false
  arena := .source ⟨CountOdd.arena⟩
  objectArena := .source ⟨CountOdd.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source CountOdd.arena ⟨CountOdd.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CountOdd.signature (fun _ _ N => windowModulus N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The number `windowModulus N`, as a function of `N`, in the weight bound for `N ≡ 0 (mod 4)`. -/
namespace WeightZero

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => windowModulus N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 8) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, N % 4 = 0 → ∀ {c : Finset (Fin N) → ℝ},
    IsFairLaw c → (∀ S, c S ≤ c ∅) → 0 ≤ mixture c 1 (signFlip Finset.univ) →
      5 / 2 * (((r.readout () () N : ℕ) : ℝ) - 1 - largeMass c) + 20 * smallMass c ≤
        rankExcess c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 5 / 2 * (((8 : ℕ) : ℝ) - 1 - largeMass (halfLaw 4)) + 20 * smallMass (halfLaw 4) ≤
      rankExcess (halfLaw 4) :=
    h (by norm_num) (half_facts 4).1 (half_le 4) ((half_facts 4).2 _)
  rw [half_largeMass (by norm_num), half_smallMass, half_rankExcess (by norm_num)] at h0
  norm_num [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 3, fun h => ?_⟩
  have h' : windowModulus 1 = windowModulus 3 := h
  exact absurd h' (by decide)

def source : Registration arena (type_of% @weight_bound_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weight_bound_zero, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end WeightZero

def weight_bound_zero_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weight_bound_zero)
      (Realization WeightZero.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.WeightZero.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.WeightZero.source
  realizationSource := none
  generated := false
  arena := .source ⟨WeightZero.arena⟩
  objectArena := .source ⟨WeightZero.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source WeightZero.arena ⟨WeightZero.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WeightZero.signature (fun _ _ N => windowModulus N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn",
        "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The number `windowModulus N`, as a function of `N`, in the weight bound for odd `N`. -/
namespace WeightOdd

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => windowModulus N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, N % 2 = 1 → ∀ {c : Finset (Fin N) → ℝ},
    IsFairLaw c → (∀ S, c S ≤ c ∅) →
      2 * (((r.readout () () N : ℕ) : ℝ) - 1 - largeMass c) + 7 * smallMass c ≤
        rankExcess c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 2 * (((3 : ℕ) : ℝ) - 1 - largeMass (halfLaw 1)) + 7 * smallMass (halfLaw 1) ≤
      rankExcess (halfLaw 1) :=
    h (by norm_num) (half_facts 1).1 (half_le 1)
  rw [half_largeMass (by norm_num), half_smallMass, half_rankExcess (by norm_num)] at h0
  norm_num [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 3, fun h => ?_⟩
  have h' : windowModulus 1 = windowModulus 3 := h
  exact absurd h' (by decide)

def source : Registration arena (type_of% @weight_bound_odd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weight_bound_odd, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end WeightOdd

def weight_bound_odd_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weight_bound_odd)
      (Realization WeightOdd.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.WeightOdd.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.WeightOdd.source
  realizationSource := none
  generated := false
  arena := .source ⟨WeightOdd.arena⟩
  objectArena := .source ⟨WeightOdd.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source WeightOdd.arena ⟨WeightOdd.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WeightOdd.signature (fun _ _ N => windowModulus N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "arg",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The number `windowModulus N`, as a function of `N`, in the weight bound for `N ≡ 2 (mod 4)`. -/
namespace WeightTwo

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => windowModulus N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, N % 4 = 2 → ∀ {c : Finset (Fin N) → ℝ},
    IsFairLaw c → (∀ S, c S ≤ c ∅) →
      16 * (((r.readout () () N : ℕ) : ℝ) - 1 - largeMass c) + 49 / 2 * smallMass c ≤
        rankExcess c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 16 * (((3 : ℕ) : ℝ) - 1 - largeMass (halfLaw 2)) + 49 / 2 * smallMass (halfLaw 2) ≤
      rankExcess (halfLaw 2) :=
    h (by norm_num) (half_facts 2).1 (half_le 2)
  rw [half_largeMass (by norm_num), half_smallMass, half_rankExcess (by norm_num)] at h0
  norm_num [rankFactor] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 3, fun h => ?_⟩
  have h' : windowModulus 1 = windowModulus 3 := h
  exact absurd h' (by decide)

def source : Registration arena (type_of% @weight_bound_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weight_bound_two, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end WeightTwo

def weight_bound_two_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weight_bound_two)
      (Realization WeightTwo.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.WeightTwo.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds.WeightTwo.source
  realizationSource := none
  generated := false
  arena := .source ⟨WeightTwo.arena⟩
  objectArena := .source ⟨WeightTwo.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source WeightTwo.arena ⟨WeightTwo.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WeightTwo.signature (fun _ _ N => windowModulus N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "arg",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
