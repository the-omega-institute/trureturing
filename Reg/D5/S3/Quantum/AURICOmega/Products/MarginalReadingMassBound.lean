import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
import Reg.Support.DependentFamily

/-! Source-bound audits of the windows in terms of one number and of the bound on the weight of few
sets.

The audited observations are: the number `windowModulus N`, as a function of `N`; the weight
`∑ S ∈ K, c S` of the smaller of two families closed under symmetric difference, as a function of
the family; the coefficient `2 ^ p / (2 * 2 ^ p - 1 - |Bl|)` of the weight of the other sets in the
mass bound, as a function of `p`; and the term `2 ^ p - 1` of the mass bound relative to the
empty set, as a function of `p`. Each rejected law replaces the observation by the constant `0`
and fails on zero, one or two cells with constant weights. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped symmDiff Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- All flip values of the constant weights `1` on the sets of two cells are nonnegative. -/
private theorem flips_two (A : Finset (Fin 2)) :
    0 ≤ mixture (fun _ => (1 : ℝ)) 1 (signFlip A) := by
  rw [mixture_one_flip]
  have h : (0 : ℤ) ≤ ∑ S : Finset (Fin 2), 1 * (-1) ^ #(S ∩ A) := by
    revert A
    decide
  exact_mod_cast h

/-- All flip values of the constant weights `1 / 2` on the sets of one cell are nonnegative. -/
private theorem flips_one (A : Finset (Fin 1)) :
    0 ≤ mixture (fun _ => (1 / 2 : ℝ)) 1 (signFlip A) := by
  rw [mixture_one_flip, ← Finset.mul_sum]
  have h : (0 : ℤ) ≤ ∑ S : Finset (Fin 1), (-1) ^ #(S ∩ A) := by
    revert A
    decide
  have h1 : (0 : ℝ) ≤ ∑ S : Finset (Fin 1), (-1) ^ #(S ∩ A) := by exact_mod_cast h
  positivity

/-! The number that decides the windows, as a function of the number of cells. -/
namespace Modulus

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => windowModulus N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ N : ℕ, (∃ k, r.readout () () N = 2 ^ k) ↔
    ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨k, hk⟩ := (h 1).mpr ⟨2, le_rfl, by norm_num, by norm_num⟩
  exact absurd (show 0 = 2 ^ k from hk) (by positivity)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 3, by decide⟩

def source_registration : Registration arena (type_of% @windowModulus_eq_two_pow_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@windowModulus_eq_two_pow_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Modulus

def windowModulus_eq_two_pow_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@windowModulus_eq_two_pow_iff) (Realization Modulus.signature) Unit Unit := {
  unitName :=
   `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.windowModulus_eq_two_pow_iff_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.Modulus.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Modulus.arena⟩
  objectArena := .source ⟨Modulus.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Modulus.arena ⟨Modulus.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Modulus.signature (fun _ _ N => windowModulus N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The weight of the smaller family, as a function of the family. -/
namespace FamilyWeight

abbrev signature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State p := Finset (Finset (Fin p.1))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p K => ∑ S ∈ K, p.2 S) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ {K L : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
      (∀ S ∈ L, ∀ T ∈ L, S ∆ T ∈ L) → K ⊆ L →
        #K * ∑ S ∈ L, c S ≤ #L * r.readout () ⟨N, c⟩ K

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 : (((Finset.univ : Finset (Finset (Fin 2))).card : ℝ) *
      ∑ S : Finset (Fin 2), (1 : ℝ)) ≤
      ((Finset.univ : Finset (Finset (Fin 2))).card : ℝ) * 0 :=
    h flips_two (fun _ _ _ _ => Finset.mem_univ _) (fun _ _ _ _ => Finset.mem_univ _)
      (Finset.Subset.refl _)
  norm_num [Finset.card_univ] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, fun _ => 1⟩, ∅, {∅}, fun h => ?_⟩
  have h' : ∑ S ∈ (∅ : Finset (Finset (Fin 0))), (1 : ℝ) = ∑ S ∈ {∅}, 1 := h
  norm_num at h'

def source_registration : Registration arena (type_of% @card_mul_sum_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_mul_sum_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FamilyWeight

def card_mul_sum_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_mul_sum_le) (Realization FamilyWeight.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.card_mul_sum_le_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.FamilyWeight.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FamilyWeight.arena⟩
  objectArena := .source ⟨FamilyWeight.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FamilyWeight.arena ⟨FamilyWeight.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FamilyWeight.signature
    (fun _ p K => ∑ S ∈ K, p.2 S)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The coefficient of the weight of the other sets in the mass bound, as a function of `p`. -/
namespace Coefficient

abbrev signature : Signature where
  Params := Σ N : ℕ, Finset (Finset (Fin N))
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ q p => 2 ^ p / (2 * 2 ^ p - 1 - #q.2)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → ∀ {Bl : Finset (Finset (Fin N))}, ∅ ∉ Bl →
      ∀ {p : ℕ}, #Bl + 1 < 2 * 2 ^ p →
        ∑ S ∈ Bl, c S ≤ (2 ^ p - 1) * c ∅ + r.readout () ⟨N, Bl⟩ p *
          ∑ S with 0 < c S ∧ S ≠ ∅ ∧ S ∉ Bl, c S

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := h (N := 2) (c := fun _ => 1) (fun _ => zero_le_one) flips_two
    (Bl := {{0}, {1}}) (by decide) (p := 1) (by decide)
  rw [Finset.sum_const, show #({{0}, {1}} : Finset (Finset (Fin 2))) = 2 by decide] at h1
  norm_num [constant, realize] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, ∅⟩, 0, 1, fun h => ?_⟩
  have h' : (2 : ℝ) ^ 0 / (2 * 2 ^ 0 - 1 - #(∅ : Finset (Finset (Fin 0)))) =
      2 ^ 1 / (2 * 2 ^ 1 - 1 - #(∅ : Finset (Finset (Fin 0)))) := h
  norm_num at h'

def source_registration : Registration arena (type_of% @sum_le_of_card_lt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_le_of_card_lt, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Coefficient

def sum_le_of_card_lt_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_le_of_card_lt) (Realization Coefficient.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.sum_le_of_card_lt_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.Coefficient.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Coefficient.arena⟩
  objectArena := .source ⟨Coefficient.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Coefficient.arena ⟨Coefficient.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Coefficient.signature
    (fun _ q p => 2 ^ p / (2 * 2 ^ p - 1 - #q.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The term that does not depend on the other sets, as a function of `p`. -/
namespace MainTerm

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ p => 2 ^ p - 1) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → ∀ {Bl : Finset (Finset (Fin N))}, ∅ ∉ Bl →
      ∀ {p : ℕ}, #Bl + 1 < 2 * 2 ^ p →
        ∑ S ∈ Bl, c S / c ∅ ≤ r.readout () () p + 2 ^ p / (2 * 2 ^ p - 1 - #Bl) *
          ∑ S with 0 < c S ∧ S ≠ ∅ ∧ S ∉ Bl, c S / c ∅

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := h (fun _ => by norm_num) flips_one (Bl := {{0}}) (by decide) (p := 1) (by decide)
  have h2 : ({S | 0 < (1 / 2 : ℝ) ∧ S ≠ ∅ ∧ S ∉ ({{0}} : Finset (Finset (Fin 1)))} :
      Finset (Finset (Fin 1))) = ∅ := by
    have h3 : ({S | S ≠ ∅ ∧ S ∉ ({{0}} : Finset (Finset (Fin 1)))} :
        Finset (Finset (Fin 1))) = ∅ := by
      decide
    simpa using h3
  rw [h2] at h1
  norm_num [constant, realize] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have h' : (2 : ℝ) ^ 0 - 1 = 2 ^ 1 - 1 := h
  norm_num at h'

def source_registration : Registration arena (type_of% @sum_div_le_of_card_lt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_div_le_of_card_lt, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end MainTerm

def sum_div_le_of_card_lt_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_div_le_of_card_lt) (Realization MainTerm.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.sum_div_le_of_card_lt_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound.MainTerm.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨MainTerm.arena⟩
  objectArena := .source ⟨MainTerm.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MainTerm.arena ⟨MainTerm.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MainTerm.signature (fun _ _ p => 2 ^ p - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
