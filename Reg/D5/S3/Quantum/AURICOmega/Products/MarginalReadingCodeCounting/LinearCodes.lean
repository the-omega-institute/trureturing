import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting
import Reg.Support.DependentFamily

/-! Source-bound audits of the counting statements for linear codes.

The audited observations are the right sides of the statements: twice the number of members that
meet a set in an odd number of cells, as a function of the set; twice the number of members that
contain a cell, as a function of the cell; and twice the sum of the sizes, twice the number of
members of odd size, the members of even size and the number of members, as a function of the
family. Each rejected law replaces the observation by a constant and fails on zero or one cell. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace symmDiff Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- Values at a set of cells; the parameters are the number of cells and a family. -/
abbrev meetSignature : Signature where
  Params := Σ N : ℕ, Finset (Finset (Fin N))
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Values at a family of sets of cells, with the number of cells as parameter. -/
abbrev countSignature : Signature where
  Params := ℕ
  State N := Finset (Finset (Fin N))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- The family of both sets of one cell is closed under symmetric difference. -/
private theorem closed_one :
    ∀ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), ∀ T ∈ ({∅, {0}} : Finset (Finset (Fin 1))),
      S ∆ T ∈ ({∅, {0}} : Finset (Finset (Fin 1))) := by
  decide

/-! Twice the number of members meeting a set oddly, as a function of the set. -/
namespace OddMeet

abbrev signature : Signature := meetSignature

def actual : Realization signature :=
  realize signature (fun _ p A => if ∃ S ∈ p.2, Odd (S ∩ A).card then #p.2 else 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    ∀ A : Finset (Fin N), 2 * #{S ∈ K | Odd (S ∩ A).card} = r.readout () ⟨N, K⟩ A

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 2 * #{S ∈ ({∅, {0}} : Finset (Finset (Fin 1))) | Odd (S ∩ {0}).card} = 0 := h closed_one {0}
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, {∅, {0}}⟩, ∅, {0}, ?_⟩
  change (if ∃ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), Odd (S ∩ ∅).card then 2 else 0) ≠
    if ∃ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), Odd (S ∩ {0}).card then 2 else 0
  decide

def source_registration : Registration arena (type_of% @two_mul_card_odd_inter) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_mul_card_odd_inter, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end OddMeet

def two_mul_card_odd_inter_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_mul_card_odd_inter) (Realization OddMeet.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.two_mul_card_odd_inter_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.OddMeet.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨OddMeet.arena⟩, objectArena := .source ⟨OddMeet.arena⟩
  realization := .source OddMeet.arena ⟨OddMeet.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize OddMeet.signature (fun _ p A => if ∃ S ∈ p.2, Odd (S ∩ A).card then #p.2 else 0) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! Twice the number of members containing a cell, as a function of the cell. -/
namespace CellMeet

abbrev signature : Signature where
  Params := Σ N : ℕ, Finset (Finset (Fin N))
  State p := Fin p.1
  Role := Unit
  Output _ _ := ℕ
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p a => if ∃ S ∈ p.2, a ∈ S then #p.2 else 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    ∀ a : Fin N, 2 * #{S ∈ K | a ∈ S} = r.readout () ⟨N, K⟩ a

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 2 * #{S ∈ ({∅, {0}} : Finset (Finset (Fin 1))) | 0 ∈ S} = 0 := h closed_one 0
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨2, {∅, {0}}⟩, 0, 1, ?_⟩
  change (if ∃ S ∈ ({∅, {0}} : Finset (Finset (Fin 2))), 0 ∈ S then 2 else 0) ≠
    if ∃ S ∈ ({∅, {0}} : Finset (Finset (Fin 2))), 1 ∈ S then 2 else 0
  decide

def source_registration : Registration arena (type_of% @two_mul_card_mem) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_mul_card_mem, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end CellMeet

def two_mul_card_mem_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_mul_card_mem) (Realization CellMeet.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.two_mul_card_mem_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.CellMeet.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨CellMeet.arena⟩, objectArena := .source ⟨CellMeet.arena⟩
  realization := .source CellMeet.arena ⟨CellMeet.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize CellMeet.signature (fun _ p a => if ∃ S ∈ p.2, a ∈ S then #p.2 else 0) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! Twice the sum of the sizes of the members, as a function of the family. -/
namespace SizeSum

abbrev signature : Signature := countSignature

def actual : Realization signature :=
  realize signature (fun _ _ K => #K * #{a | ∃ S ∈ K, a ∈ S}) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    2 * ∑ S ∈ K, #S = r.readout () N K

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 2 * ∑ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), #S = 0 := h closed_one
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, {∅, {0}}, ∅, ?_⟩
  change #({∅, {0}} : Finset (Finset (Fin 1))) * #{a | ∃ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), a ∈ S} ≠
    #(∅ : Finset (Finset (Fin 1))) * #{a | ∃ S ∈ (∅ : Finset (Finset (Fin 1))), a ∈ S}
  decide

def source_registration : Registration arena (type_of% @two_mul_sum_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_mul_sum_card, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SizeSum

def two_mul_sum_card_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_mul_sum_card) (Realization SizeSum.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.two_mul_sum_card_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.SizeSum.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SizeSum.arena⟩, objectArena := .source ⟨SizeSum.arena⟩
  realization := .source SizeSum.arena ⟨SizeSum.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SizeSum.signature (fun _ _ K => #K * #{a | ∃ S ∈ K, a ∈ S}) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! Twice the number of members of odd size, as a function of the family. -/
namespace OddMembers

abbrev signature : Signature := countSignature

def actual : Realization signature :=
  realize signature (fun _ _ K => if ∃ S ∈ K, Odd #S then #K else 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    2 * #{S ∈ K | Odd #S} = r.readout () N K

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 2 * #{S ∈ ({∅, {0}} : Finset (Finset (Fin 1))) | Odd #S} = 0 := h closed_one
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, {∅, {0}}, ∅, ?_⟩
  change (if ∃ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), Odd #S then 2 else 0) ≠
    if ∃ S ∈ (∅ : Finset (Finset (Fin 1))), Odd #S then 0 else 0
  decide

def source_registration : Registration arena (type_of% @two_mul_card_odd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_mul_card_odd, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end OddMembers

def two_mul_card_odd_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_mul_card_odd) (Realization OddMembers.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.two_mul_card_odd_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.OddMembers.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨OddMembers.arena⟩, objectArena := .source ⟨OddMembers.arena⟩
  realization := .source OddMembers.arena ⟨OddMembers.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize OddMembers.signature (fun _ _ K => if ∃ S ∈ K, Odd #S then #K else 0) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The members of even size, as a function of the family. -/
namespace EvenMembers

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Finset (Fin N))
  Role := Unit
  Output _ N := Finset (Finset (Fin N))
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ K => {S ∈ K | Even #S}) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    ∀ S ∈ ({S ∈ K | Even #S} : Finset _), ∀ T ∈ ({S ∈ K | Even #S} : Finset _),
      S ∆ T ∈ r.readout () N K

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact Finset.notMem_empty _ (h closed_one ∅ (by decide) ∅ (by decide))

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, {∅}, ∅, ?_⟩
  change ({S ∈ ({∅} : Finset (Finset (Fin 0))) | Even #S} : Finset _) ≠
    ({S ∈ (∅ : Finset (Finset (Fin 0))) | Even #S} : Finset _)
  decide

def source_registration : Registration arena (type_of% @symmDiff_mem_filter_even) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@symmDiff_mem_filter_even, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end EvenMembers

def symmDiff_mem_filter_even_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@symmDiff_mem_filter_even) (Realization EvenMembers.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.symmDiff_mem_filter_even_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.EvenMembers.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨EvenMembers.arena⟩, objectArena := .source ⟨EvenMembers.arena⟩
  realization := .source EvenMembers.arena ⟨EvenMembers.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize EvenMembers.signature (fun _ _ K => {S ∈ K | Even #S}) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The number of members, as a function of the family. -/
namespace PowerCount

abbrev signature : Signature := countSignature

def actual : Realization signature :=
  realize signature (fun _ _ K => #K) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, K.Nonempty → (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    ∃ k, r.readout () N K = 2 ^ k

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨k, hk⟩ := h (K := {∅, {0}}) ⟨∅, by decide⟩ closed_one
  exact absurd hk.symm (pow_ne_zero k two_ne_zero)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, {∅}, ∅, ?_⟩
  change #({∅} : Finset (Finset (Fin 0))) ≠ #(∅ : Finset (Finset (Fin 0)))
  decide

def source_registration : Registration arena (type_of% @exists_card_eq_two_pow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_card_eq_two_pow, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end PowerCount

def exists_card_eq_two_pow_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_card_eq_two_pow) (Realization PowerCount.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.exists_card_eq_two_pow_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes.PowerCount.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨PowerCount.arena⟩, objectArena := .source ⟨PowerCount.arena⟩
  realization := .source PowerCount.arena ⟨PowerCount.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize PowerCount.signature (fun _ _ K => #K) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes
