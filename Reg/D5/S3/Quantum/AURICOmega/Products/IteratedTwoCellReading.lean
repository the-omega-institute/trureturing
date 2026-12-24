import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
import Reg.Support.DependentFamily

/-! Source-bound audits of the reading of `N` unit-quaternion cells obtained by folding the
two-cell rule over the single-cell readings.

The audited observations are the permuted second configuration `y ∘ σ` in the order invariance,
as a function of the configuration; the denominator `1 + ε` of the closed form; the parameter of
the joint reading that the reading of two cells equals; the weights `iteratedWeight ε N` of the
mixture expansion, as a function of the parameter; the sum `∑ j ∈ [1, N), ((1 - ε) / 2) ^ j` in
the condition for a fixed number of cells, as a function of that number; and the iterated
reading itself, as a function of the first configuration, in the condition for all numbers of
cells. Each rejected law replaces the observation by a constant. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading

open _root_.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The single-cell reading of the unit quaternions `1` and `-1` is zero. -/
private theorem kappa_one_neg_one : quaternionModel.kappa 1 (-1) = 0 := by
  change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
  rw [Unitary.coe_neg, inner_neg_right, OneMemClass.coe_one, real_inner_self_eq_norm_sq, norm_one]
  norm_num

/-! The permuted second configuration in the order invariance. -/
namespace Order

/-- The number of cells and the permutation. -/
abbrev Params := Σ N : ℕ, Equiv.Perm (Fin N)

abbrev signature : Signature where
  Params := Params
  State p := Fin p.1 → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Fin p.1 → unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => y ∘ p.2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (ε : ℝ) (σ : Equiv.Perm (Fin N)) (x y : Fin N → unitary ℍ[ℝ]),
    iteratedReading ε N (x ∘ σ) (r.readout () ⟨N, σ⟩ y) = iteratedReading ε N x y

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : iteratedReading 0 1 ((1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1))) 1 =
      iteratedReading 0 1 1 (-1) := h 0 1 1 (-1)
  simp [iteratedReading, twoCellRule, quaternionModel.kappa_self, kappa_one_neg_one] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, 1⟩, 1, -1, fun h => ?_⟩
  have h' : (1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1)) =
      (-1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1)) := h
  have h0 := congrArg (fun z : unitary ℍ[ℝ] => (z : ℍ[ℝ]).re) (congrFun h' 0)
  simp only [Function.comp_apply, Pi.one_apply, Pi.neg_apply, Unitary.coe_neg,
    OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at h0
  norm_num at h0

def source_registration : Registration arena (type_of% @iteratedReading_comp_perm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@iteratedReading_comp_perm, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Order

def iteratedReading_comp_perm_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@iteratedReading_comp_perm) (Realization Order.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.iteratedReading_comp_perm_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.Order.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Order.arena⟩
  objectArena := .source ⟨Order.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Order.arena ⟨Order.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Order.signature (fun _ p y => y ∘ p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The denominator of the closed form. -/
namespace Denominator

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => 1 + ε) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {ε : ℝ} (_hε : ε ≠ -1) (x y : Fin N → unitary ℍ[ℝ]),
    iteratedReading ε N x y =
      (ε + ∏ a, (quaternionModel.kappa (x a) (y a) -
        ε * (1 - quaternionModel.kappa (x a) (y a)))) / r.readout () () ε

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 0) (ε := 1) (by norm_num) (fun i => i.elim0) (fun i => i.elim0)
  norm_num [iteratedReading, constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change (1 : ℝ) + 0 ≠ 1 + 1
  norm_num

def source_registration : Registration arena (type_of% @iteratedReading_eq_div) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@iteratedReading_eq_div, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Denominator

def iteratedReading_eq_div_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@iteratedReading_eq_div) (Realization Denominator.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.iteratedReading_eq_div_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.Denominator.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Denominator.arena⟩
  objectArena := .source ⟨Denominator.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Denominator.arena ⟨Denominator.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Denominator.signature (fun _ _ ε => 1 + ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The parameter of the joint reading of two cells. -/
namespace TwoCells

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => ε) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (x y : Fin 2 → unitary ℍ[ℝ]),
    iteratedReading ε 2 x y = reading (r.readout () () ε) (x 0, x 1) (y 0, y 1)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : iteratedReading 1 2 1 (-1) = reading 0 (1, 1) (-1, -1) := h 1 1 (-1)
  simp [iteratedReading, twoCellRule, reading, List.ofFn_succ, kappa_one_neg_one] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def source_registration : Registration arena (type_of% @iteratedReading_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@iteratedReading_two, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end TwoCells

def iteratedReading_two_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@iteratedReading_two) (Realization TwoCells.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.iteratedReading_two_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.TwoCells.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨TwoCells.arena⟩
  objectArena := .source ⟨TwoCells.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source TwoCells.arena ⟨TwoCells.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TwoCells.signature (fun _ _ ε => ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The weights of the mixture expansion, as a function of the parameter. -/
namespace Weights

abbrev signature : Signature where
  Params := ℕ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Fin p) → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N ε => iteratedWeight ε N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (ε : ℝ), iteratedReading ε N = mixture (r.readout () N ε)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := congrFun (congrFun (h (N := 0) 0) Fin.elim0) Fin.elim0
  simp [iteratedReading, mixture, constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨2, 1, -1, fun h => ?_⟩
  have h' : iteratedWeight 1 2 = iteratedWeight (-1) 2 := h
  have h0 := congrFun h' ∅
  norm_num [iteratedWeight, Finset.sum_range_succ] at h0

def source_registration : Registration arena (type_of% @iteratedReading_eq_mixture) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@iteratedReading_eq_mixture, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Weights

def iteratedReading_eq_mixture_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@iteratedReading_eq_mixture) (Realization Weights.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.iteratedReading_eq_mixture_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.Weights.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Weights.arena⟩
  objectArena := .source ⟨Weights.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Weights.arena ⟨Weights.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Weights.signature (fun _ N ε => iteratedWeight ε N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The sum in the condition for a fixed number of cells, as a function of the number of cells. -/
namespace FixedCells

abbrev signature : Signature where
  Params := ℝ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ ε N => ∑ j ∈ Finset.Ico 1 N, ((1 - ε) / 2) ^ j) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ) (N : ℕ), IsMarginalReading (iteratedReading ε N) ↔
    N ≤ 1 ∨ ε ≤ 1 ∧ r.readout () ε N ≤ 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (isMarginalReading_iteratedReading_iff (-3) 2).1
    ((h (-3) 2).2 (Or.inr ⟨by norm_num, zero_le_one⟩))
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨-1, 1, 2, ?_⟩
  change ∑ j ∈ Finset.Ico 1 1, ((1 - (-1 : ℝ)) / 2) ^ j ≠ ∑ j ∈ Finset.Ico 1 2, ((1 - (-1 : ℝ)) / 2) ^ j
  norm_num

def source_registration : Registration arena (type_of% @isMarginalReading_iteratedReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isMarginalReading_iteratedReading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FixedCells

def isMarginalReading_iteratedReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isMarginalReading_iteratedReading_iff) (Realization FixedCells.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.isMarginalReading_iteratedReading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.FixedCells.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FixedCells.arena⟩
  objectArena := .source ⟨FixedCells.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FixedCells.arena ⟨FixedCells.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FixedCells.signature (fun _ ε N => ∑ j ∈ Finset.Ico 1 N, ((1 - ε) / 2) ^ j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }



/-! The iterated reading, as a function of the first configuration. -/
namespace AllCells

abbrev signature : Signature where
  Params := Σ _ : ℝ, ℕ
  State p := Fin p.2 → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := (Fin p.2 → unitary ℍ[ℝ]) → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p x => iteratedReading p.1 p.2 x) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ ε : ℝ, (∀ N, IsMarginalReading (r.readout () ⟨ε, N⟩)) ↔ 0 ≤ ε ∧ ε ≤ 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) = quaternionModel.kappa 1 1 :=
    ((h 0).2 ⟨le_rfl, zero_le_one⟩ 1).marginal 0 1
  rw [quaternionModel.kappa_self] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, 1⟩, 1, fun _ => -1, fun h => ?_⟩
  have h' : iteratedReading 0 1 1 (fun _ => -1) = iteratedReading 0 1 (fun _ => -1) fun _ => -1 :=
    congrFun h fun _ => -1
  simp [iteratedReading, twoCellRule, quaternionModel.kappa_self, kappa_one_neg_one] at h'

def source_registration : Registration arena (type_of% @forall_isMarginalReading_iteratedReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forall_isMarginalReading_iteratedReading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end AllCells

def forall_isMarginalReading_iteratedReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@forall_isMarginalReading_iteratedReading_iff) (Realization AllCells.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.forall_isMarginalReading_iteratedReading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading.AllCells.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨AllCells.arena⟩
  objectArena := .source ⟨AllCells.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source AllCells.arena ⟨AllCells.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize AllCells.signature (fun _ p x => iteratedReading p.1 p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }



end

end Reg.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
