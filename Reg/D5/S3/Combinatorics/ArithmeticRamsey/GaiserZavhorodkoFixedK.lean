import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Tactic.FinCases
import D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFixedK

/-! # The interval endpoints for the fixed-additive-arity Rado bounds -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFixedK

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.GaiserZavhorodko

namespace Upper

abbrev signature : DependentFamily.Signature where
  Params := Σ _ : ℕ, ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ p l => fixedKEndpoint p.1 p.2 l) (fun e => nomatch e)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ k q : ℕ,
    (∃ L : ℕ, ∀ l ≥ L, Forces k l (R.readout () ⟨k, q⟩ l)) ↔
      1 ≤ k ∧ (k = 1 ∨ 1 ≤ q)

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨L, hL⟩ := (h 2 1).2 ⟨by decide, Or.inr le_rfl⟩
  rcases hL L le_rfl (fun _ => true) with ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩
  · exact (Nat.not_le_of_lt hv.1) hv.2.1
  · exact (Nat.not_le_of_lt hv.1) hv.2.1

def familyRegistration : DependentFamily.Registration arena (type_of% (@eventualFixedK)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨eventualFixedK, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨2, 1⟩, 1, 2, ?_⟩
    change fixedKEndpoint 2 1 1 ≠ fixedKEndpoint 2 1 2
    have one : fixedKEndpoint 2 1 1 = 3 := by
      change ⌊((2 : ℚ) + 1 / 1) * 1⌋₊ = 3
      norm_num
    have two : fixedKEndpoint 2 1 2 = 6 := by
      change ⌊((2 : ℚ) + 1 / 1) * 2⌋₊ = 6
      norm_num
    rw [one, two]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@eventualFixedK) (DependentFamily.Realization signature) Type Unit where
  unitName := `GaiserZavhorodko.eventualFixedK.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFixedK.Upper.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ p l => fixedKEndpoint p.1 p.2 l) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFixedK
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Upper

namespace Threshold

abbrev signature : DependentFamily.Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Fin 6
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ k l => offDiagonalRado k l) (fun e => nomatch e)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ (k : ℕ) (_hk : 1 ≤ k),
    (∀ l ≥ k, k * l + k - 1 ≤ R.readout ⟨0, by decide⟩ k l) ∧
    (∀ l ≥ 1, k * l ≤ R.readout ⟨1, by decide⟩ k l) ∧
    (k = 1 → ∀ l ≥ 1, R.readout ⟨2, by decide⟩ k l = l) ∧
    R.readout ⟨3, by decide⟩ k 1 = k ∧
    (∀ l ≥ 1, IsLeast {n : ℕ | Forces k l n} (R.readout ⟨4, by decide⟩ k l)) ∧
    Filter.Tendsto (fun l : ℕ => (R.readout ⟨5, by decide⟩ k l : ℝ) / l)
      Filter.atTop (nhds (k : ℝ))

noncomputable def erased (i : Fin 6) : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun j k l => if j = i then 0 else offDiagonalRado k l) (fun e => nomatch e)

private theorem erased_fails (i : Fin 6) : ¬ arena.Law (erased i) := by
  intro h
  have h₂ := h 2 (by decide)
  fin_cases i
  · have hbad := h₂.1 2 le_rfl
    change 2 * 2 + 2 - 1 ≤ (if (0 : Fin 6) = 0 then 0 else offDiagonalRado 2 2) at hbad
    simp at hbad
  · have hbad := h₂.2.1 1 le_rfl
    change 2 * 1 ≤ (if (1 : Fin 6) = 1 then 0 else offDiagonalRado 2 1) at hbad
    simp at hbad
  · have hbad := (h 1 (by decide)).2.2.1 rfl 1 le_rfl
    change (if (2 : Fin 6) = 2 then 0 else offDiagonalRado 1 1) = 1 at hbad
    simp at hbad
  · have hbad := h₂.2.2.2.1
    change (if (3 : Fin 6) = 3 then 0 else offDiagonalRado 2 1) = 2 at hbad
    simp at hbad
  · have hbad := (h₂.2.2.2.2.1 1 le_rfl).1
    change Forces 2 1 0 at hbad
    rcases hbad (fun _ => true) with ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩
    · exact (Nat.not_le_of_lt hv.1) hv.2.1
    · exact (Nat.not_le_of_lt hv.1) hv.2.1
  · have hlim := h₂.2.2.2.2.2
    change Filter.Tendsto
      (fun l : ℕ => (↑(if (5 : Fin 6) = 5 then 0 else offDiagonalRado 2 l) : ℝ) / l)
      Filter.atTop (nhds (2 : ℝ)) at hlim
    have hlim' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 2) := by
      simp at hlim
    have hzero : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds
    exact (by norm_num : (0 : ℝ) ≠ 2) (tendsto_nhds_unique hzero hlim')

noncomputable def familyRegistration :
    DependentFamily.Registration arena (type_of% (@fixedKThresholdLimit)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixedKThresholdLimit, erased 0, erased_fails 0⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased i, ?_, rfl, erased_fails i⟩
      intro j hj
      funext k l
      change offDiagonalRado k l = if j = i then 0 else offDiagonalRado k l
      exact (ite_eq_right hj).symm
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let n := offDiagonalRado 2 2
    refine ⟨2, 2, n + 2, ?_⟩
    change n ≠ offDiagonalRado 2 (n + 2)
    have h := (fixedKThresholdLimit 2 (by decide)).1 (n + 2) (by omega)
    omega

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@fixedKThresholdLimit) (DependentFamily.Realization signature) Type Unit where
  unitName := `GaiserZavhorodko.fixedKThresholdLimit.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFixedK.Threshold.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ k l => offDiagonalRado k l) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFixedK
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "fn", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "arg", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "arg", "arg", "arg", "fn", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "arg", "arg", "arg", "arg", "fn", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Threshold

end Reg.D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoFixedK
