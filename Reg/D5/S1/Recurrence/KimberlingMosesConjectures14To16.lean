import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Batteries.Tactic.OpenPrivate
import D5.S1.Recurrence.KimberlingMosesConjectures14To16

set_option autoImplicit false

namespace Reg.D5.S1.Recurrence.KimberlingMosesConjectures14To16
open LeanInformationAudit
open _root_.KimberlingMosesOffsets
open _root_.D5.S3.ConceptDynamics.InformationEscape
open private blocks_solve from D5.S1.Recurrence.KimberlingMosesConjectures14To16

private abbrev Sequences := ℕ → ℕ
private abbrev Params := Σ _ : Sequences, Sequences

private abbrev signature : DependentFamily.Signature where
  Params := Params
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ p n => (p.2 n : ℤ) - (p.1 n : ℤ))
    (fun e => nomatch e)

private abbrev arena (offset : ℕ) (divisible otherwise : ℤ) : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {a b aHat bHat : Sequences},
    (base : Solution 0 a b) → (shifted : Solution offset aHat bHat) → ∀ n : ℕ,
      R.readout () ⟨a, aHat⟩ n = if n % 3 = 0 then divisible else otherwise

private def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails {offset : ℕ} {divisible otherwise : ℤ}
    (hpos : divisible ≠ 0) (base : ∃ a b, Solution 0 a b)
    (shifted : ∃ a b, Solution offset a b) : ¬ (arena offset divisible otherwise).Law erased := by
  obtain ⟨a, b, base⟩ := base
  obtain ⟨aHat, bHat, shifted⟩ := shifted
  intro h
  exact hpos (by simpa [arena, erased, DependentFamily.realize] using (h base shifted (0 : ℕ)).symm)

private def family {offset : ℕ} {divisible otherwise : ℤ} {P : Prop}
    (bridge : P ↔ (arena offset divisible otherwise).Law actual)
    (proof : P) (failure : ¬ (arena offset divisible otherwise).Law erased) :
    DependentFamily.Registration (arena offset divisible otherwise) P where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp proof, erased, failure⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, failure⟩
      intro j different
      exact (different (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨⟨fun _ => 0, id⟩, 0, 1, ?_⟩
    change (0 : ℤ) ≠ 1
    decide

private def selection : Contract.SourceSelection where
  owner := `D5.S1.Recurrence.KimberlingMosesConjectures14To16
  definition := none
  coordinates := #[0, 2]
  readouts := #[{
    path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
    stateBinder := 6
    functionOperand := false
    stateOperand := none
    booleanPredicate := false
  }]

def arena14 : DependentFamily.Arena := arena 2 2 1

private def obligations14 : DependentFamily.Registration arena14 (type_of% (@conjecture14)) :=
  family Iff.rfl (@conjecture14) (erased_fails (by decide)
    ⟨_, _, blocks_solve (Or.inl rfl)⟩ ⟨_, _, blocks_solve (Or.inr (Or.inl rfl))⟩)

def family14 : DependentFamily.Registration arena14 (type_of% (@conjecture14)) where
  actual := actual
  bridge := Iff.rfl
  variation := obligations14.variation
  sensitivity := obligations14.sensitivity
  dependence := obligations14.dependence

noncomputable def registration14 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@conjecture14) (DependentFamily.Realization signature) Unit Unit where
  unitName := `KimberlingMosesOffsets.conjecture14.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.KimberlingMosesConjectures14To16.family14
  realizationSource := none
  generated := false
  arena := .source ⟨arena14⟩
  objectArena := .source ⟨arena14⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena14 ⟨family14⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ p n => (p.2 n : ℤ) - (p.1 n : ℤ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some selection
  continuation := .unknown
  familyRecord := none
  options := #[]

def arena15 : DependentFamily.Arena := arena 3 3 2

private def obligations15 : DependentFamily.Registration arena15 (type_of% (@conjecture15)) :=
  family Iff.rfl (@conjecture15) (erased_fails (by decide)
    ⟨_, _, blocks_solve (Or.inl rfl)⟩ ⟨_, _, blocks_solve (Or.inr (Or.inr (Or.inl rfl)))⟩)

def family15 : DependentFamily.Registration arena15 (type_of% (@conjecture15)) where
  actual := actual
  bridge := Iff.rfl
  variation := obligations15.variation
  sensitivity := obligations15.sensitivity
  dependence := obligations15.dependence

noncomputable def registration15 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@conjecture15) (DependentFamily.Realization signature) Unit Unit where
  unitName := `KimberlingMosesOffsets.conjecture15.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.KimberlingMosesConjectures14To16.family15
  realizationSource := none
  generated := false
  arena := .source ⟨arena15⟩
  objectArena := .source ⟨arena15⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena15 ⟨family15⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ p n => (p.2 n : ℤ) - (p.1 n : ℤ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some selection
  continuation := .unknown
  familyRecord := none
  options := #[]

def arena16 : DependentFamily.Arena := arena 5 5 3

private def obligations16 : DependentFamily.Registration arena16 (type_of% (@conjecture16)) :=
  family Iff.rfl (@conjecture16) (erased_fails (by decide)
    ⟨_, _, blocks_solve (Or.inl rfl)⟩ ⟨_, _, blocks_solve (Or.inr (Or.inr (Or.inr rfl)))⟩)

def family16 : DependentFamily.Registration arena16 (type_of% (@conjecture16)) where
  actual := actual
  bridge := Iff.rfl
  variation := obligations16.variation
  sensitivity := obligations16.sensitivity
  dependence := obligations16.dependence

noncomputable def registration16 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@conjecture16) (DependentFamily.Realization signature) Unit Unit where
  unitName := `KimberlingMosesOffsets.conjecture16.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.KimberlingMosesConjectures14To16.family16
  realizationSource := none
  generated := false
  arena := .source ⟨arena16⟩
  objectArena := .source ⟨arena16⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena16 ⟨family16⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ p n => (p.2 n : ℤ) - (p.1 n : ℤ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some selection
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.KimberlingMosesConjectures14To16
