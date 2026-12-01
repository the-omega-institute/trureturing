import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree

open LeanInformationAudit
open _root_.D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private theorem gap (h : 13 ∈ AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ)) : False := by
  let bound : AddSubmonoid ℕ :=
    { carrier := {n | 14 ≤ n ∨ n = 0 ∨ n = 5 ∨ n = 7 ∨ n = 10 ∨ n = 12}
      zero_mem' := Or.inr (Or.inl rfl)
      add_mem' := by
        intro a b ha hb
        change 14 ≤ a ∨ a = 0 ∨ a = 5 ∨ a = 7 ∨ a = 10 ∨ a = 12 at ha
        change 14 ≤ b ∨ b = 0 ∨ b = 5 ∨ b = 7 ∨ b = 10 ∨ b = 12 at hb
        change 14 ≤ a + b ∨ a + b = 0 ∨ a + b = 5 ∨ a + b = 7 ∨
          a + b = 10 ∨ a + b = 12
        omega }
  have hle : AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ) ≤ bound := by
    apply AddSubmonoid.closure_le.mpr
    intro n hn
    simp at hn
    change 14 ≤ n ∨ n = 0 ∨ n = 5 ∨ n = 7 ∨ n = 10 ∨ n = 12
    omega
  have h13 := hle h
  change 14 ≤ 13 ∨ (13 : ℕ) = 0 ∨ 13 = 5 ∨ 13 = 7 ∨ 13 = 10 ∨ 13 = 12 at h13
  omega

private theorem distinguish : S A ≠ S (0 : Matrix (Fin 3) (Fin 3) ℚ) := by
  intro h
  apply gap
  rw [← exponent_semigroup_eq, h]
  change ∀ i j, (((0 : Matrix (Fin 3) (Fin 3) ℚ) ^ 13) i j).den = 1
  rw [zero_pow (by decide : 13 ≠ 0)]
  intro i j
  rfl

namespace Witness

abbrev readoutSignature := signature Unit
  (fun _ => Matrix (Fin 3) (Fin 3) ℚ) (fun _ => AddSubmonoid ℕ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ M => S M) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ⊤) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law R := R.readout () () A = AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply gap
  rw [← h]
  trivial

def evidence : Registration arena (type_of% exponent_semigroup_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exponent_semigroup_eq, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), A, 0, distinguish⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exponent_semigroup_eq (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree.Witness.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree.Witness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ M => S M) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Witness

namespace Minimum

abbrev readoutSignature := signature ℕ
  (fun d => Matrix (Fin d) (Fin d) ℚ) (fun _ => AddSubmonoid ℕ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ M => S M) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ⊤) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law R := IsLeast {d : ℕ | 0 < d ∧ ∃ M : Matrix (Fin d) (Fin d) ℚ,
    R.readout () d M = AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ)} 3

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he⟩ := h.1
  apply gap
  rw [← he]
  trivial

def evidence : Registration arena (type_of% matricial_dimension_eq_three) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨matricial_dimension_eq_three, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨3, A, 0, distinguish⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    matricial_dimension_eq_three (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree.Minimum.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree.Minimum.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ M => S M) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimum

end

end Reg.D5.S3.Arith.NumericalSemigroups.ChhabraGarciaMatricialDimensionThree
