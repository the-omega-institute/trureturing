import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.FourierCircuit.LiteralSectorBellCap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Source bindings for the actual complement readout in both literal Bell-cap endpoints. -/

namespace Reg.D5.S3.Quantum.FourierCircuit.LiteralSectorBellCap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open MUB.LiteralBlochComplement
open MUB.BellFrameCap (DOT PA T)
open MUB.LiteralSectorBellCap
open scoped ComplexOrder Kronecker

noncomputable section

private abbrev Chart (n : ℕ) := Fin n → Qubit
private abbrev identityParams := (n : ℕ) × Chart n
private abbrev identitySignature :=
  Reg.Support.SingleDependentReadout.signature identityParams (fun param => Chart param.1)
    (fun _ => T)
private abbrev capSignature :=
  Reg.Support.SingleDependentReadout.signature (Chart 4) (fun _ => Chart 4) (fun _ => T)

private def identityActual : Realization identitySignature :=
  realize identitySignature (fun _ param v => complement param.2 v) (fun e => nomatch e)

private def capActual : Realization capSignature :=
  realize capSignature (fun _ u v => complement u v) (fun e => nomatch e)

private def zeroReadout : Realization identitySignature :=
  realize identitySignature (fun _ _ _ => 0) (fun e => nomatch e)

private def oneReadout : Realization capSignature :=
  realize capSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def up : Chart 4 := fun _ => ![1, 0]
private def z : Fin 3 → ℝ := ![0, 0, 1]
private def x : Fin 3 → ℝ := ![1, 0, 0]

private theorem up_unit (k : Fin 4) : Complex.normSq (up k 0) + Complex.normSq (up k 1) = 1 := by
  norm_num [up]

private theorem up_mode :
    tensor up up = (4 : ℂ) • (PA z ⊗ₖ PA z) + (0 : ℂ) • (PA x ⊗ₖ PA x) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [tensor, up, z, x, PA, MUB.BellFrameCap.pauli, MUB.LiteralBlochComplement.pauli,
      bloch, blochX, blochY, blochZ, Fin.sum_univ_four, Matrix.kronecker_apply]

private theorem up_not_pos : ¬ (complement up up).PosSemidef := by
  intro h
  have hcap := actual_complement_two_mode_cap up up up_unit up_unit z x z x 4 0
    (by norm_num [z, DOT]) (by norm_num [x, DOT]) (by norm_num [z, DOT])
    (by norm_num [x, DOT]) (by norm_num [z, x, DOT]) (by norm_num [z, x, DOT]) up_mode
  have hbound := hcap.mp h
  norm_num at hbound

private theorem zero_partner : complement up 0 = (1 : T) := by
  have hspin : spin (0 : Qubit) = 0 := by
    funext i
    fin_cases i <;> simp [spin]
  ext i j
  simp [complement, hspin, pairQ, Matrix.vecMulVec_apply]

private theorem up_differs_from_zero : complement up up ≠ complement up 0 := by
  rw [zero_partner]
  intro h
  exact up_not_pos (h ▸ Matrix.PosSemidef.one)

private theorem identity_dependence : ObservationalDependence identitySignature identityActual := by
  intro role
  cases role
  exact ⟨⟨4, up⟩, up, 0, up_differs_from_zero⟩

private theorem cap_dependence : ObservationalDependence capSignature capActual := by
  intro role
  cases role
  exact ⟨up, up, 0, up_differs_from_zero⟩

private abbrev identityArena : Arena where
  signature := identitySignature
  Law R := ∀ {n : ℕ} (u v : Chart n)
    (_ : ∀ k, Complex.normSq (u k 0) + Complex.normSq (u k 1) = 1)
    (_ : ∀ k, Complex.normSq (v k 0) + Complex.normSq (v k 1) = 1),
    (6 : ℂ) • R.readout () ⟨n, u⟩ v = (6 - (n : ℂ)) • (1 : T) + tensor u v

private theorem zero_fails : ¬ identityArena.Law zeroReadout := by
  intro h
  have he := congrArg (fun M : T => M (0, 0) (0, 0)) (h up up up_unit up_unit)
  change ((6 : ℂ) • (0 : T)) (0, 0) (0, 0) =
    ((6 - (4 : ℂ)) • (1 : T) + tensor up up) (0, 0) (0, 0) at he
  rw [up_mode] at he
  norm_num [z, PA, MUB.BellFrameCap.pauli, MUB.LiteralBlochComplement.pauli,
    Matrix.kronecker_apply, Matrix.one_apply] at he

private abbrev capArena : Arena where
  signature := capSignature
  Law R := ∀ (u v : Chart 4)
    (_ : ∀ k, Complex.normSq (u k 0) + Complex.normSq (u k 1) = 1)
    (_ : ∀ k, Complex.normSq (v k 0) + Complex.normSq (v k 1) = 1)
    (r s p q : Fin 3 → ℝ) (a b : ℝ)
    (_ : DOT r r = 1) (_ : DOT s s = 1) (_ : DOT p p = 1) (_ : DOT q q = 1)
    (_ : DOT r s = 0) (_ : DOT p q = 0)
    (_ : tensor u v = (a : ℂ) • (PA r ⊗ₖ PA p) + (b : ℂ) • (PA s ⊗ₖ PA q)),
    (R.readout () u v).PosSemidef ↔ |a| + |b| ≤ 2

private theorem one_fails : ¬ capArena.Law oneReadout := by
  intro h
  have hcap := h up up up_unit up_unit z x z x 4 0
    (by norm_num [z, DOT]) (by norm_num [x, DOT]) (by norm_num [z, DOT])
    (by norm_num [x, DOT]) (by norm_num [z, x, DOT]) (by norm_num [z, x, DOT]) up_mode
  have hbound := hcap.mp (show (1 : T).PosSemidef from Matrix.PosSemidef.one)
  norm_num at hbound

def identityFamily : Registration identityArena (type_of% @actual_complement_as_tensor) where
  actual := identityActual
  bridge := Iff.rfl
  variation := ⟨@actual_complement_as_tensor, zeroReadout, zero_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_fails
  dependence := identity_dependence

def capFamily : Registration capArena (type_of% @actual_complement_two_mode_cap) where
  actual := capActual
  bridge := Iff.rfl
  variation := ⟨@actual_complement_two_mode_cap, oneReadout, one_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ one_fails
  dependence := cap_dependence

def identityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_complement_as_tensor) (Realization identitySignature) Unit Unit where
  unitName := `MUB.LiteralSectorBellCap.actual_complement_as_tensor.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.LiteralSectorBellCap.identityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨identityArena⟩
  objectArena := .source ⟨identityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source identityArena ⟨identityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize identitySignature (fun _ param v => complement param.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.LiteralSectorBellCap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

def capAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_complement_two_mode_cap) (Realization capSignature) Unit Unit where
  unitName := `MUB.LiteralSectorBellCap.actual_complement_two_mode_cap.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.LiteralSectorBellCap.capFamily
  realizationSource := none
  generated := false
  arena := .source ⟨capArena⟩
  objectArena := .source ⟨capArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source capArena ⟨capFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize capSignature (fun _ u v => complement u v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.LiteralSectorBellCap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
      "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
      "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.FourierCircuit.LiteralSectorBellCap
