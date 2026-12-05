import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight

open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ × ℕ) (fun _ => ℤ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ qc u => qc.1*qc.2/(qc.1.gcd u.natAbs)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p q c : ℕ) (u v : ℤ), p.Coprime q → 0 < q →
    u^2+v^2=(c:ℤ)^2 → (∃ x y z : ℤ, u*x + v*y + (c:ℤ)*z = 1) →
    let D := R.readout () (q, c) u
    let M := if (2:ℤ)^(q.factorization 2+1)∣u then 4*D else 8*D
    let X := (p:ℚ)/q*(u:ℚ)/c
    let Z := (v:ℚ)/c
    (IsLeast {H : ℕ | 0<H ∧ coordinateClears H X Z} D ∧
        ∀ H : ℕ, coordinateClears H X Z ↔ D ∣ H) ∧
      (IsLeast {H : ℕ | 0<H ∧ clears H (output X Z)} M ∧
        ∀ H : ℕ, clears H (output X Z) ↔ M ∣ H)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have impossible :=
    (h 1 1 1 0 1 (by decide) (by decide) (by norm_num) ⟨0, 1, 0, by norm_num⟩).1.1.1.1
  exact (Nat.lt_irrefl 0) impossible

def source : Registration arena (type_of% @exact_heights) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_heights, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro role
    refine ⟨(2,1), 0, 1, ?_⟩
    change 2*1/(Nat.gcd 2 (0:ℤ).natAbs) ≠ 2*1/(Nat.gcd 2 (1:ℤ).natAbs)
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_heights) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight.exact_heights.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ qc u => qc.1*qc.2/(qc.1.gcd u.natAbs))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight
