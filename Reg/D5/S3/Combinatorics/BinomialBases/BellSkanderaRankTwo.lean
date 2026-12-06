import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo

/-! The cubic coefficient as an observation of an integral polynomial. -/

namespace Reg.D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo

open _root_.D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => Polynomial ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ p => p.coeff 3) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {p : Polynomial ℕ},
    (p.map (Nat.castRingHom ℝ)).Splits →
    p.coeff 0 = 1 → (∀ k ≤ p.natDegree, 0 < p.coeff k) →
    ∀ {a b : ℕ}, b < a → p.coeff 2 = a.choose 2 + b →
    R.readout () () p ≤ a.choose 3 + b.choose 2

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  have hf := h (p := 1) (by simp) (by simp)
    (by simp) (a := 1) (b := 0) (by decide) (by simp [Polynomial.coeff_one])
  change (1 : ℕ) ≤ 0 at hf
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, Polynomial.monomial 3 1, ?_⟩
  change (0 : Polynomial ℕ).coeff 3 ≠ (Polynomial.monomial 3 1).coeff 3
  simp

def coefficientFamily : Registration arena (type_of% @coeff_three_le_rankTwo) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_three_le_rankTwo, rejected, rejectedFails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejectedFails
  dependence := dependence

def coefficientRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coeff_three_le_rankTwo) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo.coeff_three_le_rankTwo.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo.coefficientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨coefficientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p.coeff 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo
