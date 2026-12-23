import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open PrimeDigitProducts

namespace Reg.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits

noncomputable section

private abbrev scaleSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev scaleArena : Arena where
  signature := scaleSignature
  Law R := ∀ n, 0 < R.readout () () n

private def actual : Realization scaleSignature :=
  realize scaleSignature (fun _ _ n => lawScale n) (fun e => nomatch e)

private def rejected : Realization scaleSignature :=
  realize scaleSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ scaleArena.Law rejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (h 0)

private theorem scaleDependence : ObservationalDependence scaleSignature actual := by
  intro r
  cases r
  let n := ⌈Real.exp (Real.exp 1)⌉₊ + 3
  have hₙ : Real.exp (Real.exp 1) ≤ (n : ℝ) := by
    have h := Nat.le_ceil (Real.exp (Real.exp 1))
    dsimp [n]
    push_cast
    linarith
  have hl : Real.exp 1 ≤ Real.log (n : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos _) hₙ
  have hll : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    simpa using Real.log_le_log (Real.exp_pos _) hl
  have hn3 : 3 ≤ n := by dsimp [n]; omega
  refine ⟨(), 0, n, ?_⟩
  change lawScale 0 ≠ lawScale n
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hsq : 1 ≤ (Real.log (Real.log (n : ℝ))) ^ 2 := by nlinarith
  have hmass := mul_le_mul hn3r hsq (by norm_num) (by positivity : 0 ≤ (n : ℝ))
  have h₀ : lawScale 0 = 1 := by norm_num [lawScale]
  rw [h₀, lawScale, ite_eq_left hn3]
  norm_num at hmass
  linarith

def scaleFamily : Registration scaleArena (type_of% @lawScale_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨lawScale_pos, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejectedLaw⟩
      · intro j hj
        exact (hj (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := scaleDependence

def scaleRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lawScale_pos) (Realization scaleSignature) Unit Unit where
  unitName := `PrimeDigitProducts.lawScale_pos.__information_unit
  realizationName := `Reg.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits.scaleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaleArena⟩
  objectArena := .source ⟨scaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleArena ⟨scaleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature
    (fun _ _ n => lawScale n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits
