import D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion

open _root_.D5.S3.Quantum.Algebra.ZeitlinSixJ.Racah
open _root_.D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Sigma (fun _ : ℕ => ℕ)
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p i => racahPolynomial p.1 p.2 i) (fun e => nomatch e)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 1⟩, 0, 1, ?_⟩
  change racahPolynomial 2 1 0 ≠ racahPolynomial 2 1 1
  norm_num [racahPolynomial, Finset.sum_range_succ, racahCoefficient, racahMonomial,
    Nat.choose, Nat.factorial_succ]

/-- The central value on the eigenvalue side of the recurrence is the observed scalar. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N j i : ℕ), j < N →
    ((i : ℚ)+1)*((N : ℚ)^2-(i+1)^2)*(racahPolynomial N j i-racahPolynomial N j (i+1)) +
      (i : ℚ)*((N : ℚ)^2-i^2)*(racahPolynomial N j i-racahPolynomial N j (i-1)) =
    2*(2*(i : ℚ)+1)*(j : ℚ)*(j+1)*R.readout () ⟨N, j⟩ i

private theorem zero_fails : ¬ arena.Law zeroReadout := by
  intro h
  have h0 := h 2 1 0 (by decide)
  norm_num [zeroReadout, realize, racahPolynomial, Finset.sum_range_succ,
    racahCoefficient, racahMonomial, Nat.choose, Nat.factorial_succ] at h0

def family : Registration arena (type_of% (@racah_polynomial_recurrence)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨racah_polynomial_recurrence, zeroReadout, zero_fails⟩
  sensitivity := ⟨fun i => ⟨zeroReadout, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, zero_fails⟩, fun e => nomatch e⟩
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@racah_polynomial_recurrence) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion.racah_polynomial_recurrence.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => racahPolynomial p.1 p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Algebra.ZeitlinSixJ.Expansion
