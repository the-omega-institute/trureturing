import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Divisors.QuetCoverage
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Divisors.QuetCoverage

namespace Reg.D5.S3.Arith.Divisors.QuetCoverage

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℕ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => seq n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := r.readout () () 0 = 1 ∧
    (∀ n, candidate (r.readout () ()) n (r.readout () () (n+1)) ∧
      ∀ m, candidate (r.readout () ()) n m → r.readout () () (n+1) ≤ m) ∧
    ∀ t : ℕ, 0 < t → ∃ i, r.readout () () i = t

noncomputable def bad : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℕ)) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  exact Nat.zero_ne_one h.1

private theorem different : seq 0 ≠ seq 1 := by
  exact (result.2.1 0).1.2.2 0 le_rfl

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Arith.Divisors.QuetCoverage.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Arith.Divisors.QuetCoverage.result,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 0, 1, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Arith.Divisors.QuetCoverage.result)
    (type_of% (realize signature (fun _ _ n => seq n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Arith.Divisors.QuetCoverage.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Divisors.QuetCoverage.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => seq n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Divisors.QuetCoverage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[ "arg", "arg", "body", "body", "arg", "body", "fn", "arg" ]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Divisors.QuetCoverage
