import D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound readout of the adjacent sum in the first gcd condition. -/

namespace Reg.D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation

open _root_.D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev Params := (n : ℕ) × (Fin (n + 1) ≃ Fin (n + 1))

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params
    (fun p => Fin (p.1 + 1)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ ⟨n, e⟩ i => (e i : ℕ) + (e (finRotate (n + 1) i) : ℕ))
    (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 0 < n → n ≠ 2 → n ≠ 4 →
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧ e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin (n + 1),
        Nat.gcd (R.readout () ⟨n, e⟩ i) (n - 1) = 1 ∧
        Nat.gcd ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) (n + 1) = 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨e, _, _, edges⟩ := law 1 (by decide) (by decide) (by decide)
  have h := (edges 0).1
  change Nat.gcd 2 0 = 1 at h
  exact (by decide : Nat.gcd 2 0 ≠ 1) h

def sourceRegistration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨⟨3, Equiv.refl (Fin 4)⟩, 0, 1, ?_⟩
    change (1 : ℕ) ≠ 3
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨n, e⟩ i => (e i : ℕ) + (e (finRotate (n + 1) i) : ℕ))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "body",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation
