import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit Finset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℕ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n =>
    let N := 16 * n + 6
    ∑ k ∈ (range N).filter (fun k => 0 < k ∧ k ^ 2 < N), (N - k ^ 2).divisors.card)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ,
    let N := 16 * n + 6
    r.readout () () n % 4 = 0

noncomputable def bad : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℕ)) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  have ht := h 0
  change (1 : ℕ) % 4 = 0 at ht
  exact (by decide : (1 : ℕ) % 4 ≠ 0) ht

private theorem different : actual.readout () () 0 ≠ actual.readout () () 1 := by
  have h0 : actual.readout () () 0 = 4 := by decide +kernel
  have h1 : actual.readout () () 1 = 16 := by decide +kernel
  rw [h0, h1]
  decide

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven.conjecture_seven)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven.conjecture_seven,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 0, 1, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven.conjecture_seven)
    (type_of% (realize signature (fun _ _ n =>
      let N := 16 * n + 6
      ∑ k ∈ (range N).filter (fun k => 0 < k ∧ k ^ 2 < N), (N - k ^ 2).divisors.card)
      (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven.conjecture_seven.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n =>
    let N := 16 * n + 6
    ∑ k ∈ (range N).filter (fun k => 0 < k ∧ k ^ 2 < N), (N - k ^ 2).divisors.card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.TwoColorPartition.JirattikansakulConjectureSeven
