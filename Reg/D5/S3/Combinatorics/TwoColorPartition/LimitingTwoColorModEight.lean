import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit PowerSeries
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModFour

namespace Reg.D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℤ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => cCoeff n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, r.readout () () (8*n+6) ≡ 0 [ZMOD 8]

noncomputable def bad : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℤ)) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  have ht := h 0
  change (1 : ℤ) ≡ 0 [ZMOD 8] at ht
  exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 8]) ht

private theorem different : cCoeff 0 ≠ cCoeff 1 := by
  let t (N k : ℕ) : PowerSeries ℤ :=
    (∏ j ∈ Finset.range (N+1), (1 + X ^ (2*k+2+2*j))) *
    invOfUnit (∏ j ∈ Finset.range (N+1), (1 - X ^ (2*k+1+2*j))) 1 ^ 2
  have formula (N : ℕ) : cCoeff N =
      ∑ k ∈ Finset.range (N+1), coeff N (X^(2*k+1) * t N k) := by
    unfold cCoeff
    apply Finset.sum_congr rfl
    intro k _
    dsimp [t]
    rw [← mul_assoc]
    rfl
  rw [formula,formula]
  norm_num [Finset.sum_range_succ, coeff_X_pow_mul', coeff_zero_eq_constantCoeff,
    t,constantCoeff_invOfUnit]

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight.result,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 0, 1, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight.result)
    (type_of% (realize signature (fun _ _ n => cCoeff n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => cCoeff n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[ "body", "fn", "arg" ]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.TwoColorPartition.LimitingTwoColorModEight
