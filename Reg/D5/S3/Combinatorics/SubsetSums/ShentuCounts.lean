import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SubsetSums.ShentuCounts
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts

namespace Reg.D5.S3.Combinatorics.SubsetSums.ShentuCounts

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℕ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => shentu n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, 8 ≤ n → n < r.readout () () n

noncomputable def bad : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℕ)) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  have ht := h 8 le_rfl
  exact (by decide : ¬ (8 < (0 : ℕ))) ht

private theorem different : shentu 1 ≠ shentu 2 := by decide

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.result,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 1, 2, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.result)
    (type_of% (realize signature (fun _ _ n => shentu n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.SubsetSums.ShentuCounts.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubsetSums.ShentuCounts.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => shentu n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubsetSums.ShentuCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[ "body", "body", "arg" ]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace superpolynomial

abbrev arena : Arena where
  signature := signature
  Law r := ∀ d : ℝ, 0 < d → ∀ B : ℝ, ∃ N : ℕ, 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n → B * (n : ℝ)^d < (r.readout () () n : ℝ)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  obtain ⟨N,_,p⟩ := h 1 zero_lt_one 0
  have z : (0:ℝ) * (N:ℝ)^(1:ℝ) < ((0:ℕ):ℝ) := p N le_rfl
  simpa only [zero_mul, Nat.cast_zero, lt_self_iff_false] using z

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.superpolynomial)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.superpolynomial,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 1, 2, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.superpolynomial)
    (type_of% (realize signature (fun _ _ n => shentu n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.SubsetSums.ShentuCounts.superpolynomial.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubsetSums.ShentuCounts.superpolynomial.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => shentu n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubsetSums.ShentuCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end superpolynomial

namespace sharpBound

abbrev arena : Arena where
  signature := signature
  Law r := (∀ k : ℕ, 78 ≤ k →
      2342 * r.readout () () (k+1) ≤ 2455 * r.readout () () k) ∧
    r.readout () () 82 = 2342 ∧ r.readout () () 83 = 2455

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 2342) h.2.1

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.sharpBound)) where
  actual := actual
  bridge := by dsimp only [arena, actual, realize]; exact Iff.rfl
  variation := ⟨by
    dsimp only [arena, actual, realize]
    exact _root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.sharpBound,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 1, 2, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.sharpBound)
    (type_of% (realize signature (fun _ _ n => shentu n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.SubsetSums.ShentuCounts.sharpBound.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubsetSums.ShentuCounts.sharpBound.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => shentu n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubsetSums.ShentuCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end sharpBound

namespace ratioResult

abbrev arena : Arena where
  signature := signature
  Law r := ∀ k : ℕ, 78 ≤ k → 2 * (r.readout () () (k+1))^8 ≤ 3 * (r.readout () () k)^8

noncomputable def spike : Realization signature :=
  realize signature (fun _ _ n => if n = 79 then 1 else 0) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law spike := by
  intro h
  exact (by decide : ¬ (2 * (1:ℕ)^8 ≤ 3 * (0:ℕ)^8)) (h 78 le_rfl)

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.ratioResult)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.ratioResult,
    spike, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 1, 2, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.SubsetSums.ShentuCounts.ratioResult)
    (type_of% (realize signature (fun _ _ n => shentu n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.SubsetSums.ShentuCounts.ratioResult.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SubsetSums.ShentuCounts.ratioResult.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => shentu n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SubsetSums.ShentuCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ratioResult

end Reg.D5.S3.Combinatorics.SubsetSums.ShentuCounts
