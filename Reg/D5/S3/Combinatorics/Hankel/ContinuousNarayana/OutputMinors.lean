import D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound evidence for Jacobi output matrices and their minors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open scoped BigOperators Matrix Polynomial

noncomputable section

namespace outputMatrix_succ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ[X])
    (fun n => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (n : ℕ),
    R.readout () n (outputMatrix b (n + 1))
      (prependIdentity (outputMatrix b n) * borderedMatrix b n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_succ)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_succ, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_succ) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_succ.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors.outputMatrix_succ.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end outputMatrix_succ

namespace outputMatrix_eq_prod_shiftedBordered

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X])
    (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (n : ℕ),
    R.readout () n (outputMatrix b n)
      ((List.ofFn (shiftedBordered b n)).prod)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_eq_prod_shiftedBordered)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_eq_prod_shiftedBordered, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_eq_prod_shiftedBordered) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMatrix_eq_prod_shiftedBordered.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors.outputMatrix_eq_prod_shiftedBordered.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end outputMatrix_eq_prod_shiftedBordered

namespace output_minor_zero

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) {k : ℕ} (I J : Fin k ↪o Fin 1),
    R.readout () () (matrixMinor (outputMatrix b 0) I J)
      (1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0 OrderEmbedding.ofIsEmpty OrderEmbedding.ofIsEmpty

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_zero, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_zero) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors.output_minor_zero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end output_minor_zero

namespace output_minor_eq_chain_sum

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (n k : ℕ)
    (I J : Fin k ↪o Fin (n + 2)),
    R.readout () () (matrixMinor (outputMatrix b (n + 1)) I J)
      (∑ chain : Fin n → MinorIndex (n + 2) k,
        chainTerm (shiftedBordered b (n + 1)) I J chain)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0 0 OrderEmbedding.ofIsEmpty OrderEmbedding.ofIsEmpty

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_eq_chain_sum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_eq_chain_sum, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_eq_chain_sum) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.output_minor_eq_chain_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors.output_minor_eq_chain_sum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end output_minor_eq_chain_sum

end

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.OutputMinors
