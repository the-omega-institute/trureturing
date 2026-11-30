import D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound evidence for weighted Jacobi powers and Hankel minors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open scoped BigOperators Matrix Polynomial

noncomputable section

namespace heightWeight_zero

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ),
    R.readout () () (heightWeight b 0)
      (1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_zero, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_zero) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.heightWeight_zero.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end heightWeight_zero

namespace heightWeight_succ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (h : ℕ),
    R.readout () () (heightWeight b (h + 1))
      (heightWeight b h * (Polynomial.X * Polynomial.C (b (h + 1))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_succ)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_succ, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_succ) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_succ.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.heightWeight_succ.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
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

end heightWeight_succ

namespace heightWeight_eq_C_mul_X_pow

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (h : ℕ),
    R.readout () () (heightWeight b h)
      (Polynomial.C (∏ a ∈ Finset.range h, b (a + 1)) * Polynomial.X ^ h)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_eq_C_mul_X_pow)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_eq_C_mul_X_pow, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_eq_C_mul_X_pow) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.heightWeight_eq_C_mul_X_pow.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.heightWeight_eq_C_mul_X_pow.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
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

end heightWeight_eq_C_mul_X_pow

namespace jacobiMatrix_pow_apply_eq_zero

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) {n : ℕ} (p : ℕ) (i j : Fin n)
    (_h : i.val + p < j.val),
    R.readout () () ((jacobiMatrix b n ^ p) i j)
      (0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 2 0 0 1 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_apply_eq_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_apply_eq_zero, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_apply_eq_zero) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_apply_eq_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.jacobiMatrix_pow_apply_eq_zero.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end jacobiMatrix_pow_apply_eq_zero

namespace jacobiMatrix_pow_castLE

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N)
    (p : ℕ) (i j : Fin n) (_h : i.val + j.val + p < 2 * n),
    R.readout () () ((jacobiMatrix b N ^ p) (Fin.castLE hn i) (Fin.castLE hn j))
      ((jacobiMatrix b n ^ p) i j)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 1 1 (by decide) 0 0 0 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_castLE)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_castLE, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_castLE) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_castLE.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.jacobiMatrix_pow_castLE.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end jacobiMatrix_pow_castLE

namespace jacobiMatrix_pow_zero_zero

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (p N : ℕ) (_h : p / 2 ≤ N),
    R.readout () () ((jacobiMatrix b (N + 1) ^ p) 0 0)
      (hankelMoment b p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0 0 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_zero_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_zero_zero, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_zero_zero) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_zero_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.jacobiMatrix_pow_zero_zero.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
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

end jacobiMatrix_pow_zero_zero

namespace jacobiMatrix_pow_mul_weights

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Matrix (Fin (n)) (Fin (n)) ℝ[X])
    (fun n => Matrix (Fin (n)) (Fin (n)) ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (n p : ℕ),
    R.readout () n (jacobiMatrix b n ^ p * Matrix.diagonal (fun i : Fin n => heightWeight b i.val))
      (Matrix.diagonal (fun i : Fin n => heightWeight b i.val) * (jacobiMatrix b n ^ p)ᵀ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 1 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_mul_weights)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_mul_weights, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_mul_weights) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_mul_weights.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.jacobiMatrix_pow_mul_weights.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end jacobiMatrix_pow_mul_weights

namespace jacobiMatrix_pow_to_zero

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) (n p : ℕ) (j : Fin (n + 1)),
    R.readout () () ((jacobiMatrix b (n + 1) ^ p) j 0)
      (heightWeight b j.val * (jacobiMatrix b (n + 1) ^ p) 0 j)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0 0 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_to_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_to_zero, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_to_zero) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMatrix_pow_to_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.jacobiMatrix_pow_to_zero.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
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

end jacobiMatrix_pow_to_zero

namespace hankelMatrix_factorization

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
    R.readout () n (hankelMatrix b n)
      (outputMatrix b n *
      Matrix.diagonal (fun j : Fin (n + 1) => heightWeight b j.val) * (outputMatrix b n)ᵀ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMatrix_factorization)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMatrix_factorization, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMatrix_factorization) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMatrix_factorization.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.hankelMatrix_factorization.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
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

end hankelMatrix_factorization

namespace hankelMinor_cauchyBinet

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) {n k : ℕ}
    (rows cols : Fin k ↪ Fin (n + 1)),
    R.readout () () (((hankelMatrix b n).submatrix rows cols).det)
      (∑ S : {S : Finset (Fin (n + 1)) // S.card = k},
        (∏ a : Fin k, heightWeight b (S.1.orderEmbOfFin S.2 a).val) *
          ((outputMatrix b n).submatrix rows (S.1.orderEmbOfFin S.2)).det *
          ((outputMatrix b n).submatrix cols (S.1.orderEmbOfFin S.2)).det)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0 0 Function.Embedding.ofIsEmpty Function.Embedding.ofIsEmpty

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.hankelMinor_cauchyBinet.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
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

end hankelMinor_cauchyBinet

namespace outputMinor_eq_zero_of_above

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) {n k : ℕ}
    (rows heights : Fin k → Fin (n + 1)) (a : Fin k)
    (_habove : ∀ i, (rows i).val < (heights a).val),
    R.readout () () (((outputMatrix b n).submatrix rows heights).det)
      (0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 1 1 (fun _ => 0) (fun _ => 1) 0 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMinor_eq_zero_of_above)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMinor_eq_zero_of_above, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMinor_eq_zero_of_above) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.outputMinor_eq_zero_of_above.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.outputMinor_eq_zero_of_above.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end outputMinor_eq_zero_of_above

namespace hankelMinor_cauchyBinet_of_bounds

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ[X] → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) {n k : ℕ}
    (rows cols : Fin k ↪ Fin (n + 1)) (rowBound colBound : ℕ)
    (_hrows : ∀ i, (rows i).val ≤ rowBound) (_hcols : ∀ j, (cols j).val ≤ colBound),
    R.readout () () (((hankelMatrix b n).submatrix rows cols).det)
      (∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin (n + 1)) // S.card = k} =>
        ∀ a : Fin k, (S.1.orderEmbOfFin S.2 a).val ≤ min rowBound colBound),
        (∏ a : Fin k, heightWeight b (S.1.orderEmbOfFin S.2 a).val) *
          ((outputMatrix b n).submatrix rows (S.1.orderEmbOfFin S.2)).det *
          ((outputMatrix b n).submatrix cols (S.1.orderEmbOfFin S.2)).det)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0 0 Function.Embedding.ofIsEmpty Function.Embedding.ofIsEmpty 0 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet_of_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet_of_bounds, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet_of_bounds) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMinor_cauchyBinet_of_bounds.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.hankelMinor_cauchyBinet_of_bounds.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end hankelMinor_cauchyBinet_of_bounds

namespace coeff_hankelMinor_cauchyBinet

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b : ℕ → ℝ) {n k : ℕ}
    (rows cols : Fin k ↪ Fin (n + 1)) (d : ℕ),
    R.readout () () ((((hankelMatrix b n).submatrix rows cols).det).coeff d)
      (∑ S : {S : Finset (Fin (n + 1)) // S.card = k},
        let e := S.1.orderEmbOfFin S.2
        let degree := ∑ a : Fin k, (e a).val
        if degree ≤ d then
          (∏ a : Fin k, ∏ h ∈ Finset.range (e a).val, b (h + 1)) *
            (((outputMatrix b n).submatrix rows e).det *
              ((outputMatrix b n).submatrix cols e).det).coeff (d - degree)
        else 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact @h (fun _ => 0) 0 0 Function.Embedding.ofIsEmpty Function.Embedding.ofIsEmpty 0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mpr (congrFun h 1) rfl)

def family : Registration arena (type_of% (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_hankelMinor_cauchyBinet)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_hankelMinor_cauchyBinet, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_hankelMinor_cauchyBinet) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_hankelMinor_cauchyBinet.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization.coeff_hankelMinor_cauchyBinet.family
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
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end coeff_hankelMinor_cauchyBinet

end

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
