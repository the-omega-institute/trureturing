import D5.S3.Algebra.CayleyDicksonLeftRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Algebra.CayleyDicksonLeftRank

open CayleyDicksonRank LeanInformationAudit
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix
open scoped TensorProduct

noncomputable section

namespace Sedenion

abbrev sig := signature (Index 3) (fun _ => Index 3) (fun _ => Nat)

def actual : Realization sig :=
  realize sig (fun _ i j => (left (low i) (high j)).rank) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ i j : Index 3, R.readout () i j = if exceptional i j then 12 else 16

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 1 2
  change 0 = (if exceptional (1 : Index 3) 2 then 12 else 16) at bad
  exact (by decide : ¬ (0 = (if exceptional (1 : Index 3) 2 then 12 else 16))) bad

def family : Registration arena (type_of% sedenion_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sedenion_rank, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro i
    refine ⟨1, 0, 2, ?_⟩
    change (left (low (1 : Index 3)) (high (0 : Index 3))).rank ≠
      (left (low (1 : Index 3)) (high (2 : Index 3))).rank
    rw [sedenion_rank, sedenion_rank]
    decide

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    sedenion_rank (Realization sig) Unit Unit where
  unitName := `CayleyDicksonRank.sedenion_rank.__information_unit
  realizationName := `Reg.D5.S3.Algebra.CayleyDicksonLeftRank.Sedenion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ i j => (left (low i) (high j)).rank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonLeftRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sedenion

namespace Octonion

abbrev Mat := Matrix (Index 3) (Index 3) ℚ

abbrev sig := signature (Index 2) (fun _ => Index 2) (fun _ => Mat)

def actual : Realization sig :=
  realize sig (fun _ i j => left (low i) (high j)) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ i j : Index 2, (R.readout () i j).rank = 8

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 0 0
  change (0 : Mat).rank = 8 at bad
  rw [rank_zero] at bad
  omega

def family : Registration arena (type_of% octonion_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨octonion_rank, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro i
    refine ⟨0, 0, 1, ?_⟩
    intro h
    have bad := congrFun (congrFun h (4 : Index 3)) (0 : Index 3)
    change left (low (0 : Index 2)) (high (0 : Index 2)) 4 0 =
      left (low (0 : Index 2)) (high (1 : Index 2)) 4 0 at bad
    change (1 : ℚ) = 0 at bad
    norm_num at bad

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    octonion_rank (Realization sig) Unit Unit where
  unitName := `CayleyDicksonRank.octonion_rank.__information_unit
  realizationName := `Reg.D5.S3.Algebra.CayleyDicksonLeftRank.Octonion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ i j => left (low i) (high j)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonLeftRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Octonion

namespace Action

abbrev sig := signature Nat (fun n => Index n → ℚ) (fun n => Index n → ℚ)

def actual : Realization sig :=
  realize sig (fun _ _ y => y) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ {n : Nat} (a b : Index n) (y : Index n → ℚ),
    left a b *ᵥ y = multiply (axis a + axis b) (R.readout () n y)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := congrFun (h (0 : Index 0) 0 (fun _ => 1)) (0 : Index 0)
  have e : (left (0 : Index 0) 0 *ᵥ fun _ => 1) 0 = 2 := by
    change (∑ k : Index 0, left (0 : Index 0) 0 0 k * 1) = 2
    rw [Finset.sum_eq_single (0 : Index 0)]
    · change (2 : ℚ) * 1 = 2
      simp
    · intro k _ hk
      apply (hk _).elim
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
    · simp
  rw [e] at bad
  change (2 : ℚ) = multiply (axis (0 : Index 0) + axis 0) (fun _ => 0) 0 at bad
  simp [multiply] at bad

def family : Registration arena (type_of% (@left_is_multiply)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@left_is_multiply, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro r
    refine ⟨0, 0, 1, ?_⟩
    intro h
    have bad := congrFun h (0 : Index 0)
    change (0 : ℚ) = 1 at bad
    norm_num at bad

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@left_is_multiply) (Realization sig) Unit Unit where
  unitName := `CayleyDicksonRank.left_is_multiply.__information_unit
  realizationName := `Reg.D5.S3.Algebra.CayleyDicksonLeftRank.Action.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonLeftRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Action

namespace Statistics

abbrev sig := signature (Index 3) (fun _ => Index 3) (fun _ => Nat)

def actual : Realization sig :=
  realize sig (fun _ i j =>
    Module.finrank ℚ (LinearMap.ker (left (low i) (high j)).mulVecLin)) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R :=
    (∀ i j : Index 3,
      let f := (left (low i) (high j)).mulVecLin
      R.readout () i j = (if exceptional i j then 4 else 0) ∧
      Module.finrank ℚ (LinearMap.range (TensorProduct.map (TensorProduct.map f f) f)) =
        (if exceptional i j then 1728 else 4096) ∧
      Module.finrank ℚ (LinearMap.ker (TensorProduct.map (TensorProduct.map f f) f)) =
        (if exceptional i j then 2368 else 0)) ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2 = true)).card = 42 ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => !exceptional ij.1 ij.2 = true)).card = 22 ∧
    multiply (axis (1 : Index 4) + axis 10) (axis 4 - axis 15) = 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h.1 1 2).1
  change 0 = (if exceptional (1 : Index 3) 2 then 4 else 0) at bad
  exact (by decide : ¬ (0 = (if exceptional (1 : Index 3) 2 then 4 else 0))) bad

def family : Registration arena (type_of% sedenion_statistics) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sedenion_statistics, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro r
    refine ⟨1, 0, 2, ?_⟩
    change Module.finrank ℚ (LinearMap.ker (left (low (1 : Index 3)) (high (0 : Index 3))).mulVecLin) ≠
      Module.finrank ℚ (LinearMap.ker (left (low (1 : Index 3)) (high (2 : Index 3))).mulVecLin)
    rw [(sedenion_statistics.1 1 0).1, (sedenion_statistics.1 1 2).1]
    decide

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    sedenion_statistics (Realization sig) Unit Unit where
  unitName := `CayleyDicksonRank.sedenion_statistics.__information_unit
  realizationName := `Reg.D5.S3.Algebra.CayleyDicksonLeftRank.Statistics.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ i j =>
    Module.finrank ℚ (LinearMap.ker (left (low i) (high j)).mulVecLin)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonLeftRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Statistics

end

end Reg.D5.S3.Algebra.CayleyDicksonLeftRank
