import D5.S3.Combinatorics.Permanental.WeightedPermutationSums
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Ring.ULift

/-! Observations of the permutation in the weight criteria, and of the size in the permanent
criterion. -/

namespace Reg.D5.S3.Combinatorics.Permanental.WeightedPermutationSums

open _root_.D5.S3.Combinatorics.Permanental.WeightedPermutationSums
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Equiv Matrix
open LeanInformationAudit

noncomputable section

universe u

private abbrev permSignature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun n => Perm (Fin n)) (fun n => Perm (Fin n))

private def permActual : Realization permSignature :=
  realize permSignature (fun _ _ σ => σ) (fun e => nomatch e)

private def permConstant : Realization permSignature :=
  realize permSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem perm_depends : ObservationalDependence permSignature permActual := by
  intro _
  refine ⟨2, 1, swap 0 1, ?_⟩
  change (1 : Perm (Fin 2)) ≠ swap 0 1
  decide

private abbrev Z := ULift.{u} ℤ

private theorem two_ne : (2 : Z.{u}) ≠ 0 := fun h => by
  have h2 : (2 : ℤ) = 0 := congrArg ULift.down h
  exact absurd h2 (by decide)

/-- The determinant weights on two letters. -/
private abbrev signWeight : Perm (Fin 2) → Z.{u} :=
  fun σ => 1 * ((Perm.sign σ : ℤ) : Z.{u})

private theorem signWeight_one : signWeight.{u} 1 = 1 := by simp [signWeight]

private theorem signWeight_swap : signWeight.{u} (swap 0 1) = -1 := by
  simp [signWeight, Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

private abbrev rowArena : Arena where
  signature := permSignature
  Law obs := ∀ {R : Type u} [CommRing R] {n : ℕ} (f : Perm (Fin n) → R) {i j : Fin n}
    (_ : i ≠ j) (t : R),
    (∀ A : Matrix (Fin n) (Fin n) R,
        weightedPermSum f (A.updateRow i (A i + t • A j)) = weightedPermSum f A) ↔
      ∀ σ : Perm (Fin n), t * (f σ + f (obs.readout () n σ * swap i j)) = 0

private theorem row_rejected : ¬ rowArena.{u}.Law permConstant := by
  intro law
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h := (law signWeight.{u} h01 1).1
    ((weightedPermSum_rowAdd_invariant_iff signWeight.{u} h01 1).2 fun σ => by
      simp [signWeight, Perm.sign_swap h01]) (swap 0 1)
  change (1 : Z.{u}) * (signWeight (swap 0 1) + signWeight (1 * swap 0 1)) = 0 at h
  rw [one_mul, one_mul, signWeight_swap] at h
  exact two_ne (by linear_combination -h)

def rowSource :
    Registration rowArena.{u} (type_of% @weightedPermSum_rowAdd_invariant_iff.{u}) where
  actual := permActual
  bridge := Iff.rfl
  variation := ⟨@weightedPermSum_rowAdd_invariant_iff, permConstant, row_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ row_rejected
  dependence := perm_depends

private abbrev allArena : Arena where
  signature := permSignature
  Law obs := ∀ {R : Type u} [CommRing R] {n : ℕ} (f : Perm (Fin n) → R),
    (∀ i j : Fin n, i ≠ j → ∀ A : Matrix (Fin n) (Fin n) R,
        weightedPermSum f (A.updateRow i (A i + A j)) = weightedPermSum f A) ↔
      ∃ c : R, f = fun σ => c * ((Perm.sign (obs.readout () n σ) : ℤ) : R)

private theorem const_ne {c : Z.{u}}
    (h : signWeight.{u} = fun _ => c * ((Perm.sign (1 : Perm (Fin 2)) : ℤ) : Z.{u})) :
    False := by
  have h1 := (congrFun h 1).trans (congrFun h (swap 0 1)).symm
  rw [signWeight_one, signWeight_swap] at h1
  exact two_ne (by linear_combination h1)

private theorem all_rejected : ¬ allArena.{u}.Law permConstant := by
  intro law
  obtain ⟨c, hc⟩ := (law signWeight.{u}).1
    ((weightedPermSum_rowAdd_invariant_all_iff signWeight.{u}).2 ⟨1, rfl⟩)
  exact const_ne hc

def allSource :
    Registration allArena.{u} (type_of% @weightedPermSum_rowAdd_invariant_all_iff.{u}) where
  actual := permActual
  bridge := Iff.rfl
  variation := ⟨@weightedPermSum_rowAdd_invariant_all_iff, permConstant, all_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ all_rejected
  dependence := perm_depends

private abbrev mulArena : Arena where
  signature := permSignature
  Law obs := ∀ {R : Type u} [CommRing R] {n : ℕ} (f : Perm (Fin n) → R),
    (∀ A B : Matrix (Fin n) (Fin n) R,
        weightedPermSum f (A * B) = weightedPermSum f A * weightedPermSum f B) ↔
      ∃ e : R, e * e = e ∧ f = fun σ => e * ((Perm.sign (obs.readout () n σ) : ℤ) : R)

private theorem mul_rejected : ¬ mulArena.{u}.Law permConstant := by
  intro law
  obtain ⟨c, -, hc⟩ := (law signWeight.{u}).1
    ((weightedPermSum_mul_iff signWeight.{u}).2 ⟨1, one_mul 1, rfl⟩)
  exact const_ne hc

def mulSource :
    Registration mulArena.{u} (type_of% @weightedPermSum_mul_iff.{u}) where
  actual := permActual
  bridge := Iff.rfl
  variation := ⟨@weightedPermSum_mul_iff, permConstant, mul_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ mul_rejected
  dependence := perm_depends

private abbrev sizeSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def sizeActual : Realization sizeSignature :=
  realize sizeSignature (fun _ _ n => n) (fun e => nomatch e)

private def sizeConstant : Realization sizeSignature :=
  realize sizeSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem size_depends : ObservationalDependence sizeSignature sizeActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev permanentArena : Arena where
  signature := sizeSignature
  Law obs := ∀ {R : Type u} [CommRing R] {n : ℕ} (_ : 2 ≤ obs.readout () () n),
    List.TFAE [
      ∃ i j : Fin n, i ≠ j ∧ ∀ A : Matrix (Fin n) (Fin n) R,
        (A.updateRow i (A i + A j)).permanent = A.permanent,
      ∀ i j : Fin n, i ≠ j → ∀ A : Matrix (Fin n) (Fin n) R,
        (A.updateRow i (A i + A j)).permanent = A.permanent,
      ∀ A B : Matrix (Fin n) (Fin n) R, (A * B).permanent = A.permanent * B.permanent,
      (2 : R) = 0]

private theorem permanent_rejected : ¬ permanentArena.{u}.Law sizeConstant := by
  intro law
  have h : (∀ A B : Matrix (Fin 0) (Fin 0) Z.{u},
      (A * B).permanent = A.permanent * B.permanent) ↔ (2 : Z.{u}) = 0 :=
    (law (R := Z.{u}) (n := 0) (le_refl 2)).out 3 4
  exact two_ne (h.1 fun A B => by simp [permanent])

def permanentSource :
    Registration permanentArena.{u} (type_of% @permanent_rowAdd_mul_tfae.{u}) where
  actual := sizeActual
  bridge := Iff.rfl
  variation := ⟨@permanent_rowAdd_mul_tfae, sizeConstant, permanent_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ permanent_rejected
  dependence := size_depends

def rowAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weightedPermSum_rowAdd_invariant_iff.{u}) (Realization permSignature) Unit Unit where
  unitName := .str ``weightedPermSum_rowAdd_invariant_iff "audit"
  realizationName := ``rowSource
  realizationSource := none
  generated := false
  arena := .source ⟨rowArena⟩
  objectArena := .source ⟨rowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowArena ⟨rowSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize permSignature (fun _ _ σ => σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.WeightedPermutationSums
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def allAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weightedPermSum_rowAdd_invariant_all_iff.{u}) (Realization permSignature) Unit Unit where
  unitName := .str ``weightedPermSum_rowAdd_invariant_all_iff "audit"
  realizationName := ``allSource
  realizationSource := none
  generated := false
  arena := .source ⟨allArena⟩
  objectArena := .source ⟨allArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source allArena ⟨allSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize permSignature (fun _ _ σ => σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.WeightedPermutationSums
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def mulAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weightedPermSum_mul_iff.{u}) (Realization permSignature) Unit Unit where
  unitName := .str ``weightedPermSum_mul_iff "audit"
  realizationName := ``mulSource
  realizationSource := none
  generated := false
  arena := .source ⟨mulArena⟩
  objectArena := .source ⟨mulArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mulArena ⟨mulSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize permSignature (fun _ _ σ => σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.WeightedPermutationSums
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "arg", "body",
        "arg", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def permanentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@permanent_rowAdd_mul_tfae.{u}) (Realization sizeSignature) Unit Unit where
  unitName := .str ``permanent_rowAdd_mul_tfae "audit"
  realizationName := ``permanentSource
  realizationSource := none
  generated := false
  arena := .source ⟨permanentArena⟩
  objectArena := .source ⟨permanentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source permanentArena ⟨permanentSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sizeSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.WeightedPermutationSums
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permanental.WeightedPermutationSums
