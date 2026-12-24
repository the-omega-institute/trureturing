import D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the degree read by each jet statement and of the order of the chain rule. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets

open _root_.D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
open _root_.D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets.Jet
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Polynomial Finset

noncomputable section

universe u

private abbrev TestSemiring := ULift.{u} ℕ

private abbrev degreeSignature := signature ℕ (fun n => Fin (n + 1)) (fun n => Fin (n + 1))

private def degreeActual : Realization degreeSignature :=
  realize degreeSignature (fun _ _ i => i) (fun e => nomatch e)

private def degreeRejected : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem degree_dependence : ObservationalDependence degreeSignature degreeActual := by
  intro _
  exact ⟨1, 0, 1, (by decide : (0 : Fin 2) ≠ 1)⟩

private theorem increment_coeff_ne :
    (increment : Jet TestSemiring.{u} 1).coeff 0 ≠ (increment : Jet TestSemiring.{u} 1).coeff 1 :=
  zero_ne_one

private abbrev incrementArena : Arena where
  signature := degreeSignature
  Law R := ∀ {A : Type u} [CommSemiring A] {n : ℕ} (P : A[X]) (i : Fin (n + 1)),
    (aeval (increment : Jet A n) P).coeff (R.readout () n i) = P.coeff i

private theorem increment_rejected : ¬ incrementArena.{u}.Law degreeRejected := by
  intro law
  have h := (law (A := TestSemiring.{u}) (n := 1) X 1).trans
    (aeval_increment (n := 1) (X : TestSemiring.{u}[X]) 1).symm
  rw [aeval_X] at h
  exact increment_coeff_ne h

private abbrev jetArena : Arena where
  signature := degreeSignature
  Law R := ∀ {A : Type u} [CommSemiring A] {n : ℕ} (P : A[X]) (r : A) {d : Jet A n}
    (_ : d.coeff 0 = 0) (k : Fin (n + 1)),
    (aeval (algebraMap A (Jet A n) r + d) P).coeff (R.readout () n k) =
      ∑ j ∈ range (k + 1), (hasseDeriv j P).eval r * (d ^ j).coeff k

private theorem jet_rejected : ¬ jetArena.{u}.Law degreeRejected := by
  intro law
  have hd : (increment : Jet TestSemiring.{u} 1).coeff 0 = 0 := rfl
  have h := (law (A := TestSemiring.{u}) (n := 1) X 0 hd 1).trans
    (aeval_jet (n := 1) (X : TestSemiring.{u}[X]) 0 hd 1).symm
  rw [aeval_X, map_zero, zero_add] at h
  exact increment_coeff_ne h

private abbrev taylorArena : Arena where
  signature := degreeSignature
  Law R := ∀ {A : Type u} [CommSemiring A] {n : ℕ} (P : A[X]) (x : A) (k : Fin (n + 1)),
    (aeval (algebraMap A (Jet A n) x + increment) P).coeff (R.readout () n k) =
      (hasseDeriv k P).eval x

private theorem taylor_rejected : ¬ taylorArena.{u}.Law degreeRejected := by
  intro law
  have h := (law (A := TestSemiring.{u}) (n := 1) X 0 1).trans
    (aeval_add_increment (n := 1) (X : TestSemiring.{u}[X]) 0 1).symm
  rw [aeval_X, map_zero, zero_add] at h
  exact increment_coeff_ne h

private abbrev orderSignature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def orderActual : Realization orderSignature :=
  realize orderSignature (fun _ _ k => k) (fun e => nomatch e)

private def orderRejected : Realization orderSignature :=
  realize orderSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem order_dependence : ObservationalDependence orderSignature orderActual := by
  intro _
  exact ⟨(), 0, 1, zero_ne_one⟩

private abbrev chainArena : Arena where
  signature := orderSignature
  Law R := ∀ {A : Type u} [CommSemiring A] (P Q : A[X]) (k : ℕ),
    hasseDeriv (R.readout () () k) (P.comp Q) = ∑ j ∈ range (k + 1), (hasseDeriv j P).comp Q *
      ((∑ i ∈ Icc 1 k, monomial i (hasseDeriv i Q) : A[X][X]) ^ j).coeff k

private theorem chain_rejected : ¬ chainArena.{u}.Law orderRejected := by
  intro law
  have h := (law (A := TestSemiring.{u}) X X 1).trans
    (hasseDeriv_comp_eq_sum (X : TestSemiring.{u}[X]) X 1).symm
  change hasseDeriv 0 _ = _ at h
  rw [X_comp, hasseDeriv_zero', hasseDeriv_one', derivative_X] at h
  have h0 := congrArg (fun F : TestSemiring.{u}[X] => F.coeff 0) h
  simp at h0

def incrementSource : Registration incrementArena.{u} (type_of% @aeval_increment.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@aeval_increment.{u}, degreeRejected, increment_rejected⟩
  sensitivity := sensitivity incrementArena.Law degreeActual degreeRejected increment_rejected
  dependence := degree_dependence

def jetSource : Registration jetArena.{u} (type_of% @aeval_jet.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@aeval_jet.{u}, degreeRejected, jet_rejected⟩
  sensitivity := sensitivity jetArena.Law degreeActual degreeRejected jet_rejected
  dependence := degree_dependence

def taylorSource : Registration taylorArena.{u} (type_of% @aeval_add_increment.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@aeval_add_increment.{u}, degreeRejected, taylor_rejected⟩
  sensitivity := sensitivity taylorArena.Law degreeActual degreeRejected taylor_rejected
  dependence := degree_dependence

def chainSource : Registration chainArena.{u} (type_of% @hasseDeriv_comp_eq_sum.{u}) where
  actual := orderActual
  bridge := Iff.rfl
  variation := ⟨@hasseDeriv_comp_eq_sum.{u}, orderRejected, chain_rejected⟩
  sensitivity := sensitivity chainArena.Law orderActual orderRejected chain_rejected
  dependence := order_dependence

def incrementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aeval_increment.{u}) (Realization degreeSignature) Unit Unit where
  unitName := .str ``aeval_increment "audit"
  realizationName := ``incrementSource
  realizationSource := none
  generated := false
  arena := .source ⟨incrementArena⟩
  objectArena := .source ⟨incrementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source incrementArena ⟨incrementSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ _ i => i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def jetAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aeval_jet.{u}) (Realization degreeSignature) Unit Unit where
  unitName := .str ``aeval_jet "audit"
  realizationName := ``jetSource
  realizationSource := none
  generated := false
  arena := .source ⟨jetArena⟩
  objectArena := .source ⟨jetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source jetArena ⟨jetSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ _ i => i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def taylorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aeval_add_increment.{u}) (Realization degreeSignature) Unit Unit where
  unitName := .str ``aeval_add_increment "audit"
  realizationName := ``taylorSource
  realizationSource := none
  generated := false
  arena := .source ⟨taylorArena⟩
  objectArena := .source ⟨taylorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source taylorArena ⟨taylorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ _ i => i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def chainAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasseDeriv_comp_eq_sum.{u}) (Realization orderSignature) Unit Unit where
  unitName := .str ``hasseDeriv_comp_eq_sum "audit"
  realizationName := ``chainSource
  realizationSource := none
  generated := false
  arena := .source ⟨chainArena⟩
  objectArena := .source ⟨chainArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chainArena ⟨chainSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orderSignature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
