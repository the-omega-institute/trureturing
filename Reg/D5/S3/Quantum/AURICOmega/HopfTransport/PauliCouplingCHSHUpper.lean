import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper

/-! The maximum squared spin CHSH score depends on the two prescribed marginals. -/

open Convexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH.CharacterClip
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper

abbrev Law := StdSimplex ℝ (Fin 4)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Law (fun _ => Law) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ P R => highestSpinChshSquared P R) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ P R : Law,
    let optimum := readout.readout () P R
    (∀ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧
        ∀ k, xorWeight m k = Q.weights k) →
      pairScore (characterExpectation Q.weights) ≤ optimum) ∧
    ∃ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧
        ∀ k, xorWeight m k = Q.weights k) ∧
      pairScore (characterExpectation Q.weights) = optimum

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let dirac : Law := StdSimplex.single 0
  obtain ⟨Q, _, hQ⟩ := (h dirac dirac).2
  change pairScore (characterExpectation Q.weights) = -1 at hQ
  have hscore : 0 ≤ pairScore (characterExpectation Q.weights) := by
    unfold pairScore
    exact mul_nonneg (by norm_num)
      ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (le_max_left _ _))
  linarith

private theorem zeroTet : EvenTet 0 0 0 := by
  norm_num [EvenTet]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let dirac : Law := StdSimplex.single 0
  let uniform : Law := inverseLaw zeroTet
  refine ⟨dirac, dirac, uniform, ?_⟩
  have hdirac (k : Fin 3) : characterExpectation dirac.weights k = 1 := by
    norm_num [characterExpectation, dirac, StdSimplex.single, Finsupp.single_apply,
      (Fin.succ_ne_zero k).symm]
  have huniform (k : Fin 3) : characterExpectation uniform.weights k = 0 := by
    refine (inverse_expectations zeroTet k).trans ?_
    fin_cases k <;> rfl
  have fixedLeft (R Q : Law) (htable : ∃ m, HasMarginals dirac.weights R.weights m ∧
      ∀ k, xorWeight m k = Q.weights k) (k : Fin 3) :
      characterExpectation Q.weights k = characterExpectation R.weights k := by
    have hs : 1 - dirac.weights 0 - dirac.weights k.succ = 0 := by
      norm_num [dirac, StdSimplex.single, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
    have hc := (exists_coupling_iff_cuts dirac R Q).mp htable k.succ (Fin.succ_ne_zero _)
    dsimp at hc
    rw [hs] at hc
    simp only [zero_sub, abs_neg, zero_add, sub_zero] at hc
    have hlo := hc.1
    have hhi := (le_min_iff.mp hc.2).1
    unfold characterExpectation
    linarith [le_abs_self (1 - R.weights 0 - R.weights k.succ)]
  have hpure : highestSpinChshSquared dirac dirac = 8 := by
    obtain ⟨Q, htable, hscore⟩ := (maximal_spin_chsh_squared dirac dirac).2
    have hQ (k : Fin 3) : characterExpectation Q.weights k = 1 := by
      exact (fixedLeft dirac Q htable k).trans (hdirac k)
    rw [← hscore]
    norm_num [pairScore, hQ]
  have hmixed : highestSpinChshSquared dirac uniform = 0 := by
    obtain ⟨Q, htable, hscore⟩ := (maximal_spin_chsh_squared dirac uniform).2
    have hQ (k : Fin 3) : characterExpectation Q.weights k = 0 := by
      exact (fixedLeft uniform Q htable k).trans (huniform k)
    rw [← hscore]
    norm_num [pairScore, hQ]
  change highestSpinChshSquared dirac dirac ≠ highestSpinChshSquared dirac uniform
  norm_num [hpure, hmixed]

def source : Registration arena (type_of% @maximal_spin_chsh_squared) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maximal_spin_chsh_squared, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maximal_spin_chsh_squared) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P R => highestSpinChshSquared P R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper
