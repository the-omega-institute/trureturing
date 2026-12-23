import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH

/-! The minimum squared spin CHSH score depends on the two prescribed marginals. -/

open Convexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH

abbrev Law := StdSimplex ℝ (Fin 4)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Law (fun _ => Law) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ P R => pairScore (Magnitudes P R)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ P R : Law,
    let optimum := readout.readout () P R
    (∀ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧
        ∀ k, xorWeight m k = Q.weights k) →
      optimum ≤ pairScore (characterExpectation Q.weights)) ∧
    ∃ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧
        ∀ k, xorWeight m k = Q.weights k) ∧
      pairScore (characterExpectation Q.weights) = optimum ∧
      ∀ k : Fin 3, |characterExpectation Q.weights k| = Magnitudes P R k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let dirac : Law := StdSimplex.single 0
  obtain ⟨Q, _, hQ, _⟩ := (h dirac dirac).2
  change pairScore (characterExpectation Q.weights) = -1 at hQ
  have hscore : 0 ≤ pairScore (characterExpectation Q.weights) := by
    unfold pairScore
    exact mul_nonneg (by norm_num)
      ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (le_max_left _ _))
  linarith

private def uniform : Law where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1/4)
  nonneg := by
    intro i
    change 0 ≤ (1/4 : ℝ)
    norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    change (∑ _ : Fin 4, (1/4 : ℝ)) = 1
    norm_num [Fin.sum_univ_four]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let dirac : Law := StdSimplex.single 0
  refine ⟨dirac, dirac, uniform, ?_⟩
  have hdirac (k : Fin 3) : characterExpectation dirac.weights k = 1 := by
    norm_num [characterExpectation, dirac, StdSimplex.single, Finsupp.single_apply,
      (Fin.succ_ne_zero k).symm]
  have huniform (k : Fin 3) : characterExpectation uniform.weights k = 0 := by
    change 2 * ((1/4 : ℝ) + 1/4) - 1 = 0
    norm_num
  have hpure (k : Fin 3) : Magnitudes dirac dirac k = 1 := by
    norm_num [Magnitudes, hdirac]
  have hmixed (k : Fin 3) : Magnitudes dirac uniform k = 0 := by
    norm_num [Magnitudes, hdirac, huniform]
  change pairScore (Magnitudes dirac dirac) ≠ pairScore (Magnitudes dirac uniform)
  norm_num [pairScore, hpure, hmixed]

def source : Registration arena (type_of% @optimal_spin_chsh_squared) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_spin_chsh_squared, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_spin_chsh_squared) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P R => pairScore (Magnitudes P R)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH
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

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH
