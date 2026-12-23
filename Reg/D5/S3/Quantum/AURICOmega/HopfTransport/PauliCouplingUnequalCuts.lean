import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts

/-! The XOR-cut mass varies with the label defining the cut. -/

open Convexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts

abbrev Law := StdSimplex ℝ (Fin 4)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Law (fun _ => Fin 4) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ Q k => 1 - Q.weights 0 - Q.weights k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ P R Q : Law,
    (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) ↔
      ∀ k : Fin 4, k ≠ 0 →
        let s := 1 - P.weights 0 - P.weights k
        let t := 1 - R.weights 0 - R.weights k
        let u := readout.readout () Q k
        |s - t| ≤ u ∧ u ≤ min (s + t) (2 - s - t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let e : Law := StdSimplex.single 0
  let m : JointTable := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  have hm : HasMarginals e.weights e.weights m := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      change 0 ≤ (if i = 0 ∧ j = 0 then 1 else 0 : ℝ)
      split <;> norm_num
    · intro i
      fin_cases i <;> norm_num [m, e, StdSimplex.single, Finsupp.single_apply, Fin.sum_univ_four]
    · intro j
      fin_cases j <;> norm_num [m, e, StdSimplex.single, Finsupp.single_apply, Fin.sum_univ_four]
  have hxor : ∀ k, xorWeight m k = e.weights k := by
    intro k
    fin_cases k <;> norm_num [xorWeight, m, e, StdSimplex.single, Finsupp.single_apply,
      Fin.sum_univ_four]
    decide
  have impossible := ((h e e e).1 ⟨m, hm, hxor⟩) 1 (by decide)
  norm_num [rejected, realize] at impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let Q : Law := StdSimplex.single 1
  refine ⟨Q, 1, 2, ?_⟩
  change (1 : ℝ) - Q.weights 0 - Q.weights 1 ≠ 1 - Q.weights 0 - Q.weights 2
  norm_num [Q, StdSimplex.single, Finsupp.single_apply]

def source : Registration arena (type_of% @exists_coupling_iff_cuts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_coupling_iff_cuts, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_coupling_iff_cuts) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ Q k => 1 - Q.weights 0 - Q.weights k)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts
