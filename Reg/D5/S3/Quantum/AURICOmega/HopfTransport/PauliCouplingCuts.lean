import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts

/-! The attainable cut bound depends on which Pauli label defines the cut. -/

open Convexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts

abbrev Law := StdSimplex ℝ (Fin 4)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Law (fun _ => Fin 4) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ P k =>
    2 * min (P.weights 0+P.weights k) (1-P.weights 0-P.weights k)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ P Q : Law,
    (∃ m, IsCoupling P.weights Q.weights m) ↔
    ∀ k : Fin 4, k ≠ 0 → 1-Q.weights 0-Q.weights k ≤ readout.readout () P k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let e : Law := StdSimplex.single 0
  have attainable : ∃ m, IsCoupling e.weights e.weights m :=
    (exists_coupling_iff e e).2 (by
      intro k hk
      norm_num [e, StdSimplex.single, Finsupp.single_apply, hk.symm, hk])
  have impossible := ((h e e).1 attainable) 1 (by decide)
  norm_num [e, StdSimplex.single, Finsupp.single_apply, rejected, realize] at impossible

private def halfLaw : Law where
  weights := Finsupp.single 0 (1/2) + Finsupp.single 1 (1/2)
  nonneg := by
    intro i
    fin_cases i <;> norm_num [Finsupp.add_apply, Finsupp.single_apply]
  total := by
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    norm_num [Fin.sum_univ_four, Finsupp.add_apply, Finsupp.single_apply]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨halfLaw, 1, 2, ?_⟩
  change 2 * min (halfLaw.weights 0+halfLaw.weights 1) (1-halfLaw.weights 0-halfLaw.weights 1) ≠
    2 * min (halfLaw.weights 0+halfLaw.weights 2) (1-halfLaw.weights 0-halfLaw.weights 2)
  norm_num [halfLaw, Finsupp.add_apply, Finsupp.single_apply]

def source : Registration arena (type_of% @exists_coupling_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_coupling_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_coupling_iff) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P k =>
    2 * min (P.weights 0+P.weights k) (1-P.weights 0-P.weights k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts
