import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity

open Convexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCuts
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity

abbrev Law := StdSimplex ℝ (Fin 4)
abbrev JointTable := Matrix (Fin 4) (Fin 4) ℝ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Law (fun _ => Fin 4) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ P i => max 0 (2 * P.weights i - 3/2)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ (P : Law) (i : Fin 4), (∀ j, P.weights j ≤ P.weights i) →
    let negativity (Q : Law) :=
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun k => Q.weights k) - 1/2)
    let optimum := readout.readout () P i
    (∀ (Q : Law) (M : JointTable), IsCoupling P.weights Q.weights M →
      optimum ≤ negativity Q) ∧
    ∃ (Q : Law) (M : JointTable), IsCoupling P.weights Q.weights M ∧
      negativity Q = optimum

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let P : Law := StdSimplex.single 0
  have hmax : ∀ j, P.weights j ≤ P.weights 0 := by
    intro j
    fin_cases j <;> norm_num [P, StdSimplex.single, Finsupp.single_apply]
  obtain ⟨Q, _, _, hneg⟩ := (h P 0 hmax).2
  change max 0 (Finset.univ.sup' Finset.univ_nonempty (fun k => Q.weights k) - 1/2) = -1 at hneg
  have h := le_max_left (0 : ℝ)
    (Finset.univ.sup' Finset.univ_nonempty (fun k => Q.weights k) - 1/2)
  rw [hneg] at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let P : Law := StdSimplex.single 0
  refine ⟨P, 0, 1, ?_⟩
  change max 0 (2 * P.weights 0 - 3/2) ≠ max 0 (2 * P.weights 1 - 3/2)
  norm_num [P, StdSimplex.single, Finsupp.single_apply]

def source : Registration arena (type_of% @minimum_bell_weight_negativity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimum_bell_weight_negativity, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimum_bell_weight_negativity) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P i =>
    max 0 (2 * P.weights i - 3/2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingNegativity
