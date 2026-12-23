import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation

set_option autoImplicit false
noncomputable section

open Finset
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation

abbrev Weights := Fin 4 → ℝ
abbrev FiberCoordinates := Sigma (fun _ : Weights => Sigma (fun _ : Weights => Weights))

abbrev fiberSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature FiberCoordinates (fun _ => ℝ) (fun _ => JointTable)

def fiberActual : Realization fiberSignature :=
  realize fiberSignature (fun _ c t => circulationTable c.1 c.2.1 c.2.2 t) (fun e => nomatch e)

def fiberRejected : Realization fiberSignature :=
  realize fiberSignature (fun _ _ _ _ _ => 1) (fun e => nomatch e)

abbrev fiberArena : Arena where
  signature := fiberSignature
  Law readout := ∀ (p r q : Weights) (m : JointTable)
    (_ : p 3 = 0) (_ : r 3 = 0)
    (_ : ∑ i, p i = ∑ i, q i) (_ : ∑ i, r i = ∑ i, q i),
    (HasMarginals p r m ∧ ∀ k, xorWeight m k = q k) ↔
      q 1 + q 2 ≤ p 0 + r 0 ∧ q 1 + q 3 ≤ p 1 + r 1 ∧
      q 2 + q 3 ≤ p 2 + r 2 ∧
      ∃ t, lower p r q ≤ t ∧ t ≤ upper p r q ∧ m = readout.readout () ⟨p, r, q⟩ t

private theorem fiber_rejected_law : ¬ fiberArena.Law fiberRejected := by
  intro h
  let z : Weights := fun _ => 0
  let m := circulationTable z z z 0
  have hm := (circulation_fiber_iff z z z m rfl rfl rfl rfl).2
    ⟨by simp [z], by simp [z], by simp [z], 0, by simp [lower, z], by simp [upper, z], rfl⟩
  obtain ⟨_, _, _, t, _, _, htable⟩ := (h z z z m rfl rfl rfl rfl).1 hm
  have hcell := congrFun (congrFun htable 0) 0
  norm_num [m, z, circulationTable, fiberRejected, realize] at hcell

private theorem fiber_dependence : ObservationalDependence fiberSignature fiberActual := by
  intro role
  let z : Weights := fun _ => 0
  refine ⟨⟨z, z, z⟩, 0, 1, ?_⟩
  intro h
  have hcell := congrFun (congrFun h 2) 0
  change circulationTable z z z 0 2 0 = circulationTable z z z 1 2 0 at hcell
  norm_num [circulationTable, z] at hcell

def fiberSource : Registration fiberArena (type_of% @circulation_fiber_iff) where
  actual := fiberActual
  bridge := Iff.rfl
  variation := ⟨@circulation_fiber_iff, fiberRejected, fiber_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity fiberArena.Law fiberActual
    fiberRejected fiber_rejected_law
  dependence := fiber_dependence

def fiberRegistration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circulation_fiber_iff) (Realization fiberSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation.fiberUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation.fiberSource
  realizationSource := none
  generated := false
  arena := .source ⟨fiberArena⟩
  objectArena := .source ⟨fiberArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fiberArena ⟨fiberSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fiberSignature (fun _ c t => circulationTable c.1 c.2.1 c.2.2 t)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


abbrev diameterSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Weights, Weights)
    (fun _ => Weights) (fun _ => ℝ)

def diameterActual : Realization diameterSignature :=
  realize diameterSignature (fun _ pr q =>
    3 / 2 * (upper pr.1 pr.2 q - lower pr.1 pr.2 q)) (fun e => nomatch e)

def diameterRejected : Realization diameterSignature :=
  realize diameterSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev diameterArena : Arena where
  signature := diameterSignature
  Law model := ∀ (p r q : Weights) (_ : p 3 = 0) (_ : r 3 = 0)
    (_ : ∑ i, p i = ∑ i, q i) (_ : ∑ i, r i = ∑ i, q i)
    (_ : q 1 + q 2 ≤ p 0 + r 0) (_ : q 1 + q 3 ≤ p 1 + r 1)
    (_ : q 2 + q 3 ≤ p 2 + r 2) (_ : lower p r q ≤ upper p r q),
    let fiber := {m : JointTable | HasMarginals p r m ∧ ∀ k, xorWeight m k = q k}
    let distance := fun (m n : JointTable) =>
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2) (fun ij => n ij.1 ij.2)
    let diameter := model.readout () ⟨p, r⟩ q
    (∀ m ∈ fiber, ∀ n ∈ fiber, distance m n ≤ diameter) ∧
      ∃ m ∈ fiber, ∃ n ∈ fiber, distance m n = diameter

private theorem diameterRejectedLaw : ¬ diameterArena.Law diameterRejected := by
  intro h
  have hresult := h 0 0 0 rfl rfl rfl rfl
    (by simp) (by simp) (by simp) (by simp [lower, upper])
  obtain ⟨m, _, n, _, hmn⟩ := hresult.2
  change totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
    (fun ij => n ij.1 ij.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
    (fun ij => n ij.1 ij.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem diameterDependence : ObservationalDependence diameterSignature diameterActual := by
  intro role
  let p : Weights := ![1, 1, 1, 0]
  let q₀ : Weights := ![3, 0, 0, 0]
  let q₁ : Weights := ![0, 1, 1, 1]
  refine ⟨⟨p, p⟩, q₀, q₁, ?_⟩
  change 3 / 2 * (upper p p q₀ - lower p p q₀) ≠ 3 / 2 * (upper p p q₁ - lower p p q₁)
  norm_num [p, q₀, q₁, lower, upper]

def diameterSource : Registration diameterArena (type_of% @circulation_diameter) where
  actual := diameterActual
  bridge := Iff.rfl
  variation := ⟨@circulation_diameter, diameterRejected, diameterRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity diameterArena.Law
    diameterActual diameterRejected diameterRejectedLaw
  dependence := diameterDependence

def diameterRegistration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circulation_diameter) (Realization diameterSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation.diameterUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation.diameterSource
  realizationSource := none
  generated := false
  arena := .source ⟨diameterArena⟩
  objectArena := .source ⟨diameterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source diameterArena ⟨diameterSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize diameterSignature (fun _ pr q =>
    3 / 2 * (upper pr.1 pr.2 q - lower pr.1 pr.2 q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation
