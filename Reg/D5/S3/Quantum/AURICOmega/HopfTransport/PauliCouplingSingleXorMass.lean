import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
  (HasMarginals xorWeight)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass
  (sharp_single_xor_mass)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass

private abbrev Marginals := (Fin 4 → ℝ) × (Fin 4 → ℝ)

abbrev capSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Fin 4) (fun _ => Marginals) (fun _ => ℝ)

def capActual : Realization capSignature :=
  realize capSignature (fun _ t laws => ∑ i, min (laws.1 i) (laws.2 (i ^^^ t)))
    (fun e => nomatch e)

def capRejected : Realization capSignature :=
  realize capSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev capArena : Arena where
  signature := capSignature
  Law model := ∀ (t : Fin 4) (laws : Marginals)
      (_ : ∀ i, 0 ≤ laws.1 i) (_ : ∀ i, 0 ≤ laws.2 i)
      (_ : (∑ i, laws.1 i) = ∑ i, laws.2 i),
    let cap := model.readout () t laws
    IsGreatest {z | ∃ m, HasMarginals laws.1 laws.2 m ∧ xorWeight m t = z} cap

private def point (a : Fin 4) : Fin 4 → ℝ := fun i => if i = a then 1 else 0

private theorem point_nonneg (a i : Fin 4) : 0 ≤ point a i := by
  unfold point
  split <;> norm_num

private theorem xor_zero : ∀ i : Fin 4, i ^^^ (0 : Fin 4) = i := by decide

private theorem same_point_cap : capActual.readout () 0 (point 0, point 0) = 1 := by
  change (∑ i, min (point 0 i) (point 0 (i ^^^ (0 : Fin 4)))) = 1
  simp [xor_zero, point]

private theorem distinct_points_cap : capActual.readout () 0 (point 0, point 1) = 0 := by
  change (∑ i, min (point 0 i) (point 1 (i ^^^ (0 : Fin 4)))) = 0
  norm_num [xor_zero, point, Fin.sum_univ_four]

private theorem capRejectedLaw : ¬ capArena.Law capRejected := by
  intro h
  have hgood := sharp_single_xor_mass 0 (point 0, point 0) (point_nonneg 0) (point_nonneg 0) rfl
  change IsGreatest {z | ∃ m, HasMarginals (point 0) (point 0) m ∧ xorWeight m 0 = z}
    (capActual.readout () 0 (point 0, point 0)) at hgood
  rw [same_point_cap] at hgood
  have hbad := h 0 (point 0, point 0) (point_nonneg 0) (point_nonneg 0) rfl
  have hwrong : (1 : ℝ) ≤ 0 := hbad.2 hgood.1
  norm_num at hwrong

private theorem capDependence : ObservationalDependence capSignature capActual := by
  intro role
  refine ⟨0, (point 0, point 0), (point 0, point 1), ?_⟩
  change capActual.readout () 0 (point 0, point 0) ≠ capActual.readout () 0 (point 0, point 1)
  rw [same_point_cap, distinct_points_cap]
  norm_num

def capSource : Registration capArena (type_of% @sharp_single_xor_mass) where
  actual := capActual
  bridge := Iff.rfl
  variation := ⟨@sharp_single_xor_mass, capRejected, capRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity capArena.Law
    capActual capRejected capRejectedLaw
  dependence := capDependence

def capRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_single_xor_mass) (Realization capSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass.capUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass.capSource
  realizationSource := none
  generated := false
  arena := .source ⟨capArena⟩
  objectArena := .source ⟨capArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source capArena ⟨capSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize capSignature
    (fun _ t laws => ∑ i, min (laws.1 i) (laws.2 (i ^^^ t))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSingleXorMass
