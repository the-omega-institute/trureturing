import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers

namespace Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers

open _root_.D5.S3.Geometry.Orthogonality.RationalHalfFidelity
open _root_.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Matrix

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ProbeState) (fun _ => ℚ × ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ => probe) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := PowersLaw (R.readout () ())

/-- The erased pair accepts every input of the identity in odd dimension. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have htest : ∀ x : Fin 3 → ℚ, HalfAt (fun v => erased.readout () () ⟨3, 1, v⟩) x := by
    intro x
    change 2 * (0 : ℚ)^2 = (x ⬝ᵥ x) * 0
    simp
  have heven := (h.2 3 (by decide)).mp ⟨1, isUnit_one, htest⟩
  exact (by decide : ¬ Even 3) heven

/-- The identity probes distinguish a zero input from the unit input. -/
private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ⟨1, 1, 0⟩, ⟨1, 1, fun _ => 1⟩, ?_⟩
  intro h
  have hp := congrArg Prod.fst h
  change (quadraticProbe (1 : Matrix (Fin 1) (Fin 1) ℚ) 0).1 =
    (quadraticProbe (1 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 1)).1 at hp
  norm_num [quadraticProbe, dotProduct, Fin.sum_univ_one] at hp

def family : Registration arena (type_of% @realization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨realization, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realization) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers.realization.audit
  realizationName := `Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => probe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers
