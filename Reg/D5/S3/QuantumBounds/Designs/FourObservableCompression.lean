import D5.S3.QuantumBounds.Designs.FourObservableCompression
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuantumBounds.Designs.FourObservableCompression

namespace Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression

noncomputable section

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℝ) (fun _ => Set ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ X Y => X = Y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (a b : ℝ)
    (_leading : 4 ≤ Module.finrank ℝ E → LeadingPlanes T a b),
    R.readout () () (Set.range (fun Q : Frame E => (compression T Q).det))
      (if Module.finrank ℝ E < 4 then ∅
        else if Module.finrank ℝ E = 4 then {a ^ 2 * b ^ 2}
        else Set.Icc 0 (a ^ 2 * b ^ 2))

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  let E := EuclideanSpace ℝ (ULift.{u} (Fin 0))
  have hd : Module.finrank ℝ E = 0 := by
    simp [E, finrank_euclideanSpace]
  exact h (E := E) 0 0 0 (fun hdim => by omega)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ∅, Set.univ, ?_⟩
  intro h
  have heq : (Set.univ : Set ℝ) = ∅ :=
    Eq.mp (congrFun h ∅) (rfl : (∅ : Set ℝ) = ∅)
  have hmem : (0 : ℝ) ∈ (Set.univ : Set ℝ) := Set.mem_univ _
  rw [heq] at hmem
  exact hmem

def source : Registration arena.{u} (type_of% @sharp_compression_range.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_compression_range.{u}, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law
    actual rejected rejected_fails
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_compression_range.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuantumBounds.Designs.FourObservableCompression.sharp_compression_range.audit
  realizationName := `Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X Y => X = Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.FourObservableCompression
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end

end Reg.D5.S3.QuantumBounds.Designs.FourObservableCompression
