import D5.S3.QuantumContext.OverlapWeightNormalisation
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.QuantumContext.OverlapWeightNormalisation

open _root_.D5.S3.QuantumContext.OverlapWeightNormalisation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ t => t) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

/-- The observation is the argument multiplied by the slope in the affine formula that
characterises normalised weights. -/
private abbrev weightArena : Arena where
  signature := signature
  Law R := ∀ G : ℝ → ℝ,
    (∀ n : ℕ, (∀ t ∈ Set.Icc (0 : ℝ) 1, G t = G 0 + (1 - n * G 0) * t) →
      IsNormalised n G ∧
      (2 ≤ n → ((∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G t) ↔
        0 ≤ G 0 ∧ G 0 ≤ 1 / ((n : ℝ) - 1)))) ∧
    (OneSidedBoundedSomewhere G →
      (∀ n : ℕ, 3 ≤ n →
        (IsNormalised n G ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          G t = G 0 + (1 - n * G 0) * R.readout () () t)) ∧
      (∀ n m : ℕ, 1 ≤ n → n < m → 3 ≤ m → IsNormalised n G → IsNormalised m G →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = t))

/-- With the argument replaced by zero the formula would force the weight `G(t) = t`, which
is normalised, to be constant. -/
private theorem weight_rejected : ¬ weightArena.Law zero := by
  intro h
  have hn : IsNormalised 3 (fun t : ℝ => t) := fun _ _ hsum => hsum
  have h1 := (((h fun t => t).2 ⟨0, 1, 0, le_rfl, one_pos, le_rfl,
    Or.inl fun _ ht => ht.1.le⟩).1 3 le_rfl).1 hn 1 ⟨zero_le_one, le_rfl⟩
  change (1 : ℝ) = 0 + (1 - ((3 : ℕ) : ℝ) * 0) * 0 at h1
  norm_num at h1

def weightFamily : Registration weightArena
    (type_of% @normalised_overlap_weight_affine) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalised_overlap_weight_affine, zero, weight_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ weight_rejected
  dependence := depends

def weightRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalised_overlap_weight_affine) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuantumContext.OverlapWeightNormalisation.normalised_overlap_weight_affine.__information_unit
  realizationName := `Reg.D5.S3.QuantumContext.OverlapWeightNormalisation.weightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨weightArena⟩
  objectArena := .source ⟨weightArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightArena ⟨weightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumContext.OverlapWeightNormalisation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "body", "body", "arg",
        "body", "body", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuantumContext.OverlapWeightNormalisation
