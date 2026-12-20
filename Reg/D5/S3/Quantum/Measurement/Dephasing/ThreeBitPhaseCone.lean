import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone
import Mathlib.Tactic.NormNum

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone

open _root_.D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

/-- The phase weight of mask 111 as the seventh decay rate varies. -/
def actual : Realization signature :=
  realize signature (fun _ p t =>
    (p.1 + p.2.1 + p.2.2.2.1 + t - p.2.2.1 - p.2.2.2.2.1 - p.2.2.2.2.2) / 4)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c d e f t u v w x y z k : ℝ),
    ((0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ k) ∧
      a = u + w + y + k ∧ b = v + w + z + k ∧ c = u + v + y + z ∧
      d = x + y + z + k ∧ e = u + w + x + z ∧ f = v + w + x + y ∧
      t = u + v + x + k) ↔
    ((b + d + f - a - c - e ≤ t ∧ a + d + e - b - c - f ≤ t ∧
      a + b + c - d - e - f ≤ t ∧ c + e + f - a - b - d ≤ t ∧
      t ≤ a + b + e + f - c - d ∧ t ≤ a + c + d + f - b - e ∧
      t ≤ b + c + d + e - a - f) ∧
      u = (a + c + e + t - b - d - f) / 4 ∧
      v = (b + c + f + t - a - d - e) / 4 ∧
      w = (a + b + e + f - c - d - t) / 4 ∧
      x = (d + e + f + t - a - b - c) / 4 ∧
      y = (a + c + d + f - b - e - t) / 4 ∧
      z = (b + c + d + e - a - f - t) / 4 ∧
      k = R.readout () ⟨a, b, c, d, e, f⟩ t)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs := (h 0 0 0 0 0 0 0 0 0 0 0 0 0 0).mp (by norm_num)
  exact (zero_ne_one : (0 : ℝ) ≠ 1) hs.2.2.2.2.2.2.2

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 1, 1, 1, 1⟩, 0, 2, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @phase_spectrum_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨phase_spectrum_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@phase_spectrum_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone.phase_spectrum_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t =>
    (p.1 + p.2.1 + p.2.2.2.1 + t - p.2.2.1 - p.2.2.2.2.1 - p.2.2.2.2.2) / 4)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
                "body", "body", "body", "body", "body", "body", "body",
                "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Completion

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

/-- Upper endpoint for the last rate, with the sixth rate free. -/
def actual : Realization signature :=
  realize signature (fun _ p f =>
    min (p.1 + p.2.1 + p.2.2.2.2 + f - p.2.2.1 - p.2.2.2.1)
      (min (p.1 + p.2.2.1 + p.2.2.2.1 + f - p.2.1 - p.2.2.2.2)
        (p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 - p.1 - f)))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c d e f t : ℝ),
    (∃ u v w x y z k : ℝ,
      (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ k) ∧
      a = u + w + y + k ∧ b = v + w + z + k ∧ c = u + v + y + z ∧
      d = x + y + z + k ∧ e = u + w + x + z ∧ f = v + w + x + y ∧
      t = u + v + x + k) ↔
    max (max (b + d + f - a - c - e) (a + d + e - b - c - f))
      (max (a + b + c - d - e - f) (c + e + f - a - b - d)) ≤ t ∧
    t ≤ R.readout () ⟨a, b, c, d, e⟩ f

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs := (h 0 0 0 0 0 0 0).mp ⟨0, 0, 0, 0, 0, 0, 0, by norm_num⟩
  have hu : (0 : ℝ) ≤ -1 := hs.2
  norm_num at hu

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 1, 1, 1⟩, 1, 2, ?_⟩
  norm_num [actual, realize, min_def]

def family : Registration arena (type_of% @phase_completion_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨phase_completion_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@phase_completion_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone.phase_completion_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone.Completion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f =>
    min (p.1 + p.2.1 + p.2.2.2.2 + f - p.2.2.1 - p.2.2.2.1)
      (min (p.1 + p.2.2.1 + p.2.2.2.1 + f - p.2.1 - p.2.2.2.2)
        (p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 - p.1 - f)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Completion

end
end Reg.D5.S3.Quantum.Measurement.Dephasing.ThreeBitPhaseCone
