import D5.S3.Geometry.ProbabilityTransport.AlternatingResidualBands
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The first endpoint participates in the uniform test across the alternating bands. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.AlternatingResidualBands

open _root_.CostTransport.AlternatingResidualBands
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter

noncomputable section

private abbrev ToleranceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a)

private def rejected : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := ToleranceSignature
  Law O := ∀
      (Q : Measure ℝ) (g : ℝ → ℝ) (_hg : Integrable g Q)
      (n : ℕ) (k : ℕ → ℝ) (_hmono : Monotone k) (_hc : 0 < k 0)
      (_hQ : ∀ᵐ w ∂Q, k 0 ≤ w) (pos : ℕ → Prop)
      (_hflip : ∀ i < n, pos (i+1) ↔ ¬ pos i)
      (_hband : ∀ i < n, ∀ᵐ w ∂Q, w ∈ Ioo (k i) (k (i+1)) →
        (pos i → 0 ≤ g w) ∧ (¬ pos i → g w ≤ 0))
      (_hfinal : ∀ᵐ w ∂Q, k n < w → (pos n → 0 ≤ g w) ∧ (¬ pos n → g w ≤ 0)),
      ∃ q : Fin n → ℝ, (∀ i : Fin n,
        q i ∈ Icc (k i) (k (i+1)) ∧
          (pos i → IsMinOn (correction Q g) (Icc (k i) (k (i+1))) (q i)) ∧
          (¬ pos i → IsMaxOn (correction Q g) (Icc (k i) (k (i+1))) (q i))) ∧
        ∀ ε ≥ 0, (∀ t ≥ k 0, |correction Q g t| ≤ ε) ↔
          |correction Q g (k 0)| ≤ O.readout () () ε ∧ ∀ i : Fin n,
            (pos i → -correction Q g (q i) ≤ ε) ∧ (¬ pos i → correction Q g (q i) ≤ ε)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := 0
  let g : ℝ → ℝ := fun _ => 0
  let k : ℕ → ℝ := fun _ => 1
  obtain ⟨_, _, htest⟩ := law Q g (by simp [g]) 0 k (by intro _ _ _; rfl)
    zero_lt_one (by simp [Q]) (fun _ => True) (by simp) (by simp) (by simp [Q])
  have hneg := ((htest 0 le_rfl).mp (fun _ _ => by simp [Q, correction])).1
  change |correction Q g (k 0)| ≤ -1 at hneg
  norm_num [Q, correction] at hneg

def family : Registration arena (type_of% @alternating_bands_uniform_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@alternating_bands_uniform_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@alternating_bands_uniform_iff) (Realization ToleranceSignature) Unit Unit where
  unitName := `CostTransport.AlternatingResidualBands.alternating_bands_uniform_iff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.AlternatingResidualBands.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.AlternatingResidualBands
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "body",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.AlternatingResidualBands
