import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff
import Reg.Support.DependentFamily

/-! Source-bound audit of the iteration-dependent clipping factor. -/

namespace Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff
open _root_.D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand
open Polynomial Polynomial.Chebyshev

set_option autoImplicit false

noncomputable section

private abbrev clippingSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization clippingSignature :=
  realize clippingSignature (fun _ _ N => clippingFactor N) (fun e => nomatch e)

private def zeroFactor : Realization clippingSignature :=
  realize clippingSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem clippingFactor_one : clippingFactor 1 = (1 : ℝ) / 2 := by
  simp [clippingFactor]

private theorem dependence : ObservationalDependence clippingSignature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change clippingFactor 0 ≠ clippingFactor 1
  rw [clippingFactor_one]
  norm_num [clippingFactor, Real.cos_pi]

abbrev clippingArena : Arena where
  signature := clippingSignature
  Law R := ∀ (N : ℕ), 1 ≤ N → ∀ {a b : ℝ}, 0 < a → a < 1 → 0 ≤ b → b ≤ a →
    let d : ℕ := 2 * N + 1
    let q := (1 - ((T ℝ (d : ℤ)).eval a⁻¹)⁻¹) / 2
    let cutoff := a * R.readout () () N
    let w := optimalWeights N a
    let band := Set.Icc (-b) a
    IsLottery w ∧
    (∀ x ∈ band, q ≤ success w (Real.arccos x / 2)) ∧
    success w (Real.arccos a / 2) = q ∧
    (cutoff ≤ b → ∀ u, IsLottery u →
      ((∀ x ∈ band, q ≤ success u (Real.arccos x / 2)) ↔ u = w)) ∧
    (b < cutoff → ∃ u : Fin (N + 1) → ℝ, IsLottery u ∧
      ∃ r > q, ∀ x ∈ band, r ≤ success u (Real.arccos x / 2))

private theorem zeroFactor_fails : ¬ clippingArena.Law zeroFactor := by
  intro h
  have hf := clipping_threshold 1 (by decide) (a := 3 / 5) (b := 0)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hz := h 1 (by decide) (a := 3 / 5) (b := 0)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨u, hu, r, hr, hband⟩ := hf.2.2.2.2 (by rw [clippingFactor_one]; norm_num)
  have he := (hz.2.2.2.1 (by simp [zeroFactor, realize]) u hu).mp
    (fun x hx => hr.le.trans (hband x hx))
  subst u
  have hendpoint := hband (3 / 5) ⟨by norm_num, le_rfl⟩
  rw [hf.2.2.1] at hendpoint
  exact (not_le_of_gt hr) hendpoint

def clippingEvidence : Registration clippingArena (type_of% clipping_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨clipping_threshold, zeroFactor, zeroFactor_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroFactor, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, zeroFactor_fails⟩
    · intro e
      exact nomatch e
  dependence := dependence

def clippingRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@clipping_threshold) (Realization clippingSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff.clipping_threshold.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff.clippingEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨clippingArena⟩
  objectArena := .source ⟨clippingArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source clippingArena ⟨clippingEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize clippingSignature (fun _ _ N => clippingFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff
