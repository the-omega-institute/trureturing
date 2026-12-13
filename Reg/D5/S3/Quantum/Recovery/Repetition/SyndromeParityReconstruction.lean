import Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
import D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction

/-! Source-bound readout for exact reconstruction from measured parity. -/

namespace Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction

open scoped BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
open _root_.Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
  (readoutSignature oneRoleSensitivity)

set_option autoImplicit false

noncomputable section

private abbrev sineSignature := readoutSignature Unit (fun _ => ℝ) (fun _ => ℝ)

private def sineActual : Realization sineSignature :=
  realize sineSignature (fun _ _ x => Real.sin x) (fun e => nomatch e)

private def sineRejected : Realization sineSignature :=
  realize sineSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev reconstructIffArena : Arena where
  signature := sineSignature
  Law R := ∀ {m : ℕ} (_h : Even (m + 1)) (_hn : 4 ≤ m + 1)
    (θ : Fin (m + 1) → ℝ),
    CanReconstruct θ ↔ (∏ j, R.readout () () (θ j)) = 0 ∨
      ∀ i j, i ≠ j → Real.cos (θ i) * Real.cos (θ j) = 0

private theorem sineRejected_law : ¬ reconstructIffArena.Law sineRejected := by
  intro law
  have h : Even (3 + 1) := by decide
  have hn : 4 ≤ 3 + 1 := by decide
  let θ : Fin (3 + 1) → ℝ := fun _ => 0
  have hR : CanReconstruct θ := (reconstruct_iff h hn θ).mpr <| Or.inl <| by
    simp [θ]
  rcases (law h hn θ).mp hR with hz | hc
  · change (∏ _ : Fin 4, (1 : ℝ)) = 0 at hz
    simp at hz
  · have hij : (0 : Fin 4) ≠ 1 := by decide
    have hz := hc 0 1 hij
    norm_num [θ, Real.cos_zero] at hz

private theorem sineDependence : ObservationalDependence sineSignature sineActual := by
  intro _
  refine ⟨(), 0, Real.pi / 2, ?_⟩
  change Real.sin 0 ≠ Real.sin (Real.pi / 2)
  rw [Real.sin_zero, Real.sin_pi_div_two]
  exact zero_ne_one

def reconstructIffEvidence : Registration reconstructIffArena (type_of% (@reconstruct_iff)) where
  actual := sineActual
  bridge := Iff.rfl
  variation := ⟨@reconstruct_iff, sineRejected, sineRejected_law⟩
  sensitivity := oneRoleSensitivity (law := reconstructIffArena.Law)
    sineActual sineRejected sineRejected_law
  dependence := sineDependence

def reconstructIffRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@reconstruct_iff) (Realization sineSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction.reconstruct_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction.reconstructIffEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨reconstructIffArena⟩
  objectArena := .source ⟨reconstructIffArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source reconstructIffArena ⟨reconstructIffEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sineSignature (fun _ _ x => Real.sin x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Recovery.Repetition.SyndromeParityReconstruction
