import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Information.GramGeometry.CenteredGramColumnBound
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Quantum.Information.GramGeometry.CenteredGramColumnBound

open LeanInformationAudit
open _root_.D5.S3.Quantum.Information.GramGeometry.CenteredGramColumnBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

noncomputable section

private abbrev Params := Σ _ : ℕ, ℝ

private abbrev State (p : Params) := Matrix (Fin (p.1 + 1)) (Fin (p.1 + 1)) ℂ

private abbrev Sig := signature Params State (fun _ => ℝ)

private def observe (p : Params) (G : State p) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (G i j - if i = j then (p.2 : ℂ) else 0)

private def actual : Realization Sig :=
  realize Sig (fun _ => observe) (fun e => nomatch e)

private def bad : Realization Sig :=
  realize Sig (fun _ _ _ => -1) (fun e => nomatch e)

private def law (R : Realization Sig) : Prop :=
  ∀ {n : ℕ} (_hn : 0 < n) (m : ℝ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (_hG : G.IsHermitian) (_htrace : (∑ i, (G i i).re) = ((n + 1 : ℕ) : ℝ) * m),
    (1 + 1 / (n : ℝ)) * ((G 0 0).re - m)^2 +
      2 * (∑ i : Fin n, Complex.normSq (G i.succ 0)) ≤ R.readout () ⟨n, m⟩ G

private abbrev arena : Arena where
  signature := Sig
  Law := law

private theorem badFails : ¬ arena.Law bad := by
  intro h
  have hbad := h (n := 1) (by decide) 0 0 (by simp [Matrix.IsHermitian]) (by simp)
  norm_num [bad, realize] at hbad

private theorem dependence : ObservationalDependence Sig actual := by
  intro role
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change observe ⟨1, 0⟩ 0 ≠ observe ⟨1, 0⟩ 1
  norm_num [observe, Fin.sum_univ_two, Matrix.one_apply]

private def evidence : Registration arena (type_of% (@centered_first_column_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_first_column_bound, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

private def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@centered_first_column_bound) (Realization Sig) Unit Unit where
  unitName := .str ``evidence "unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sig (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.CenteredGramColumnBound
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.CenteredGramColumnBound
