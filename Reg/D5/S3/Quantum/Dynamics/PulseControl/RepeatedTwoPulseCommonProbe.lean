import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the first common-probe constraint. -/

namespace Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe

open _root_.D5.S3.Quantum.Dynamics.TwoPulseOrder
open _root_.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Quaternion

noncomputable section

abbrev PulsePair := Σ _ : ℍ[ℝ], Σ _ : ℍ[ℝ], Σ _ : ℝ, ℝ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature PulsePair (fun _ => ℍ[ℝ]) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ t x =>
    let P := pulse t.2.1 t.2.2.2 * pulse t.1 t.2.2.1
    let Q := pulse t.1 t.2.2.1 * pulse t.2.1 t.2.2.2
    axisDot (P.re • (Q.im - P.im)) x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {u v x : ℍ[ℝ]}, IsUnitPure u → IsUnitPure v →
    ∀ α β : ℝ, IsUnitPure x →
      let P := pulse v β * pulse u α
      let Q := pulse u α * pulse v β
      let orthogonal := r.readout () ⟨u, v, α, β⟩ x = 0 ∧
        axisDot (P.im * Q.im).im x = 0
      ((∀ n, OptimalAt P Q n x) ↔ orthogonal) ∧
        ((OptimalAt P Q 1 x ∧ OptimalAt P Q 2 x) ↔ orthogonal)

private def i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
private def k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
private theorem hi : IsUnitPure i := ⟨rfl, by norm_num [i, normSq_def']⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro hl
  have ht : ∀ n, OptimalAt (pulse i 0 * pulse i 0) (pulse i 0 * pulse i 0) n i :=
    (common_probe_iff (u := i) (v := i) (x := i) hi hi 0 0 hi).1.mpr (by
      simp [axisDot, pulse])
  have hz := ((hl (u := i) (v := i) (x := i) hi hi 0 0 hi).1.mp ht).1
  norm_num [rejected, realize] at hz

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨i, j, Real.pi / 2, Real.pi / 2⟩, i, k, ?_⟩
  have hangle : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  norm_num [actual, realize, pulse, i, j, k, axisDot, hangle, Real.cos_pi_div_four,
    Real.sin_pi_div_four, -Quaternion.coe_div, (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2))]

def source_registration : Registration arena (type_of% @common_probe_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@common_probe_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_probe_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t x =>
    let P := pulse t.2.1 t.2.2.2 * pulse t.1 t.2.2.1
    let Q := pulse t.1 t.2.2.1 * pulse t.2.1 t.2.2.2
    axisDot (P.re • (Q.im - P.im)) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe
    definition := none
    coordinates := #[0, 1, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseCommonProbe
