import D5.S3.Analytic.Asymptotics.FiveScreenShell
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Read out the absolute screen-error contribution. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.FiveScreenShell
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Asymptotics.FiveScreenShell

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ δ => 8 * δ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def rayLaw (R : Realization signature) : Prop :=
  ∀ h D M δ : ℝ, 0 < h → 0 ≤ D → 0 ≤ M → 0 ≤ δ →
    let noiseNumerator := R.readout () () δ
    let node : Fin 5 → ℝ := ![-2 * h, -h, 0, h, 2 * h]
    let trace := fun a b c d F q J t : ℝ =>
      a + b*t + c*t^2 + d*t^3 + q*t^4/24 + F*|t|^3/12 + J*|t|/2
    let estimate := fun Y : Fin 5 → ℝ =>
      (-(1/2)*Y 0 + 2*Y 1 - 3*Y 2 + 2*Y 3 - (1/2)*Y 4)/h
    let radius := D*h^2/3 + M*h^3/2 + noiseNumerator/h
    (∀ a b c d F q J : ℝ,
      estimate (fun i => trace a b c d F q J (node i)) = J-F*h^2/3-q*h^3/2) ∧
    (∀ (a b c d F q J : ℝ) (e : Fin 5 → ℝ), |F| ≤ D → |q| ≤ M → (∀ i, |e i| ≤ δ) →
      |estimate (fun i => trace a b c d F q J (node i) + e i) - J| ≤ radius) ∧
    (∃ a c : ℝ, ∃ e : Fin 5 → ℝ, |D| ≤ D ∧ |(-D)| ≤ D ∧
      |M| ≤ M ∧ |(-M)| ≤ M ∧ (∀ i, |e i| ≤ δ) ∧
      (∀ i, trace a 0 c 0 D M radius (node i) + e i = 0) ∧
      (∀ i, trace (-a) 0 (-c) 0 (-D) (-M) (-radius) (node i) - e i = 0)) ∧
    (∀ F : (Fin 5 → ℝ) → ℝ, radius ≤ max |F 0-radius| |F 0+radius|)

private abbrev arena : Arena := ⟨signature, rayLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    0 0 0 0 0 0 0 (fun _ => 0) (by norm_num) (by norm_num) (by intro; norm_num)
  norm_num [erased, realize] at h

def source : Registration arena (type_of% @five_screen_shell_minimax) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@five_screen_shell_minimax, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (8 : ℝ) * 0 ≠ 8 * 1
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_screen_shell_minimax) (Realization signature) Unit Unit where
  unitName := `FiveScreenShell.five_screen_shell_minimax.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.FiveScreenShell.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ δ => 8 * δ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.FiveScreenShell
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.FiveScreenShell
