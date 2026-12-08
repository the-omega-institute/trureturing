import D5.S3.Analytic.Asymptotics.SpectralFourPointContrast
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the step sine in the four-point coefficient. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralFourPointContrast
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralFourPointContrast

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.sin (x/8)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def contrastLaw (R : Realization signature) : Prop :=
  ∀ u d : ℝ, 0 ≤ u → 0 < d → u+3*d ≤ Real.pi →
    let m := 2*R.readout () () d *
      min (Real.sin ((u+3*d/2)/4)) (Real.sin (u+3*d/2))
    let κ := m/2
    let C := Real.pi*(u+d/2)/(2*d)
    let ε := κ/(4*C)
    let T := fun f : ℝ → ℝ =>
      (f (u+3*d) - 3*f (u+2*d) + 3*f (u+d) - f u) -
        κ*(f (u+2*d) - 2*f (u+d) + f u) + ε*(f (u+d) - f u)
    0 < κ ∧ 0 < ε ∧
    (∀ β : ℝ, |β| ≤ 1 →
      T (fun x => 1 - Real.cos (β*x)) ≤ 0 ∧
      (β ≠ 0 → T (fun x => 1 - Real.cos (β*x)) < 0)) ∧
    (∀ {ι : Type*} [Fintype ι] (w v : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, |v i| ≤ 1) →
      ∀ b g : ℝ, 0 ≤ g →
        T (fun x => b+g*(∑ i, w i*(1-Real.cos (x*v i)))) ≤ 0 ∧
        ((∑ i, w i = 1) →
          T (fun x => b+g*(1-((∑ i, w i*Real.cos ((x/2)*v i))^2 +
            (∑ i, w i*Real.sin ((x/2)*v i))^2))) ≤ 0)) ∧
    (∀ a b g : ℝ, 0 < a → 0 < g →
      let h := 1-Real.exp (-a*d)
      let f := fun x : ℝ => b+g*(1-Real.exp (-a*(x-u)))
      T f = g*h*(h^2+κ*h+ε) ∧ 0 < g*h*ε ∧ g*h*ε ≤ T f)

private abbrev arena : Arena := ⟨signature, contrastLaw.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro law
  have h := (law 0 (Real.pi/3) le_rfl (by linarith [Real.pi_pos]) (by linarith)).1
  norm_num [erased, realize] at h

def source : Registration arena.{u} (type_of% @spectral_four_point_contrast.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_four_point_contrast.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, Real.pi/3, ?_⟩
    change Real.sin (0/8) ≠ Real.sin ((Real.pi/3)/8)
    rw [zero_div, Real.sin_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
      |>.symm

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_four_point_contrast.{u}) (Realization signature) Unit Unit where
  unitName := `SpectralFourPointContrast.spectral_four_point_contrast.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralFourPointContrast.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.sin (x/8)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralFourPointContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralFourPointContrast
