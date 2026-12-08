import D5.S3.Geometry.Lorentz.CausalCubicContrast
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Reg.Support.UniverseSingleReadout

/-! Source-gain registration for the causal product contrast. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.CausalCubicContrast
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.CausalCubicContrast

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ gain => gain) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def contrastLaw (R : Realization signature) : Prop :=
  ∀ (Ω : Type) (contrast : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (x y z : Ω → ℝ) (a b c offset : ℝ) (tail₂ : ℝ → ℝ) (tail₃ : ℝ → ℝ → ℝ)
    (_hxy : ∀ f : ℝ → ℝ → ℝ, contrast (fun ω => f (x ω) (y ω)) = 0)
    (_hxz : ∀ f : ℝ → ℝ → ℝ, contrast (fun ω => f (x ω) (z ω)) = 0)
    (_hyz : ∀ f : ℝ → ℝ → ℝ, contrast (fun ω => f (y ω) (z ω)) = 0),
    contrast (fun ω =>
      (a * x ω + offset) * (b * y ω + tail₂ (x ω)) * (c * z ω + tail₃ (x ω) (y ω))) =
      a * b * R.readout () () c * contrast (fun ω => x ω * y ω * z ω)

private abbrev arena : Arena := ⟨signature, contrastLaw⟩

private abbrev Vertex := Bool × Bool × Bool

private def parityContrast : (Vertex → ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    f (true, true, true) - f (false, true, true) - f (true, false, true) -
      f (true, true, false) + f (false, false, true) + f (false, true, false) +
      f (true, false, false) - f (false, false, false)
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def coordinate (b : Bool) : ℝ := if b then 1 else 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let x : Vertex → ℝ := fun v => coordinate v.1
  let y : Vertex → ℝ := fun v => coordinate v.2.1
  let z : Vertex → ℝ := fun v => coordinate v.2.2
  have hxy (f : ℝ → ℝ → ℝ) : parityContrast (fun ω => f (x ω) (y ω)) = 0 := by
    change parityContrast.toFun _ = _
    simp [parityContrast, x, y, coordinate]
    ring
  have hxz (f : ℝ → ℝ → ℝ) : parityContrast (fun ω => f (x ω) (z ω)) = 0 := by
    change parityContrast.toFun _ = _
    simp [parityContrast, x, z, coordinate]
    ring
  have hyz (f : ℝ → ℝ → ℝ) : parityContrast (fun ω => f (y ω) (z ω)) = 0 := by
    change parityContrast.toFun _ = _
    simp [parityContrast, y, z, coordinate]
    ring
  have result := law Vertex parityContrast x y z 1 1 1 0 (fun _ => 0) (fun _ _ => 0) hxy hxz hyz
  have zeroReadout : erased.readout () () (1 : ℝ) = 0 := rfl
  rw [zeroReadout] at result
  norm_num [parityContrast, coordinate, x, y, z] at result

def source : Registration arena (type_of% cubic_contrast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cubic_contrast, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cubic_contrast (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.CausalCubicContrast.cubic_contrast.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.CausalCubicContrast.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ gain => gain) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.CausalCubicContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.CausalCubicContrast
