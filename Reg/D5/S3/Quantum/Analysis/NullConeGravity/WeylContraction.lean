import D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction
open LeanInformationAudit
open scoped InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction

noncomputable section

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => Complex.exp z) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V : ℝ → E ≃ₗᵢ[ℂ] E) (ψ : E) (scale : ℝ),
    |scale| < 1 → ‖ψ‖ = 1 → U 0 = LinearIsometryEquiv.refl ℂ E →
    V 0 = LinearIsometryEquiv.refl ℂ E →
    (∀ a b : ℝ, ∀ v : E,
      U a (V b v) = R.readout () () ((↑(a * b) : ℂ) * Complex.I) • V b (U a v)) →
    ContinuousAt (fun a : ℝ => ⟪ψ, U a ψ⟫_ℂ) 0 →
    ContinuousAt (fun b : ℝ => ⟪ψ, V b ψ⟫_ℂ) 0 →
    (∀ a : ℝ, ⟪ψ, U (scale * a) ψ⟫_ℂ = ⟪ψ, U a ψ⟫_ℂ) →
    False

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro law
  let E := EuclideanSpace ℂ PUnit.{u+1}
  let ψ : E := EuclideanSpace.single PUnit.unit 1
  let idAxis : ℝ → E ≃ₗᵢ[ℂ] E := fun _ => LinearIsometryEquiv.refl ℂ E
  apply law idAxis idAxis ψ (-(1 / 2))
  · norm_num
  · exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := PUnit.{u+1})).norm_eq_one PUnit.unit
  · rfl
  · rfl
  · intro a b v
    change v = (1 : ℂ) • v
    simp
  · exact continuousAt_const
  · exact continuousAt_const
  · intro a
    rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, (Real.pi : ℂ) * Complex.I, ?_⟩
  change Complex.exp 0 ≠ Complex.exp ((Real.pi : ℂ) * Complex.I)
  rw [Complex.exp_zero, Complex.exp_pi_mul_I]
  norm_num

def source : Registration arena.{u} (type_of% @no_regular_weyl_contraction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_regular_weyl_contraction.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_regular_weyl_contraction.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction.no_regular_weyl_contraction.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => Complex.exp z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "body", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeylContraction
