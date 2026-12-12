import D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-equivalent registration for the vacuum contrast of two displaced rotations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.CCRFockOccupation
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.CCRFockWeyl
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.exp x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {I : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis I ℂ H) (R₁ R₂ : H ≃ₗᵢ[ℂ] H) (v₁ v₂ : H),
    (∀ x, R₁ (R₂ x) = R₂ (R₁ x)) →
    let observe := R.readout () ()
    (∀ (z : H) (ψ : BosonFock I),
      fockLift b R₁ (fockWeyl b z ψ) = fockWeyl b (R₁ z) (fockLift b R₁ ψ) ∧
      fockLift b R₂ (fockWeyl b z ψ) = fockWeyl b (R₂ z) (fockLift b R₂ ψ)) ∧
    (let U := displacedRotation b R₁ v₁
     let V := displacedRotation b R₂ v₂
     let Ω := fockVacuum I
     ‖⟪Ω, U (V (U.symm (V.symm Ω)))⟫_ℂ‖ =
       observe (-(‖commutatorDisplacement R₁ R₂ v₁ v₂‖ ^ 2) / 2))

private abbrev sampleH := lp (fun _ : PEmpty.{v+1} => ℂ) 2

private def sampleBasis : HilbertBasis PEmpty.{u+1} ℂ sampleH.{v} :=
  HilbertBasis.ofRepr
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := by intros; symm; exact add_zero 0
      map_smul' := by intros; symm; exact smul_zero _
      norm_map' := fun x => by
        change ‖(0 : lp (fun _ : PEmpty.{u+1} => ℂ) 2)‖ = ‖x‖
        simp [lp.eq_zero' x] }

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro law
  let id := LinearIsometryEquiv.refl ℂ sampleH.{v}
  have bad := (law sampleBasis.{u,v} id id 0 0 (fun _ => rfl)).2
  have good := (covariance_and_visibility sampleBasis.{u,v} id id 0 0 (fun _ => rfl)).2
  have eq : Real.exp (-(‖commutatorDisplacement id id 0 0‖ ^ 2) / 2) = 0 := good.symm.trans bad
  exact (Real.exp_pos _).ne' eq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, -1, ?_⟩
  change Real.exp 0 ≠ Real.exp (-1)
  exact (Real.exp_lt_exp.mpr (by norm_num)).ne'

def source : Registration arena.{u,v} (type_of% @covariance_and_visibility.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@covariance_and_visibility.{u,v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covariance_and_visibility.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility.covariance_and_visibility.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.exp x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility
