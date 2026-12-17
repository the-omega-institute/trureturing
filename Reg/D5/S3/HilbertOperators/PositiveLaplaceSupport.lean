import D5.S3.HilbertOperators.PositiveLaplaceSupport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace ComplexOrder

namespace Reg.D5.S3.HilbertOperators.PositiveLaplaceSupport

open _root_.D5.S3.HilbertOperators.PositiveLaplaceSupport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u
noncomputable section

private abbrev signature : Signature.{u+1,0,0,u,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun p => EnergyTest p.C) (fun p => p.H →L[ℂ] p.H)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p f => readout p f) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,0,0,u,0} where
  signature := signature
  Law R :=
    ∀ p : Problem.{u},
      let observe := R.readout () p
      0 ≤ p.C →
      (∀ f : EnergyTest p.C, (∀ e, 0 ≤ f e) → (p.Φ f).IsPositive) →
      p.Φ 1 = ContinuousLinearMap.id ℂ p.H →
      (Submodule.span ℂ p.generators).topologicalClosure = ⊤ →
      (∀ x ∈ p.generators, ∀ tau : ℝ, 0 ≤ tau →
        RCLike.re (inner ℂ x (p.Φ (laplaceTest p.C tau) x)) ≤ ‖x‖^2) →
      (∀ f : EnergyTest p.C, (∀ e : Set.Icc (-p.C) p.C, 0 ≤ (e : ℝ) → f e = 0) →
        observe f = 0) ∧
      (∀ (tau : ℝ), 0 ≤ tau → ∀ x : p.H,
        Real.exp (-2*tau*p.C) * ‖x‖^2 ≤ RCLike.re (inner ℂ x (observe (laplaceTest p.C tau) x)) ∧
        RCLike.re (inner ℂ x (observe (laplaceTest p.C tau) x)) ≤ ‖x‖^2)

private abbrev E := EuclideanSpace ℂ (ULift.{u} Unit)
private def zeroEnergy : Set.Icc (-(1 : ℝ)) 1 := ⟨0, by norm_num⟩

private def sampleΦ : EnergyTest 1 →ₗ[ℝ] (E.{u} →L[ℂ] E.{u}) where
  toFun := fun f => f zeroEnergy • ContinuousLinearMap.id ℂ E.{u}
  map_add' := by
    intro f g
    exact add_smul (f zeroEnergy) (g zeroEnergy) (ContinuousLinearMap.id ℂ E.{u})
  map_smul' := by intro r f; simp [smul_smul]

private abbrev sample : Problem.{u} where
  H := E.{u}
  C := 1
  Φ := sampleΦ
  generators := Set.univ

private theorem sample_pos (f : EnergyTest 1) (hf : ∀ e, 0 ≤ f e) :
    (sampleΦ.{u} f).IsPositive := by
  change (f zeroEnergy • ContinuousLinearMap.id ℂ E.{u}).IsPositive
  constructor
  · intro x y
    simp [inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  · intro x
    change 0 ≤ RCLike.re (inner ℂ (f zeroEnergy • x) x)
    rw [inner_smul_left_eq_smul, RCLike.smul_re, inner_self_eq_norm_sq]
    exact mul_nonneg (hf zeroEnergy) (sq_nonneg _)

private theorem sample_one : sampleΦ.{u} 1 = ContinuousLinearMap.id ℂ E.{u} := by
  simp [sampleΦ]

private theorem sample_dense :
    (Submodule.span ℂ sample.{u}.generators).topologicalClosure = ⊤ := by
  simp [sample]

private theorem sample_bound (x : E.{u}) (tau : ℝ) :
    RCLike.re (inner ℂ x (sampleΦ.{u} (laplaceTest 1 tau) x)) ≤ ‖x‖^2 := by
  simp only [sampleΦ, LinearMap.coe_mk, AddHom.coe_mk, laplaceTest,
    ContinuousMap.coe_mk, zeroEnergy, mul_zero, Real.exp_zero, one_smul,
    ContinuousLinearMap.id_apply, inner_self_eq_norm_sq, le_refl]

private def initial : E.{u} :=
  WithLp.toLp 2 (fun _ : ULift.{u} Unit => (1 : ℂ))

private theorem initial_ne_zero : initial.{u} ≠ 0 := by
  intro h
  have hz := congrArg (fun z : E.{u} => z (ULift.up ())) h
  simp [initial] at hz

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hb := h sample.{u} (by norm_num)
    sample_pos sample_one sample_dense (fun x _ tau _ => sample_bound x tau)
  have hz := (hb.2 0 le_rfl initial.{u}).1
  change Real.exp (-2 * 0 * 1) * ‖initial.{u}‖^2 ≤
    RCLike.re (inner ℂ initial.{u} ((0 : E.{u} →L[ℂ] E.{u}) initial.{u})) at hz
  simp at hz
  exact initial_ne_zero hz

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, 0, 1, ?_⟩
  change sampleΦ.{u} 0 ≠ sampleΦ.{u} 1
  rw [map_zero, sample_one]
  intro h
  have hz := congrArg (fun T : E.{u} →L[ℂ] E.{u} => T initial.{u}) h
  exact initial_ne_zero (by simpa using hz.symm)

def source : Registration arena.{u} (type_of% @positive_laplace_support.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_laplace_support.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_laplace_support.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.PositiveLaplaceSupport.positive_laplace_support.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.PositiveLaplaceSupport.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f => readout p f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.PositiveLaplaceSupport
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.PositiveLaplaceSupport
