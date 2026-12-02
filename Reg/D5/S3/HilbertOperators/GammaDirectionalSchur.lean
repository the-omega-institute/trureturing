import D5.S3.HilbertOperators.GammaDirectionalSchur
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.RealScalarLift
import Mathlib.Tactic.NormNum

open D5.S3.HilbertOperators.GammaDirectionalSchur
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.RealScalarLift
open LeanInformationAudit RCLike

noncomputable section

universe u h x

namespace Reg.D5.S3.HilbertOperators.GammaDirectionalSchur

abbrev signature : Signature where
  Params := Σ 𝕜 : Type u, Σ H : Type h, Σ scalar : RCLike 𝕜,
    Σ additive : NormedAddCommGroup H,
      @InnerProductSpace 𝕜 H scalar additive.toSeminormedAddCommGroup
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,h} :=
  realize signature (fun _ p z => by letI := p.2.2.2.1; exact ‖z‖) (fun e => nomatch e)

def rejected : Realization signature.{u,h} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,h}
  Law R := ∀ {𝕜 : Type u} {H : Type h} {X : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (S : Submodule 𝕜 H) (B K : H →ₗ[𝕜] H) [(S.map B).HasOrthogonalProjection]
    (coarse : X → ℝ) (residual : X → H) (β τ : ℝ)
    (_hτ : β < τ)
    (_hB : ∀ u v, inner 𝕜 (B u) v = inner 𝕜 u (B v))
    (_hK : ∀ u v, inner 𝕜 (K u) v = inner 𝕜 u (K v))
    (_hKFloor : ∀ u, -(β * ‖u‖ ^ 2) ≤ re (inner 𝕜 u (K u)))
    (_hMean : ∀ w, B w ∈ Sᗮ → τ * ‖B w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (_hFinite : ∀ z (y : S),
      let solution := B (B y)
      (R.readout () ⟨𝕜, H, inferInstance, inferInstance, inferInstance⟩ (residual z + K solution)) ^ 2 / (τ - β) ≤
        coarse z + re (inner 𝕜 (y : H) solution) +
          re (inner 𝕜 solution (K solution)) + 2 * re (inner 𝕜 solution (residual z))) ,
    ∀ z w, 0 ≤ coarse z + ‖w‖ ^ 2 +
      re (inner 𝕜 (B w) (K (B w))) + 2 * re (inner 𝕜 (B w) (residual z))

private theorem actual_law : arena.{u,h,x}.Law actual := by
  intro 𝕜 H X field norm innerSpace S B K projection coarse residual β τ hτ hB hK hFloor hMean hFinite
  refine nonnegative_of_directional_schur_bound S B K coarse residual β τ hτ hB hK hFloor hMean ?_
  simpa [actual, realize] using hFinite


private theorem rejected_law : ¬ arena.{u,h,x}.Law rejected := by
  intro law
  let scalar := ULift.{u} ℝ
  let H := ULift.{h} ℝ
  let input := ULift.{x} Unit
  let S : Submodule scalar H := ⊥
  let B : H →ₗ[scalar] H := LinearMap.id
  let K : H →ₗ[scalar] H := 0
  have hτ : (0 : ℝ) < 1 := zero_lt_one
  have hB : ∀ v w, inner scalar (B v) w = inner scalar v (B w) := by simp [B]
  have hK : ∀ v w, inner scalar (K v) w = inner scalar v (K w) := by simp [K]
  have hFloor : ∀ v, -(0 * ‖v‖ ^ 2) ≤ re (inner scalar v (K v)) := by simp [K]
  have hMean : ∀ w, B w ∈ Sᗮ → (1 : ℝ) * ‖B w‖ ^ 2 ≤ ‖w‖ ^ 2 := by simp [B]
  have hFinite : ∀ (_ : input) (y : S),
      let solution := B (B y)
      (rejected.readout () ⟨scalar, H, inferInstance, inferInstance, inferInstance⟩ (ULift.up 1 + K solution)) ^ 2 / (1 - 0) ≤
        0 + re (inner scalar (y : H) solution) +
          re (inner scalar solution (K solution)) + 2 * re (inner scalar solution (ULift.up 1)) := by
    intro _ y
    have hm : (y : H) ∈ (⊥ : Submodule scalar H) := y.property
    have hy : (y : H) = 0 := by simpa only [Submodule.mem_bot] using hm
    simp [rejected, realize, B, K, hy]
  have result := law (𝕜 := scalar) (H := H) (X := input) S B K
      (fun _ => 0) (fun _ => ULift.up 1) 0 1 hτ hB hK hFloor hMean hFinite
      (ULift.up ()) (ULift.up (-1))
  simp only [B, K, LinearMap.id_apply, LinearMap.zero_apply, inner_zero_right, map_zero,
    zero_add, add_zero] at result
  change 0 ≤ ‖(-1 : ℝ)‖ ^ 2 + 2 * ((-1 : ℝ) * 1) at result
  norm_num at result


private theorem dependence : ObservationalDependence signature.{u,h} actual := by
  intro role
  refine ⟨⟨ULift.{u} ℝ, ULift.{h} ℝ, inferInstance, inferInstance, inferInstance⟩,
    0, ULift.up 1, ?_⟩
  change ‖(0 : ℝ)‖ ≠ ‖(1 : ℝ)‖
  norm_num

def family : Registration arena.{u,h,x} (arena.{u,h,x}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence


def positivityRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@nonnegative_of_directional_schur_bound.{u,h,x}) (Realization signature.{u,h}) Unit Unit where
  unitName := `Reg.D5.S3.HilbertOperators.GammaDirectionalSchur.positivityRegistrationUnit
  realizationName := `Reg.D5.S3.HilbertOperators.GammaDirectionalSchur.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p z => by letI := p.2.2.2.1; exact ‖z‖)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.GammaDirectionalSchur
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.HilbertOperators.GammaDirectionalSchur
