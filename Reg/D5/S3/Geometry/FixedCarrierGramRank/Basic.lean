import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.FixedCarrierGramRank.Basic
import Mathlib.Tactic.NormNum

/-! Read the quadratic contribution and perturb its square factor. -/

namespace Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open LeanInformationAudit
open scoped Matrix

set_option autoImplicit false

noncomputable section

universe g r

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type g, Σ _ : AddCommGroup G, Σ R : Type r, Σ _ : CommRing R,
      Σ _ : G → G → R, Σ _ : G, G)
    (fun p => p.2.2.1) (fun p => p.2.2.1)

private def actual : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, ring, K, g, h⟩ c =>
    letI := group
    letI := ring
    c ^ 2 * (2 * K 0 0 - (K 0 (g - h - h) + K (g - h - h) 0))) (fun e => nomatch e)

private def shifted : Realization signature.{g,r} :=
  realize signature (fun _ ⟨_, group, _, ring, K, g, h⟩ c =>
    letI := group
    letI := ring
    (c ^ 2 + 1) * (2 * K 0 0 - (K 0 (g - h - h) + K (g - h - h) 0))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{g,r}
  Law A := ∀ {G : Type g} [group : AddCommGroup G] {R : Type r} [ring : CommRing R]
      {K : G → G → R}, (∀ x y z, K (x + z) (y + z) = K x y) → ∀ (g h : G) (c : R),
    gramQuadratic K ![0, g, h, g - h] ![1, -1, -c, c] =
      2 * K 0 0 - (K 0 g + K g 0) - 2 * c * ((K 0 h - K g h) + (K h 0 - K h g)) +
        A.readout () ⟨G, group, R, ring, K, g, h⟩ c

private def calibration (x y : ULift.{g} ℤ) : ULift.{r} ℤ :=
  if x = y then 2 else 0

private theorem calibration_translate (x y z : ULift.{g} ℤ) :
    calibration.{g,r} (x + z) (y + z) = calibration.{g,r} x y := by
  simp [calibration]

private theorem calibration_gap :
    2 * calibration.{g,r} 0 0 - (calibration 0 1 + calibration 1 0) = 4 := by
  simp [calibration]
  rfl

private theorem shifted_fails : ¬ arena.{g,r}.Law shifted := by
  intro law
  have h := law (K := calibration.{g,r}) calibration_translate 1 0 0
  rw [reflected_gram_quadratic calibration_translate] at h
  have hgap : (4 : ULift.{r} ℤ) = 0 := by simpa [shifted, realize, calibration_gap] using h
  have bad := congrArg ULift.down hgap
  change (4 : ℤ) = 0 at bad
  norm_num at bad

private theorem dependence : ObservationalDependence signature.{g,r} actual := by
  intro i
  refine ⟨⟨ULift.{g} ℤ, inferInstance, ULift.{r} ℤ, inferInstance,
    calibration.{g,r}, 1, 0⟩, 0, 1, ?_⟩
  change (0 : ULift.{r} ℤ) ^ 2 *
      (2 * calibration.{g,r} 0 0 - (calibration 0 1 + calibration 1 0)) ≠
    (1 : ULift.{r} ℤ) ^ 2 *
      (2 * calibration.{g,r} 0 0 - (calibration 0 1 + calibration 1 0))
  rw [calibration_gap]
  intro h
  have bad := congrArg ULift.down h
  change (0 : ℤ) = 4 at bad
  norm_num at bad

def family : Registration arena.{g,r} (type_of% @reflected_gram_quadratic.{g,r}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflected_gram_quadratic.{g,r}, shifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_gram_quadratic.{g,r}) (Realization signature.{g,r}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic.unit
  realizationName := `Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,r}⟩
  objectArena := .source ⟨arena.{g,r}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,r} ⟨family.{g,r}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,r} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Basic
    definition := none
    coordinates := #[0, 2, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.FixedCarrierGramRank.Basic
