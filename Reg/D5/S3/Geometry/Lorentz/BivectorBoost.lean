import D5.S3.Geometry.Lorentz.BivectorBoost
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.BivectorBoost

open Matrix LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz
open _root_.D5.S3.Geometry.Lorentz.BivectorBoost
open OmegaMath.SU2EulerCover (boostZ)
open scoped Matrix Matrix.Norms.Frobenius

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => Matrix (Fin 6) (Fin 6) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => axialBivectorMatrix r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : ℝ,
    let L := R.readout () () r
    let c := Real.cosh r
    let s := Real.sinh r
    let Q := axialBivectorEigenbasis
    let B := SL2CLorentzCover4D.lorentzOfSL2C (boostZ r)
    let Lc := L.map Complex.ofRealHom
    L = !![c, 0, 0, 0, s, 0;
           0, c, 0, -s, 0, 0;
           0, 0, 1, 0, 0, 0;
           0, -s, 0, c, 0, 0;
           s, 0, 0, 0, c, 0;
           0, 0, 0, 0, 0, 1] ∧
    Qᵀ * Q = 1 ∧
    L * Q = Q * diagonal ![Real.exp r, Real.exp r, 1, Real.exp (-r), Real.exp (-r), 1] ∧
    (∀ u v : Fin 4 → ℝ,
      L *ᵥ (WeylNullScreen.wedge u v ∘ pairOrder) =
        WeylNullScreen.wedge (B *ᵥ u) (B *ᵥ v) ∘ pairOrder) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 6) Lc‖ = Real.exp |r| ∧
    ∀ C : Matrix (Fin 6) (Fin 6) ℂ, ‖Lcᵀ * C * Lc‖ ≤ Real.exp (2 * |r|) * ‖C‖

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℝ => A 2 2) (law 0).1
  change (0 : ℝ) = 1 at h
  exact zero_ne_one h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 0, ?_⟩
  change axialBivectorMatrix 1 ≠ axialBivectorMatrix 0
  intro h
  have hn := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℝ =>
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 6) (A.map Complex.ofRealHom)‖) h
  have h1 := (axialBivector_geometry 1).2.2.2.2.1
  have h0 := (axialBivector_geometry 0).2.2.2.2.1
  have he : Real.exp |(1 : ℝ)| = Real.exp |(0 : ℝ)| := h1.symm.trans (hn.trans h0)
  have habs := Real.exp_injective he
  norm_num at habs

def source : Registration arena (type_of% @axialBivector_geometry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@axialBivector_geometry, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axialBivector_geometry) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.BivectorBoost.axialBivector_geometry.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.BivectorBoost.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => axialBivectorMatrix r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.BivectorBoost
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.BivectorBoost
