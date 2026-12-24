import D5.S3.Geometry.Orthogonality.QuaternionPlanes.NormRatios
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of the rank lower bound from rational norm ratios. -/

open scoped Quaternion
open _root_.D5.S3.Geometry.Orthogonality.QuaternionPlanes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Orthogonality.QuaternionPlanes.NormRatios

noncomputable section

private abbrev Space := Submodule ℚ ℍ[ℚ]
private abbrev sig := signature Unit (fun _ => Space) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ U => finrank ℚ U) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (U : Space) (_h2 : HasNormRatio U 2) (_h3 : HasNormRatio U 3)
    (_h5 : HasNormRatio U 5), 3 ≤ R.readout () () U

private theorem top_ratio (q : ℍ[ℚ]) (n : ℚ) (hq : q ≠ 0) (hn : Quaternion.normSq q = n) :
    HasNormRatio (⊤ : Space) n := by
  refine ⟨q, Submodule.mem_top, 1, Submodule.mem_top, 1, hq, one_ne_zero, one_ne_zero, ?_⟩
  simpa using hn

private theorem bad : ¬ arena.Law rejected := by
  intro h
  have h₂ : HasNormRatio (⊤ : Space) 2 :=
    top_ratio ⟨1, 1, 0, 0⟩ 2 (by intro e; have h := congrArg (fun v : ℍ[ℚ] => v.re) e; norm_num at h)
      (by norm_num [Quaternion.normSq_def'])
  have h₃ : HasNormRatio (⊤ : Space) 3 :=
    top_ratio ⟨1, 1, 1, 0⟩ 3 (by intro e; have h := congrArg (fun v : ℍ[ℚ] => v.re) e; norm_num at h)
      (by norm_num [Quaternion.normSq_def'])
  have h₅ : HasNormRatio (⊤ : Space) 5 :=
    top_ratio ⟨1, 2, 0, 0⟩ 5 (by intro e; have h := congrArg (fun v : ℍ[ℚ] => v.re) e; norm_num at h)
      (by norm_num [Quaternion.normSq_def'])
  exact (by decide : ¬ 3 ≤ (0 : ℕ)) (h ⊤ h₂ h₃ h₅)

def source : Registration arena (type_of% finrank_ge_three_of_norm_ratios) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finrank_ge_three_of_norm_ratios, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨(), ⊥, ⊤, ?_⟩
    change finrank ℚ (⊥ : Space) ≠ finrank ℚ (⊤ : Space)
    rw [finrank_bot, finrank_top]
    have h := (QuaternionAlgebra.linearEquivTuple (-1 : ℚ) 0 (-1)).finrank_eq
    have h4 : finrank ℚ ℍ[ℚ] = 4 := by simpa using h
    omega

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    finrank_ge_three_of_norm_ratios (Realization sig) Unit Unit where
  unitName := .str ``finrank_ge_three_of_norm_ratios "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ U => finrank ℚ U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.QuaternionPlanes.NormRatios
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Orthogonality.QuaternionPlanes.NormRatios
