import D5.S3.Geometry.UnitQuaternions.Cayley.Reachability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound round-distance readout for Cayley reachability. -/

open scoped Quaternion InnerProductSpace
open _root_.D5.S3.Geometry.UnitQuaternions.Cayley
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.UnitQuaternion
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.Cayley.Reachability

noncomputable section

local notation "U" => unitary ℍ[ℝ]

private abbrev sig := signature U (fun _ => U) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ p q => roundDist p q) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => Real.pi) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (p q : U) (d : ℕ) (_hd : 0 < d) (r : ℝ),
    (∃ l m : List Pure, l.length = d ∧ m.length = d ∧
      (∀ u ∈ l, ‖u.val‖ ≤ r) ∧ (∀ u ∈ m, ‖u.val‖ ≤ r) ∧
      (l.map lift).prod * p = (m.map lift).prod * q) ↔
      R.readout () p q ≤ 4 * d * Real.arctan r

private theorem bad : ¬ arena.Law rejected := by
  intro h
  have hs := (reunion_iff (1 : U) 1 1 (by decide) 0).mpr (by simp)
  have hf := (h 1 1 1 (by decide) 0).mp hs
  change Real.pi ≤ _ at hf
  exact (not_le_of_gt Real.pi_pos) (by simpa using hf)

private def antipode : U := ofUnit (-1) (by simp)

def source : Registration arena (type_of% @reunion_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨reunion_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨1, 1, antipode, ?_⟩
    change roundDist 1 1 ≠ roundDist 1 antipode
    rw [round_self, roundDist]
    simp only [antipode, coe_ofUnit]
    have h : ⟪(↑(1 : U) : ℍ[ℝ]), (-1 : ℍ[ℝ])⟫_ℝ = -1 := by
      change ⟪(1 : ℍ[ℝ]), (-1 : ℍ[ℝ])⟫_ℝ = -1
      simp
    rw [h, Real.arccos_neg_one]
    exact Real.pi_pos.ne

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@reunion_iff) (Realization sig) Unit Unit where
  unitName := .str ``reunion_iff "audit"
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
  readout := some (realize sig (fun _ p q => roundDist p q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Cayley.Reachability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.Cayley.Reachability
