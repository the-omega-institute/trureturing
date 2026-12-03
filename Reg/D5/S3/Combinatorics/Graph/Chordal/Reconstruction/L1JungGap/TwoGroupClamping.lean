import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.TwoGroupClamping
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The contact-group inequality uses the real comparison of its slack budget
and the number of cross-group pairs. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.TwoGroupClamping

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.L1JungGap
open SimpleGraph.LpHullGap (CoordinateSpace cubeSign signDot)
open scoped BigOperators ENNReal

universe u

noncomputable section

local instance : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≥ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {ι : Type u} {d : ℕ} [Fintype ι] [DecidableEq ι] {h : ℕ}
    (y : ι → CoordinateSpace 1 d) (s : ι → Fin d → Bool) (α ε : ι → ℝ)
    (A : Finset ι) {t ρ : ℝ},
    Fintype.card ι = 2 * h + 1 →
    (∀ l, (Finset.univ.filter (fun i => s i l = true)).card = h) →
    (∀ i l, 0 ≤ cubeSign (s i l) * y i l) →
    (∀ i j, ‖y i - y j‖ ≤ 1) →
    0 < t → (∀ i, t ≤ α i) →
    (∀ j, ∑ i ∈ Finset.univ.erase j,
      α i * (1 - signDot (s i) (fun l => y i l - y j l)) = ε j) →
    0 ≤ ρ →
    (∀ l,
      let k := ((A.filter fun i => s i l = false).card : ℝ)
      let m := (A.card : ℝ)
      0 < k → k < m →
      ρ * k * (m - k) ≤ (m - k) * ((h : ℝ) + 1 - k) + k * ((h : ℝ) - m + k)) →
    let m := (A.card : ℝ)
    let E := ∑ i ∈ A, ε i
    R.readout () () (m * (2 * (h : ℝ) + 1 - m))
      (ρ * (m * (m - 1) / 2 - E / (2 * t)) - (m - 1) * (E / (2 * t)))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  have hcard : Fintype.card (ULift.{u} Unit) = 2 * 0 + 1 := by simp
  exact h (ι := ULift.{u} Unit) (d := 0) (h := 0) (fun _ => 0) (fun _ l => Fin.elim0 l)
    (fun _ => 1) (fun _ => 0) ∅ (t := 1) (ρ := 0) hcard
    (fun l => Fin.elim0 l) (fun _ l => Fin.elim0 l) (by simp) zero_lt_one
    (by simp) (by intro j; cases j; simp [Finset.univ_unique]) le_rfl
    (fun l => Fin.elim0 l)

def family : Registration arena.{u} (type_of% @two_group_clamping.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_group_clamping.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, fun h => ?_⟩
    have he : ((0 : ℝ) ≥ 1) = ((1 : ℝ) ≥ 1) := congrFun h 1
    exact (not_le_of_gt zero_lt_one) (Eq.mpr he le_rfl)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_group_clamping.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.two_group_clamping.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.TwoGroupClamping.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≥ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.TwoGroupClamping
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.TwoGroupClamping
