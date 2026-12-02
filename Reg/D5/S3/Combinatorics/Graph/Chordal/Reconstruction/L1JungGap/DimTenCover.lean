import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.DimTenCover
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.FinCases

/-! The cover theorem constrains an omission count for each shore. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.DimTenCover

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.L1JungGap
open scoped BigOperators

universe u v

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι]
    (shore : κ → Finset ι) (x : ι → ℝ),
    Fintype.card ι = 11 → (∀ k, (shore k).card = 5) →
    (∀ i, ∃ k, i ∈ shore k) →
    (∀ i j, (∀ k, i ∈ shore k ↔ j ∈ shore k) → i = j) →
    (∀ i, 0 ≤ x i) → (∀ k, ∑ i ∈ shore k, x i = 1) →
    5 < ∑ i, x i →
    ∃ A : Finset ι, (A.card = 5 ∧ (∑ i ∈ A, x i) ≤ 2 ∨
      A.card = 4 ∧ (∑ i ∈ A, x i) ≤ 1) ∧
      ∀ k, R.readout () () (A \ shore k).card 1

private def modelShore (k : Fin 6) : Finset (Fin 11) :=
  Finset.univ.filter fun i => (i.val < 5 ∧ i.val ≠ k.val % 5) ∨ i.val = 5 + k.val

private def modelWeight (i : Fin 11) : ℝ := if i.val < 5 then 1 / 50 else 23 / 25

private theorem model_mass (k : Fin 6) : ∑ i ∈ modelShore k, modelWeight i = 1 := by
  fin_cases k <;> norm_num [modelShore, modelWeight, Finset.sum_filter, Fin.sum_univ_succ]

private theorem model_total : 5 < ∑ i, modelWeight i := by
  norm_num [modelWeight, Fin.sum_univ_succ]

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  classical
  intro h
  let e : Fin 11 ↪ ULift.{u} (Fin 11) := ⟨ULift.up, ULift.up_injective⟩
  let S (k : ULift.{v} (Fin 6)) := (modelShore k.down).map e
  let x (i : ULift.{u} (Fin 11)) := modelWeight i.down
  have memLift (i : ULift.{u} (Fin 11)) (k : ULift.{v} (Fin 6)) :
      i ∈ S k ↔ i.down ∈ modelShore k.down := by
    cases i
    exact Finset.mem_map' (f := e)
  have hcard : Fintype.card (ULift.{u} (Fin 11)) = 11 := by simp
  have hshore (k : ULift.{v} (Fin 6)) : (S k).card = 5 := by
    have hh : ∀ k : Fin 6, (modelShore k).card = 5 := by decide
    simpa [S] using hh k.down
  have hcover (i : ULift.{u} (Fin 11)) : ∃ k, i ∈ S k := by
    have hh : ∀ i : Fin 11, ∃ k : Fin 6, i ∈ modelShore k := by decide
    obtain ⟨k, hk⟩ := hh i.down
    exact ⟨ULift.up k, (memLift i (ULift.up k)).mpr hk⟩
  have hsep (i j : ULift.{u} (Fin 11)) (hh : ∀ k, i ∈ S k ↔ j ∈ S k) : i = j := by
    have ht : ∀ i j : Fin 11, (∀ k : Fin 6, i ∈ modelShore k ↔ j ∈ modelShore k) → i = j := by
      decide
    exact ULift.ext (ht i.down j.down fun k => by
      rw [← memLift i (ULift.up k), ← memLift j (ULift.up k)]
      exact hh (ULift.up k))
  have hweight (i : ULift.{u} (Fin 11)) : 0 ≤ x i := by
    dsimp [x, modelWeight]
    split <;> norm_num
  have hmass (k : ULift.{v} (Fin 6)) : ∑ i ∈ S k, x i = 1 := by
    rw [show S k = (modelShore k.down).map e from rfl, Finset.sum_map]
    exact model_mass k.down
  have htotal : 5 < ∑ i, x i := by
    have he : (Finset.univ : Finset (Fin 11)).map e = Finset.univ := by
      ext i
      apply iff_of_true _ (Finset.mem_univ i)
      exact Finset.mem_map.mpr ⟨i.down, Finset.mem_univ _, by cases i; rfl⟩
    rw [← he, Finset.sum_map]
    exact model_total
  obtain ⟨A, _, hA⟩ := h S x hcard hshore hcover hsep hweight hmass htotal
  exact hA (ULift.up 0)

def family : Registration arena.{u, v} (type_of% @exists_small_shore_test_group.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_small_shore_test_group.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, fun h => ?_⟩
    have he : ((0 : ℕ) ≤ 0) = ((1 : ℕ) ≤ 0) := congrFun h 0
    exact (by decide : ¬ (1 : ℕ) ≤ 0) (Eq.mp he le_rfl)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_small_shore_test_group.{u, v}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.exists_small_shore_test_group.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.DimTenCover.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.DimTenCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.DimTenCover
