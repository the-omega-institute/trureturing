import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ChordalTransfer
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ordered residual radius depends on the ambient Jung coefficient. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ChordalTransfer

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph SimpleGraph.L1JungGap
open SimpleGraph.ChordalResidualExtension (Skew Triangle holonomy)
open SimpleGraph.LpHullGap (CoordinateSpace)

universe u

noncomputable section

local instance : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ q => q / (1 - q)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (_hG : G.IsChordal)
    {d : ℕ} {q : ℝ} (_hq₀ : 0 ≤ q) (_hq₁ : q < 1) (_hcenter : FiniteJungBound d q)
    (g : V → V → CoordinateSpace 1 d)
    (_hg : Skew g) (_ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1),
    ∃ u : V → CoordinateSpace 1 d, ∀ x y, G.Adj x y →
      ‖g x y + u x - u y‖ ≤ R.readout () () q

private theorem chordal_two : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).IsChordal := by
  intro v c hc hlen
  have hcard := hc.support_nodup.length_le_card
  rw [List.length_tail, c.length_support] at hcard
  simp only [Fintype.card_ulift, Fintype.card_fin] at hcard
  omega

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hcenter : FiniteJungBound 0 0 := by
    intro s _ _
    exact ⟨0, fun y _ => by rw [Subsingleton.elim y (0 : CoordinateSpace 1 0)]; simp⟩
  let V := ULift.{u} (Fin 2)
  let g : V → V → CoordinateSpace 1 0 := fun _ _ => 0
  obtain ⟨f, hf⟩ := h (V := V) (G := ⊤) chordal_two (d := 0)
    (q := 0) le_rfl zero_lt_one hcenter g (by simp [g, Skew]) (by simp [g, holonomy])
  have hab : (⊤ : SimpleGraph V).Adj ⟨0⟩ ⟨1⟩ := by
    change (⟨0⟩ : V) ≠ ⟨1⟩
    decide
  have he := hf ⟨0⟩ ⟨1⟩ hab
  change ‖g ⟨0⟩ ⟨1⟩ + f ⟨0⟩ - f ⟨1⟩‖ ≤ -(1 : ℝ) at he
  linarith [norm_nonneg (g ⟨0⟩ ⟨1⟩ + f ⟨0⟩ - f ⟨1⟩)]

def family : Registration arena.{u} (type_of% @chordal_reconstruction_le_of_ambientJung.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chordal_reconstruction_le_of_ambientJung.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1 / 2, ?_⟩
    norm_num [actual, realize]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chordal_reconstruction_le_of_ambientJung.{u}) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.L1JungGap.chordal_reconstruction_le_of_ambientJung.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ChordalTransfer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ q => q / (1 - q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ChordalTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ChordalTransfer
