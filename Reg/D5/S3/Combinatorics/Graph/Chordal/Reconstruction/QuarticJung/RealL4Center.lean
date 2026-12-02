import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The active quartic center satisfies an ambient upper bound on all sites. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung
open scoped BigOperators

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev centerArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 4 → Fin d → ℝ),
    ∃ (z : Fin d → ℝ) (F : ℝ) (μ : Fin 4 → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ i, R.readout () () (quarticDistance (X i) z) F) ∧
      (∀ i, 0 < μ i → quarticDistance (X i) z = F) ∧
      (∀ t, ∑ i, μ i * (X i t - z t) ^ 3 = 0)

private theorem centerRejected : ¬ centerArena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, hfits, _, _⟩ := h (d := 0) (fun _ _ => 0)
  exact hfits 0

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

def centerFamily : Registration centerArena (type_of% @exists_quartic_center_weights) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_quartic_center_weights, rejected, centerRejected⟩
  sensitivity := sensitivity centerArena.Law actual rejected centerRejected
  dependence := dependence

def center : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_quartic_center_weights) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.exists_quartic_center_weights.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center.centerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨centerArena⟩
  objectArena := .source ⟨centerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centerArena ⟨centerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev finiteCenterArena : Arena where
  signature := sig
  Law R := ∀ {n d : ℕ} [NeZero n] (X : Fin n → Fin d → ℝ),
    ∃ (z : Fin d → ℝ) (F : ℝ) (μ : Fin n → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ i, R.readout () () (quarticDistance (X i) z) F) ∧
      (∀ i, 0 < μ i → quarticDistance (X i) z = F) ∧
      (∀ t, ∑ i, μ i * (X i t - z t) ^ 3 = 0)

private theorem finiteCenterRejected : ¬ finiteCenterArena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, hfits, _, _⟩ := h (n := 1) (d := 0) (fun _ _ => 0)
  exact hfits 0

def finiteCenterFamily : Registration finiteCenterArena (type_of% @exists_quartic_center_weights_fin) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_quartic_center_weights_fin, rejected, finiteCenterRejected⟩
  sensitivity := sensitivity finiteCenterArena.Law actual rejected finiteCenterRejected
  dependence := dependence

def finiteCenter : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_quartic_center_weights_fin) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.exists_quartic_center_weights_fin.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center.finiteCenterFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finiteCenterArena⟩
  objectArena := .source ⟨finiteCenterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteCenterArena ⟨finiteCenterFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev minimaxArena : Arena where
  signature := sig
  Law R := ∀ {n d : ℕ} [NeZero n]
    (C : Fin n → (Fin d → ℝ) → ℝ) (a : Fin d → ℝ),
    (∀ i, Continuous (C i)) → (∀ i, ConvexOn ℝ Set.univ (C i)) →
    (∀ y t, 1 ≤ |a t - y t| → |a t - y t| ≤ C 0 y) →
    ∃ (z : Fin d → ℝ) (F : ℝ) (μ : Fin n → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ i, R.readout () () (C i z) F) ∧
      (∀ i, 0 < μ i → C i z = F) ∧
      (∀ y, (∑ i, μ i * C i z) ≤ ∑ i, μ i * C i y)

private theorem minimaxRejected : ¬ minimaxArena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, hfits, _, _⟩ := h (n := 1) (d := 0) (fun _ _ => 0) (fun _ => 0)
    (fun _ => continuous_const) (fun _ => convexOn_const _ convex_univ) (fun _ t => Fin.elim0 t)
  exact hfits 0

def minimaxFamily : Registration minimaxArena (type_of% @exists_active_minimax_weights) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_active_minimax_weights, rejected, minimaxRejected⟩
  sensitivity := sensitivity minimaxArena.Law actual rejected minimaxRejected
  dependence := dependence

def minimax : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_active_minimax_weights) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.exists_active_minimax_weights.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center.minimaxFamily
  realizationSource := none
  generated := false
  arena := .source ⟨minimaxArena⟩
  objectArena := .source ⟨minimaxArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimaxArena ⟨minimaxFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
