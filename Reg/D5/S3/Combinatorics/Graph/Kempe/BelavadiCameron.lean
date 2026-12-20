import D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Readouts of three-colorability in the witness and the colorability bound
in the source claim. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron

open SimpleGraph LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kempe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Witness

noncomputable section

abbrev sig : Signature where
  Params := Type
  State := SimpleGraph
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig :=
  realize sig (fun _ _ G => @decide (G.Colorable 3) (Classical.propDecidable _))
    (fun e => nomatch e)

def rejected : Realization sig :=
  realize sig (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena := ⟨sig, fun R =>
  ∀ c : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    R.readout () V G = true ∧ ¬ (cycleGraph 4).IsContained G ∧
      ∃ C D : G.Coloring (Fin (3 + c)), ¬ Equivalent C D⟩

private theorem bridge : (type_of% counterexample) ↔ arena.Law actual := by
  simp [arena, actual, realize]

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, hd, _⟩ := h 0
  exact Bool.noConfusion hd

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨Fin 4, ⊥, ⊤, ?_⟩
  have hbot : (⊥ : SimpleGraph (Fin 4)).Colorable 3 :=
    (colorable_one_iff.mpr rfl).mono (by decide)
  have htop : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
    rw [← chromaticNumber_le_iff_colorable, chromaticNumber_top]
    simp
    decide
  simp [actual, realize, hbot, htop]

def evidence : Registration arena (type_of% counterexample) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp counterexample, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_fails⟩
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    counterexample (Realization sig) Unit Unit where
  unitName := .str ``counterexample "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ _ G => @decide (G.Colorable 3) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Witness

namespace SourceClaim

abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization sig :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena := ⟨sig, fun R =>
  ¬ ∃ c : ℕ, ∀ (k : ℕ), 0 < k → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.Colorable (R.readout () () k) → ¬ (cycleGraph 4).IsIndContained G →
      ∀ C D : G.Coloring (Fin (k + c)), Equivalent C D⟩

private theorem bridge : (type_of% result) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  refine h ⟨0, fun k _ V _ G hcolor _ C D => ?_⟩
  have hempty : IsEmpty V := colorable_zero_iff.mp hcolor
  have he : C = D := by
    ext v
    exact isEmptyElim v
  subst D
  exact Relation.ReflTransGen.refl

def evidence : Registration arena (type_of% result) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp result, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := fun () => ⟨(), 0, 1, by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization sig) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
      name := ``Claim
      path := #["arg"] }
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SourceClaim
end Reg.D5.S3.Combinatorics.Graph.Kempe.BelavadiCameron
