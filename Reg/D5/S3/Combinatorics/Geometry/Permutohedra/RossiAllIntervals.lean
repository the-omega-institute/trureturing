import D5.S3.Combinatorics.Geometry.Permutohedra.RossiAllIntervals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The strict bottom-edge inversion observation for the complete two-labeling law. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiAllIntervals

open _root_.Rossi
open _root_.Rossi.AllIntervals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

open _root_.Rossi.GreedyIntervals (SaturatedChain)
open _root_.Rossi.BottomIntervals (inversionCount)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Equiv.Perm (Fin n)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ n _ => n.choose 2 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (_ : 2 ≤ n),
    ∃ ls lw : CoverEdge n → Fin (n.choose 2 + 1),
      (∀ (p : Equiv.Perm (Fin n)) (h : (⊥ : Face n) ⋖ atom p),
        (ls ⟨(⊥, atom p), h⟩).val = R.readout () n p ∧
        (lw ⟨(⊥, atom p), h⟩).val = inversionCount p) ∧
      ∀ {x y : Face n}, x ≤ y → ∃ c : SaturatedChain x y,
        (∀ d : SaturatedChain x y, (coverWord ls d).IsChain (· < ·) ↔ d = c) ∧
        (∀ d : SaturatedChain x y, (coverWord lw d).IsChain (· ≤ ·) ↔ d = c) ∧
        (∀ d : SaturatedChain x y, d ≠ c →
          List.Lex (· < ·) (coverWord ls c) (coverWord ls d) ∧
          List.Lex (· < ·) (coverWord lw c) (coverWord lw d))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let p := Equiv.refl (Fin 2)
  have hp : (⊥ : Face 2) ⋖ atom p := bot_covBy_iff.mpr (atom_isAtom p)
  obtain ⟨ls, _, hb, _⟩ := law (n := 2) (by decide)
  have bad := (hb p hp).1
  change (ls ⟨(⊥, atom p), hp⟩).val = 2 at bad
  have bound := (ls ⟨(⊥, atom p), hp⟩).isLt
  change (ls ⟨(⊥, atom p), hp⟩).val < 2 at bound
  omega

noncomputable def evidence : Registration arena (type_of% (@Rossi.AllIntervals.rossi_conjecture_8_7)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.AllIntervals.rossi_conjecture_8_7, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨2, Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.AllIntervals.rossi_conjecture_8_7) (Realization signature) Unit Unit where
  unitName := `Rossi.AllIntervals.rossi_conjecture_8_7.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiAllIntervals.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiAllIntervals
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace MaximalChains

open _root_.Rossi.CutLocality (cover_deleteCut deleteCut)

private abbrev Params := Σ n : ℕ, Σ _ : Face n, Face n

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params
    (fun p => SaturatedChain p.2.1 p.2.2) (fun p => Set (Face p.1))

private def actual : Realization signature :=
  realize signature (fun _ _ c => chainVertices c) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private def idPerm := Equiv.refl (Fin 2)
private def swapPerm := Equiv.swap (0 : Fin 2) 1
private def twoTop : CutChain 2 := deleteCut (flag idPerm) {0}

private theorem firstCover (p : Equiv.Perm (Fin 2)) : (⊥ : Face 2) ⋖ atom p :=
  bot_covBy_iff.mpr (atom_isAtom p)

private theorem upperCoverId : atom idPerm ⋖ (twoTop : Face 2) :=
  cover_deleteCut (flag idPerm) (c := {0}) (by decide)

private theorem upperCoverSwap : atom swapPerm ⋖ (twoTop : Face 2) := by
  have he : deleteCut (flag swapPerm) {1} = twoTop := by decide
  rw [← he]
  exact cover_deleteCut (flag swapPerm) (c := {1}) (by decide)

private def leftChain : SaturatedChain (⊥ : Face 2) (twoTop : Face 2) :=
  .cons (firstCover idPerm) (.cons upperCoverId (.nil _))

private def rightChain : SaturatedChain (⊥ : Face 2) (twoTop : Face 2) :=
  .cons (firstCover swapPerm) (.cons upperCoverSwap (.nil _))


private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {x y : Face n}, x ≤ y → ∀ s : Set (Face n),
    IsIntervalMaxChain x y s ↔ ∃! c : SaturatedChain x y, R.readout () ⟨n, x, y⟩ c = s

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have simple : IsIntervalMaxChain (⊥ : Face 2) (⊥ : Face 2) {⊥} := by
    refine ⟨by simp, by simp, ?_⟩
    intro t ht _ _
    simpa using ht
  obtain ⟨_, h, _⟩ := (law (x := (⊥ : Face 2)) (y := ⊥) le_rfl {⊥}).mp simple
  change (∅ : Set (Face 2)) = {⊥} at h
  exact Set.empty_ne_singleton (⊥ : Face 2) h

noncomputable def evidence : Registration arena (type_of% (@Rossi.AllIntervals.intervalMaxChain_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.AllIntervals.intervalMaxChain_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨⟨2, ⊥, twoTop⟩, leftChain, rightChain, ?_⟩
    change chainVertices leftChain ≠ chainVertices rightChain
    intro eq
    have memLeft : atom idPerm ∈ chainVertices leftChain := by
      simp [leftChain, chainVertices]
    have memRight := eq ▸ memLeft
    have against : atom idPerm ≠ (⊥ : Face 2) := (atom_isAtom idPerm).1
    have distinct : atom idPerm ≠ atom swapPerm := by
      intro h
      have he : idPerm = swapPerm := (permutationAtomsEquiv 2).injective (Subtype.ext h)
      exact (by decide : idPerm ≠ swapPerm) he
    have below : atom idPerm ≠ (twoTop : Face 2) := upperCoverId.lt.ne
    simp [rightChain, chainVertices, against, distinct, below] at memRight

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.AllIntervals.intervalMaxChain_iff) (Realization signature) Unit Unit where
  unitName := `Rossi.AllIntervals.intervalMaxChain_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiAllIntervals.MaximalChains.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => chainVertices c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiAllIntervals
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MaximalChains

end Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiAllIntervals
