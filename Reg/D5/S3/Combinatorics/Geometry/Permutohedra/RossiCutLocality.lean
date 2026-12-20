import D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The atom observation on the full permutation family. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality

open _root_.Rossi
open _root_.Rossi.CutLocality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit


private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Equiv.Perm (Fin n)) (Face)

private def actual : Realization signature :=
  realize signature (fun _ _ p => atom p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (a : Face n),
    (⊥ : Face n) ⋖ a ↔ ∃ p : Equiv.Perm (Fin n), a = R.readout () n p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  exact (lt_irrefl (⊥ : Face 1)) ((law (⊥ : Face 1)).mpr ⟨Equiv.refl _, rfl⟩).lt

noncomputable def evidence : Registration arena (type_of% (@Rossi.CutLocality.bottom_cover_iff_flag)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.CutLocality.bottom_cover_iff_flag, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨2, Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1, ?_⟩
    change atom (Equiv.refl (Fin 2)) ≠ atom (Equiv.swap (0 : Fin 2) 1)
    intro eq
    have same : Equiv.refl (Fin 2) = Equiv.swap (0 : Fin 2) 1 :=
      (permutationAtomsEquiv 2).injective (Subtype.ext eq)
    have atZero := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) same
    exact (by decide : (0 : Fin 2) ≠ 1) atZero

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.CutLocality.bottom_cover_iff_flag) (Realization signature) Unit Unit where
  unitName := `Rossi.CutLocality.bottom_cover_iff_flag.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => atom p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace CoverDeletion

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ CutChain
    (fun n => Finset (Finset (Fin n)))

private def actual : Realization signature :=
  realize signature (fun _ _ x => x.cuts) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private def twoFlag : CutChain 2 := flag (Equiv.refl (Fin 2))

private def twoTop : CutChain 2 := deleteCut twoFlag {0}

private theorem cut_mem : ({0} : Finset (Fin 2)) ∈ twoFlag.cuts := by decide


private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {x y : CutChain n},
    (x : Face n) ⋖ (y : Face n) ↔ ∃! c, c ∈ R.readout () n x ∧ y = deleteCut x c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨c, ⟨hc, _⟩, _⟩ :=
    (law (x := twoFlag) (y := twoTop)).mp (cover_deleteCut twoFlag cut_mem)
  exact Finset.notMem_empty c hc

noncomputable def evidence : Registration arena (type_of% (@Rossi.CutLocality.cover_iff_existsUnique_deleteCut)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.CutLocality.cover_iff_existsUnique_deleteCut, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨2, twoFlag, twoTop, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.CutLocality.cover_iff_existsUnique_deleteCut) (Realization signature) Unit Unit where
  unitName := `Rossi.CutLocality.cover_iff_existsUnique_deleteCut.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality.CoverDeletion.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x.cuts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoverDeletion

end Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality
