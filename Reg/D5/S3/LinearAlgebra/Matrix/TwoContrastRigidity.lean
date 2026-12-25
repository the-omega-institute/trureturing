import D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.ULift
import Mathlib.Order.Lattice

/-! Source-bound audits of the tables and the ordering tested by the contrasts. -/

open _root_.D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity

noncomputable section

universe u v

private instance liftedIntOrder : IsStrictOrderedRing (ULift.{v} ℤ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

private abbrev Test := ULift.{u} (Fin 5)
private abbrev Z := ULift.{v} ℤ

private def testEmbedding : Fin 5 ↪ Test.{u} :=
  ⟨ULift.up, ULift.up_injective⟩

private def idTable (x y : Test.{u}) : Z.{v} := if x = y then 1 else 0

private theorem idForm : ColumnForm (idTable.{u,v}) := by
  refine ⟨0, 1, ?_, ?_, ?_⟩
  · exact show (0 : ℤ) < 1 by decide
  · intro x
    simp [idTable]
  · intro x y h
    simp [idTable, h]

private def markedDiag (x y : Test.{u}) : Z.{v} :=
  if x = ⟨0⟩ ∧ y = ⟨0⟩ then 1 else 0

private theorem markedFlat : ColumnFlat (markedDiag.{u,v}) := by
  intro t x y hx hy
  have toZero (a : Test.{u}) (h : a ≠ t) : markedDiag a t = (0 : Z.{v}) := by
    unfold markedDiag
    split
    · next hs => exact (h (hs.1.trans hs.2.symm)).elim
    · rfl
  rw [toZero x hx,toZero y hy]

-- The table state and its type parameters legitimately use both universe levels.
set_option linter.checkUnivs false in
private abbrev TableParams := Σ _ : Type u, Type v
private abbrev Table (p : TableParams.{u,v}) := p.1 → p.1 → p.2
set_option linter.checkUnivs false in
private abbrev tableSig := signature TableParams.{u,v} Table Table

private def tableActual : Realization tableSig.{u,v} :=
  realize tableSig (fun _ _ M => M) (fun e => nomatch e)

private def diagonalRows : Realization tableSig.{u,v} :=
  realize tableSig (fun _ _ M x _ => M x x) (fun e => nomatch e)

private theorem tableChanges (_ : Unit) :
    ∃ (p : TableParams.{u,v}) (M N : Table p),
      tableActual.readout () p M ≠ tableActual.readout () p N := by
  refine ⟨⟨Test.{u},Z.{v}⟩, idTable, 0, ?_⟩
  intro h
  have he := congrFun (congrFun h (⟨0⟩ : Test.{u})) (⟨0⟩ : Test.{u})
  change (1 : Z.{v}) = 0 at he
  exact one_ne_zero he

namespace OneOrder

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := tableSig.{u,v}
  Law W := ∀ {I : Type u} {K : Type v} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L R : I → I → K), Nonempty (Fin 5 ↪ I) →
      (Uniform L R ↔
        ColumnFlat (W.readout () ⟨I,K⟩ R) ∧ PairedGaps L)

private theorem bad : ¬ arena.{u,v}.Law diagonalRows.{u,v} := by
  intro h
  have hI : Nonempty (Fin 5 ↪ Test.{u}) := ⟨testEmbedding⟩
  have hgap := (uniform_iff idTable idTable hI).mp
    ((uniform_iff idTable idTable hI).mpr ⟨
      fun _ _ _ hx hy => by simp [idTable,hx,hy],
      fun _ _ hxy => by simp [idTable,hxy,hxy.symm]⟩)
  have good := (uniform_iff idTable markedDiag hI).mpr ⟨markedFlat,hgap.2⟩
  have hbad := (h idTable markedDiag hI).mp good
  have he := hbad.1 ⟨2⟩ ⟨0⟩ ⟨1⟩ (by decide) (by decide)
  change (1 : Z.{v}) = 0 at he
  exact one_ne_zero he

def source : Registration arena.{u,v} (type_of% @uniform_iff.{u,v}) where
  actual := tableActual
  bridge := Iff.rfl
  variation := ⟨uniform_iff, diagonalRows, bad⟩
  sensitivity := sensitivity arena.Law tableActual diagonalRows bad
  dependence := tableChanges

set_option linter.checkUnivs false in
def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_iff.{u,v}) (Realization tableSig.{u,v}) Unit Unit where
  unitName := .str ``uniform_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSig.{u,v} (fun _ _ M => M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneOrder

namespace Both

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := tableSig.{u,v}
  Law W := ∀ {I : Type u} {K : Type v} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L R : I → I → K), Nonempty (Fin 5 ↪ I) →
      (Uniform L R ∧
        Uniform R L ↔
        ColumnForm L ∧ ColumnForm (W.readout () ⟨I,K⟩ R))

private theorem bad : ¬ arena.{u,v}.Law diagonalRows.{u,v} := by
  intro h
  have hI : Nonempty (Fin 5 ↪ Test.{u}) := ⟨testEmbedding⟩
  have hgood := (both_orders_iff idTable idTable hI).mpr ⟨idForm,idForm⟩
  obtain ⟨b,s,hs,hd,ho⟩ := ((h idTable idTable hI).mp hgood).2
  have he := hd ⟨0⟩
  have hf := ho ⟨1⟩ ⟨0⟩ (by decide)
  change (1 : Z.{v}) = b ⟨0⟩ + s at he
  change (1 : Z.{v}) = b ⟨0⟩ at hf
  have hz : s = 0 := by linarith
  exact (ne_of_gt hs) hz

def source : Registration arena.{u,v} (type_of% @both_orders_iff.{u,v}) where
  actual := tableActual
  bridge := Iff.rfl
  variation := ⟨both_orders_iff, diagonalRows, bad⟩
  sensitivity := sensitivity arena.Law tableActual diagonalRows bad
  dependence := tableChanges

set_option linter.checkUnivs false in
def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@both_orders_iff.{u,v}) (Realization tableSig.{u,v}) Unit Unit where
  unitName := .str ``both_orders_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSig.{u,v} (fun _ _ M => M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Both

namespace Six

private abbrev sig := signature Unit (fun _ => Fin 6) (fun _ => Fin 6)

private def actual : Realization sig := realize sig (fun _ _ i => i) (fun e => nomatch e)

private def rejected : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law W := ∀ {I : Type u} {K : Type v} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (L R : I → I → K) (x y w t z : I),
    ((∃ i, |firstAt L R t (orderings x y w (W.readout () () i))| ≠
      |secondAt L R z (orderings x y w i)|) → (successful L R x y w t z).card ≤ 5) ∧
    ((successful L R x y w t z).card = 6 ↔ ∀ i,
      firstAt L R t (orderings x y w i) + secondAt L R z (orderings x y w i) = 0 ∧
      0 < firstAt L R t (orderings x y w i))

private def gapTable (x y : Test.{u}) : Z.{v} :=
  if x = y then 0 else if (x = ⟨0⟩ ∧ y = ⟨1⟩) ∨ (x = ⟨1⟩ ∧ y = ⟨0⟩)
    then -2 else -1

private theorem bad : ¬ arena.{u,v}.Law rejected := by
  classical
  intro h
  let L : Test.{u} → Test.{u} → Z.{v} := gapTable
  let R : Test.{u} → Test.{u} → Z.{v} := 0
  let x : Test.{u} := ⟨0⟩
  let y : Test.{u} := ⟨1⟩
  let w : Test.{u} := ⟨2⟩
  let t : Test.{u} := ⟨3⟩
  let z : Test.{u} := ⟨4⟩
  have neq : |firstAt L R t (orderings x y w 0)| ≠ |secondAt L R z (orderings x y w 2)| := by
    decide
  have hc := (h L R x y w t z).1 ⟨2,neq⟩
  have good (i : Fin 6) : Good (firstAt L R t (orderings x y w i))
      (secondAt L R z (orderings x y w i)) := by
    fin_cases i <;> unfold Good <;> decide
  have hu : successful L R x y w t z = Finset.univ := by
    unfold successful
    exact Finset.filter_true_of_mem (fun i _ => good i)
  rw [hu, Finset.card_univ, Fintype.card_fin] at hc
  omega

def source : Registration arena.{u,v} (type_of% @six_orderings.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨six_orderings, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro ⟨⟩
    exact ⟨(), 0, 1, by change (0 : Fin 6) ≠ 1; decide⟩

set_option linter.checkUnivs false in
def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@six_orderings.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``six_orderings "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ i => i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "domain", "arg", "body", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Six

end
end Reg.D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity
