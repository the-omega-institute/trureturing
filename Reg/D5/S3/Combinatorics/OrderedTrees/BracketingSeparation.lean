import D5.S3.Combinatorics.OrderedTrees.BracketingSeparation
import Mathlib.Algebra.Free
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.WithOne.Defs
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The bracketing whose product is read at the separating input, and the number of factors that
sets the Catalan count. -/

namespace Reg.D5.S3.Combinatorics.OrderedTrees.BracketingSeparation

open _root_.D5.S3.Combinatorics.OrderedTrees.BracketingSeparation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit BinaryTree

noncomputable section

universe u

/-- The free nonassociative operation on one generator, with an identity adjoined. -/
private abbrev Free : Type u := ULift.{u} (WithOne (FreeMagma Unit))

private def gen : Free.{u} := ⟨((FreeMagma.of () : FreeMagma Unit) : WithOne (FreeMagma Unit))⟩

private theorem gen_nonassoc : gen.{u} * gen * gen ≠ gen * (gen * gen) := by
  intro h
  have h' := WithOne.coe_injective (congrArg ULift.down h)
  injection h' with h₁
  injection h₁

private theorem gen_ne : gen.{u} ≠ gen * gen * gen := by
  intro h
  have h' := WithOne.coe_injective (congrArg ULift.down h)
  injection h'

private abbrev treeSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => BinaryTree Unit) (fun _ => BinaryTree Unit)

private def actualTree : Realization treeSignature :=
  realize treeSignature (fun _ _ S => S) (fun e => nomatch e)

private def leafTree : Realization treeSignature :=
  realize treeSignature (fun _ _ _ => nil) (fun e => nomatch e)

private theorem tree_depends : ObservationalDependence treeSignature actualTree := by
  intro i
  refine ⟨(), nil, node () nil nil, ?_⟩
  change (nil : BinaryTree Unit) ≠ node () nil nil
  exact fun h => by injection h

private abbrev separationArena : Arena where
  signature := treeSignature
  Law R := ∀ {m : ℕ} {S T : BinaryTree Unit},
    S.numLeaves = m → T.numLeaves = m → S ≠ T →
    ∃ i j k : Fin m, i < j ∧ j < k ∧
      ((∀ (G : Type u) [MulOneClass G] (u v w : G),
          bracketedProduct (R.readout () () S) (tripleInput i j k u v w) = u * v * w ∧
          bracketedProduct T (tripleInput i j k u v w) = u * (v * w)) ∨
        (∀ (G : Type u) [MulOneClass G] (u v w : G),
          bracketedProduct S (tripleInput i j k u v w) = u * (v * w) ∧
          bracketedProduct T (tripleInput i j k u v w) = u * v * w))

private theorem leaf_rejected : ¬ separationArena.{u}.Law leafTree := by
  intro h
  obtain ⟨i, j, k, hij, hjk, hG⟩ := @h 3 (node () (node () nil nil) nil)
    (node () nil (node () nil nil)) rfl rfl (by simp)
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  obtain rfl : k = 2 := by omega
  rcases hG with h | h
  · exact gen_ne (h Free.{u} gen gen gen).1
  · exact gen_nonassoc (h Free.{u} gen gen gen).1

def separationFamily : Registration separationArena.{u}
    (type_of% @exists_positions_separating.{u}) where
  actual := actualTree
  bridge := Iff.rfl
  variation := ⟨@exists_positions_separating.{u}, leafTree, leaf_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ leaf_rejected
  dependence := tree_depends

private abbrev countSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actualCount : Realization countSignature :=
  realize countSignature (fun _ _ m => m) (fun e => nomatch e)

private def three : Realization countSignature :=
  realize countSignature (fun _ _ _ => 3) (fun e => nomatch e)

private theorem count_depends : ObservationalDependence countSignature actualCount := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev countArena : Arena where
  signature := countSignature
  Law R := ∀ (G : Type u) [MulOneClass G] {m : ℕ}, 1 ≤ m →
    ((∀ u v w : G, u * v * w = u * (v * w)) →
      {f : (Fin m → G) → G | ∃ T : BinaryTree Unit, T.numLeaves = m ∧
        bracketedProduct T = f}.ncard = 1) ∧
    ((∃ u v w : G, u * v * w ≠ u * (v * w)) →
      {f : (Fin m → G) → G | ∃ T : BinaryTree Unit, T.numLeaves = m ∧
        bracketedProduct T = f}.ncard = catalan (R.readout () () m - 1))

private theorem three_rejected : ¬ countArena.{u}.Law three := by
  intro h
  have hne : ∃ u v w : Free.{u}, u * v * w ≠ u * (v * w) := ⟨gen, gen, gen, gen_nonassoc⟩
  have h₁ := (h Free.{u} (m := 1) le_rfl).2 hne
  rw [(ncard_bracketedProduct Free.{u} (m := 1) le_rfl).2 hne] at h₁
  change catalan 0 = catalan 2 at h₁
  rw [catalan_zero, catalan_two] at h₁
  exact absurd h₁ (by decide)

def countFamily : Registration countArena.{u} (type_of% @ncard_bracketedProduct.{u}) where
  actual := actualCount
  bridge := Iff.rfl
  variation := ⟨@ncard_bracketedProduct.{u}, three, three_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ three_rejected
  dependence := count_depends

def separationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_positions_separating.{u}) (Realization treeSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.OrderedTrees.BracketingSeparation.exists_positions_separating.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.OrderedTrees.BracketingSeparation.separationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨separationArena.{u}⟩
  objectArena := .source ⟨separationArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source separationArena.{u} ⟨separationFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize treeSignature (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.OrderedTrees.BracketingSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_bracketedProduct.{u}) (Realization countSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.OrderedTrees.BracketingSeparation.ncard_bracketedProduct.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.OrderedTrees.BracketingSeparation.countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena.{u}⟩
  objectArena := .source ⟨countArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena.{u} ⟨countFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.OrderedTrees.BracketingSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.OrderedTrees.BracketingSeparation
