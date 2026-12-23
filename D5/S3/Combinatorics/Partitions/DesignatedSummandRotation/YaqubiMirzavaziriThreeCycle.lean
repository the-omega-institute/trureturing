/- GID: D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A weighted column rotation gives three equal statistic fibers on marked tuples. -/

import Lean.Elab.Tactic.Omega
import D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.MarkedPartitionDecomposition
import D5.S3.Combinatorics.Partitions.DesignatedSummands
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Daniel Yaqubi and Madjid Mirzavaziri, *Partitions with designated summands: k-tuples
and their congruences* (arXiv:2611.05623v2, §6, Problem 6.5). Using Hao's marked-partition
bijection (arXiv:2103.02135v1, Lemma 3.1) on the last component, rotate the three columns
of marked partitions and auxiliary Young diagrams to shift the weighted size by one modulo three. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.DesignatedSummandRotation

namespace MarkedTupleResidueRotation

private theorem residue_cases (r : ZMod 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  have hlt : r.val < 3 := r.val_lt
  have hval : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
  rw [← ZMod.natCast_zmod_val r]
  rcases hval with h | h | h <;> rw [h] <;> decide

/-- Restrict a permutation that advances the statistic by one to adjacent fibers. -/
private def adjacentFiberEquiv {X : Type*} (T : Equiv.Perm X) (s : X → ZMod 3)
    (hstep : ∀ x, s (T x) = s x + 1) (r : ZMod 3) :
    {x : X // s x = r} ≃ {x : X // s x = r + 1} :=
  T.subtypeEquiv fun x => by
    rw [hstep x]
    constructor
    · intro hx
      exact congrArg (fun a : ZMod 3 => a + 1) hx
    · intro hx
      exact add_right_cancel hx

/-- A permutation that advances the statistic by one makes all three fibers equinumerous. -/
private theorem card_fibers_eq {X : Type*} [Fintype X] (T : Equiv.Perm X) (s : X → ZMod 3)
    (hstep : ∀ x, s (T x) = s x + 1) (r q : ZMod 3) :
    Fintype.card {x : X // s x = r} = Fintype.card {x : X // s x = q} := by
  let count (a : ZMod 3) := Fintype.card {x : X // s x = a}
  have step (a : ZMod 3) : count a = count (a + 1) :=
    Fintype.card_congr (adjacentFiberEquiv T s hstep a)
  have zero_to_one : count 0 = count 1 := by
    simpa only [zero_add] using step 0
  have one_to_two : count 1 = count 2 := by
    simpa only [one_add_one_eq_two] using step 1
  have from_zero (a : ZMod 3) : count 0 = count a := by
    rcases residue_cases a with rfl | rfl | rfl
    · rfl
    · exact zero_to_one
    · exact zero_to_one.trans one_to_two
  exact (from_zero r).symm.trans (from_zero q)

/-- A map whose third iterate is the identity has its second iterate as inverse. -/
private def permOfCube {X : Type*} (T : X → X) (hcube : ∀ x, T (T (T x)) = x) : Equiv.Perm X where
  toFun := T
  invFun x := T (T x)
  left_inv := hcube
  right_inv := hcube

/-- Right rotation puts the old columns 2, 0, 1 in the new positions 0, 1, 2. -/
private def rotateRight {α : Type*} (columns : α × α × α) : α × α × α :=
  (columns.2.2, columns.1, columns.2.1)

private theorem rotateRight_three {α : Type*} (columns : α × α × α) :
    (rotateRight^[3]) columns = columns := by
  rcases columns with ⟨a, b, c⟩
  rfl

private def totalWeight {α : Type*} (weight : α → ZMod 3) (columns : α × α × α) : ZMod 3 :=
  weight columns.1 + weight columns.2.1 + weight columns.2.2

private def residueStatistic {α : Type*} (weight : α → ZMod 3) (columns : α × α × α) : ZMod 3 :=
  weight columns.2.1 + 2 * weight columns.2.2

private theorem totalWeight_rotateRight {α : Type*} (weight : α → ZMod 3) (columns : α × α × α) :
    totalWeight weight (rotateRight columns) = totalWeight weight columns := by
  change weight columns.2.2 + weight columns.1 + weight columns.2.1 =
    weight columns.1 + weight columns.2.1 + weight columns.2.2
  ac_rfl

private theorem statistic_rotateRight {α : Type*} (weight : α → ZMod 3) (columns : α × α × α) :
    residueStatistic weight (rotateRight columns) =
      residueStatistic weight columns + totalWeight weight columns := by
  rcases columns with ⟨a, b, c⟩
  change weight a + 2 * weight b =
    (weight b + 2 * weight c) + (weight a + weight b + weight c)
  calc
    weight a + 2 * weight b = (weight a + 2 * weight b) + 3 * weight c := by
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
    _ = _ := by ring

/-- Each turn adds the same total weight, so the shift after `n` turns is `n * W`. -/
private theorem statistic_iterate_rotateRight {α : Type*} (weight : α → ZMod 3)
    (columns : α × α × α) (n : ℕ) :
    residueStatistic weight ((rotateRight^[n]) columns) =
      residueStatistic weight columns + (n : ZMod 3) * totalWeight weight columns := by
  induction n generalizing columns with
  | zero => simp [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, statistic_rotateRight, totalWeight_rotateRight,
      Nat.cast_succ, add_mul, one_mul]
    ac_rfl

private theorem nonzero_mul_self (w : ZMod 3) (hw : w ≠ 0) : w * w = 1 := by
  rcases residue_cases w with rfl | rfl | rfl
  · exact (hw rfl).elim
  · decide
  · decide

/-- Rotate by the least natural representative of the nonzero total weight. -/
private theorem statistic_rotateRight_totalWeight {α : Type*} (weight : α → ZMod 3)
    (columns : α × α × α) (hweight : totalWeight weight columns ≠ 0) :
    residueStatistic weight ((rotateRight^[(totalWeight weight columns).val]) columns) =
      residueStatistic weight columns + 1 := by
  rw [statistic_iterate_rotateRight, ZMod.natCast_zmod_val, nonzero_mul_self _ hweight]

end MarkedTupleResidueRotation

namespace MarkedTupleOriginalIndex

open D5.S3.Combinatorics.Partitions.DesignatedSummands (MarkedPartition MarkedTuple)
open scoped BigOperators

private abbrev SizedPartition := Σ m : ℕ, MarkedPartition m

/-- A marked partition at each original index, with total size `N`. -/
private abbrev SizedTuple (k N : ℕ) :=
  {f : Fin k → SizedPartition // (∑ i : Fin k, (f i).1) = N}

private def toSizedTuple {k N : ℕ} (x : MarkedTuple k N) : SizedTuple k N := by
  rcases x with ⟨degrees, parts⟩
  refine ⟨fun i => ⟨degrees.val i.val, parts ⟨i.val, Finset.mem_range.mpr i.isLt⟩⟩, ?_⟩
  exact (Fin.sum_univ_eq_sum_range (fun a => degrees.val a) k).trans
    (Finset.mem_finsuppAntidiag.mp degrees.property).1

private theorem toSizedTuple_injective {k N : ℕ} :
    Function.Injective (@toSizedTuple k N) := by
  rintro ⟨leftDegrees, leftParts⟩ ⟨rightDegrees, rightParts⟩ h
  have component_eq (i : Fin k) :
      (⟨leftDegrees.val i.val, leftParts ⟨i.val, Finset.mem_range.mpr i.isLt⟩⟩ :
        SizedPartition) =
      ⟨rightDegrees.val i.val, rightParts ⟨i.val, Finset.mem_range.mpr i.isLt⟩⟩ :=
    congrArg (fun f : SizedTuple k N => f.val i) h
  have degrees_eq : leftDegrees = rightDegrees := by
    apply Subtype.ext
    apply Finsupp.ext
    intro a
    by_cases ha : a < k
    · exact congrArg Sigma.fst (component_eq ⟨a, ha⟩)
    · have zeroOutside (d : (Finset.range k).finsuppAntidiag N) : d.val a = 0 :=
        Finsupp.notMem_support_iff.mp fun hSupport =>
          ha (Finset.mem_range.mp ((Finset.mem_finsuppAntidiag.mp d.property).2 hSupport))
      exact (zeroOutside leftDegrees).trans (zeroOutside rightDegrees).symm
  subst rightDegrees
  have parts_eq : leftParts = rightParts := by
    funext i
    exact eq_of_heq
      (Sigma.mk.inj_iff.mp (component_eq ⟨i.val, Finset.mem_range.mp i.property⟩)).2
  subst rightParts
  rfl

/-- Reconstruct the original degree assignment by extending the sizes by zero. -/
private noncomputable def reconstruct {k N : ℕ} (f : SizedTuple k N) :
    {x : MarkedTuple k N // toSizedTuple x = f} := by
  let size (a : ℕ) : ℕ := if ha : a < k then (f.val ⟨a, ha⟩).1 else 0
  have size_mem (a : ℕ) (h : size a ≠ 0) : a ∈ Finset.range k := by
    by_cases ha : a < k
    · exact Finset.mem_range.mpr ha
    · exact (h (by simp only [size, dif_neg ha])).elim
  let degrees : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range k) size size_mem
  have degree_eq (i : Fin k) : degrees i.val = (f.val i).1 := by
    simp only [degrees, Finsupp.onFinset_apply, size, dif_pos i.isLt]
  have degree_sum : (∑ a ∈ Finset.range k, degrees a) = N := calc
    _ = ∑ i : Fin k, degrees i.val := (Fin.sum_univ_eq_sum_range (fun a => degrees a) k).symm
    _ = ∑ i : Fin k, (f.val i).1 := Finset.sum_congr rfl fun i _ => degree_eq i
    _ = N := f.property
  have degree_mem : degrees ∈ (Finset.range k).finsuppAntidiag N :=
    Finset.mem_finsuppAntidiag.mpr
      ⟨degree_sum, Finsupp.support_onFinset_subset (f := size) (hf := size_mem)⟩
  let parts (a : Finset.range k) : MarkedPartition (degrees a.val) :=
    let i : Fin k := ⟨a.val, Finset.mem_range.mp a.property⟩
    cast (congrArg MarkedPartition (degree_eq i).symm) (f.val i).2
  refine ⟨⟨⟨degrees, degree_mem⟩, parts⟩, ?_⟩
  apply Subtype.ext
  funext i
  change (⟨degrees i.val, parts ⟨i.val, Finset.mem_range.mpr i.isLt⟩⟩ : SizedPartition) =
    f.val i
  exact Sigma.ext (degree_eq i)
    (cast_heq (congrArg MarkedPartition (degree_eq i).symm) (f.val i).2)

/-- Convert a D5 marked tuple to its sized components in the original order. -/
private noncomputable def markedTupleEquiv (k N : ℕ) : MarkedTuple k N ≃ SizedTuple k N where
  toFun := toSizedTuple
  invFun f := (reconstruct f).val
  left_inv x := toSizedTuple_injective (reconstruct (toSizedTuple x)).property
  right_inv f := (reconstruct f).property

/-- Split the first `3 * j` indices into consecutive triples and keep the last index. -/
private def tripleIndexEquiv (j : ℕ) : Fin (3 * j + 1) ≃ (Fin j × Fin 3) ⊕ Unit :=
  (finCongr (congrArg (fun n => n + 1) (Nat.mul_comm 3 j))).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finOneEquiv))

/-- Sum the sizes over the triple coordinates and the final coordinate. -/
private theorem sum_sizes_reindex (j : ℕ) (f : Fin (3 * j + 1) → SizedPartition) :
    (∑ i : Fin (3 * j + 1), (f i).1) =
      (∑ a : Fin j, ∑ b : Fin 3, (f ((tripleIndexEquiv j).symm (.inl (a, b)))).1) +
        (f ((tripleIndexEquiv j).symm (.inr ()))).1 := by
  calc
    _ = ∑ i : (Fin j × Fin 3) ⊕ Unit, (f ((tripleIndexEquiv j).symm i)).1 :=
      (Equiv.sum_comp (tripleIndexEquiv j).symm (fun i => (f i).1)).symm
    _ = _ := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]

end MarkedTupleOriginalIndex

namespace MarkedTupleWeightedColumns

open scoped BigOperators
open MarkedTupleResidueRotation (rotateRight)

private abbrev Column (j : ℕ) (M E : Type*) := (Fin j → M) × E

private abbrev Columns (j : ℕ) (M E : Type*) := Column j M E × Column j M E × Column j M E

private abbrev Triples (j : ℕ) (M E : Type*) := (Fin j → M × M × M) × (E × E × E)

variable {j : ℕ} {M E R : Type*}

/-- Put the entries in position 0, 1 or 2 of all triples in the corresponding column. -/
private def groupColumns : Triples j M E ≃ Columns j M E where
  toFun rows :=
    ((fun i => (rows.1 i).1, rows.2.1),
      (fun i => (rows.1 i).2.1, rows.2.2.1),
      (fun i => (rows.1 i).2.2, rows.2.2.2))
  invFun columns :=
    (fun i => (columns.1.1 i, columns.2.1.1 i, columns.2.2.1 i),
      (columns.1.2, columns.2.1.2, columns.2.2.2))
  left_inv rows := by
    rcases rows with ⟨marked, a, b, c⟩
    rfl
  right_inv columns := by
    rcases columns with ⟨⟨marked₀, a⟩, ⟨marked₁, b⟩, ⟨marked₂, c⟩⟩
    rfl

variable [AddCommMonoid R]

/-- Exact weight of a column, in particular over ℕ or ℤ. -/
private def columnWeight (markedWeight : M → R) (auxWeight : E → R) (column : Column j M E) : R :=
  (∑ i : Fin j, markedWeight (column.1 i)) + auxWeight column.2

private def totalWeight (markedWeight : M → R) (auxWeight : E → R) (columns : Columns j M E) : R :=
  columnWeight markedWeight auxWeight columns.1 +
    columnWeight markedWeight auxWeight columns.2.1 +
    columnWeight markedWeight auxWeight columns.2.2

private theorem totalWeight_groupColumns (markedWeight : M → R) (auxWeight : E → R)
    (rows : Triples j M E) :
    totalWeight markedWeight auxWeight (groupColumns rows) =
      (∑ i : Fin j,
        (markedWeight (rows.1 i).1 + markedWeight (rows.1 i).2.1 + markedWeight (rows.1 i).2.2)) +
      (auxWeight rows.2.1 + auxWeight rows.2.2.1 + auxWeight rows.2.2.2) := by
  change ((∑ i : Fin j, markedWeight (rows.1 i).1) + auxWeight rows.2.1) +
    ((∑ i : Fin j, markedWeight (rows.1 i).2.1) + auxWeight rows.2.2.1) +
    ((∑ i : Fin j, markedWeight (rows.1 i).2.2) + auxWeight rows.2.2.2) = _
  simp only [Finset.sum_add_distrib]
  ac_rfl

private theorem totalWeight_rotateRight (markedWeight : M → R) (auxWeight : E → R)
    (columns : Columns j M E) :
    totalWeight markedWeight auxWeight (rotateRight columns) =
      totalWeight markedWeight auxWeight columns := by
  change columnWeight markedWeight auxWeight columns.2.2 +
    columnWeight markedWeight auxWeight columns.1 +
    columnWeight markedWeight auxWeight columns.2.1 =
    columnWeight markedWeight auxWeight columns.1 +
    columnWeight markedWeight auxWeight columns.2.1 +
    columnWeight markedWeight auxWeight columns.2.2
  ac_rfl

private theorem totalWeight_iterate_rotateRight (markedWeight : M → R) (auxWeight : E → R)
    (columns : Columns j M E) (n : ℕ) :
    totalWeight markedWeight auxWeight ((rotateRight^[n]) columns) =
      totalWeight markedWeight auxWeight columns := by
  induction n generalizing columns with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, totalWeight_rotateRight]

/-- The exact statistic whose reduction modulo three is used for the fibers. -/
private def statisticWeight (markedWeight : M → R) (auxWeight : E → R) (columns : Columns j M E) : R :=
  columnWeight markedWeight auxWeight columns.2.1 +
    2 • columnWeight markedWeight auxWeight columns.2.2

private def columnResidueStatistic (markedWeight : M → R) (auxWeight : E → R) (residue : R →+ ZMod 3)
    (columns : Columns j M E) : ZMod 3 :=
  MarkedTupleResidueRotation.residueStatistic
    (fun column => residue (columnWeight markedWeight auxWeight column)) columns

private theorem statistic_eq_residue (markedWeight : M → R) (auxWeight : E → R) (residue : R →+ ZMod 3)
    (columns : Columns j M E) :
    columnResidueStatistic markedWeight auxWeight residue columns =
      residue (statisticWeight markedWeight auxWeight columns) := by
  simp only [columnResidueStatistic, MarkedTupleResidueRotation.residueStatistic, statisticWeight, map_add,
    two_nsmul, two_mul]

private theorem totalWeight_eq_residue (markedWeight : M → R) (auxWeight : E → R)
    (residue : R →+ ZMod 3) (columns : Columns j M E) :
    MarkedTupleResidueRotation.totalWeight
        (fun column => residue (columnWeight markedWeight auxWeight column)) columns =
      residue (totalWeight markedWeight auxWeight columns) := by
  simp only [MarkedTupleResidueRotation.totalWeight, totalWeight, map_add]

private abbrev WeightFiber (j : ℕ) (markedWeight : M → R) (auxWeight : E → R) (W : R) :=
  {columns : Columns j M E // totalWeight markedWeight auxWeight columns = W}

variable {markedWeight : M → R} {auxWeight : E → R} {W : R}

/-- Rotate right by the least natural representative of the residue of the exact weight. -/
private def rotateColumns (residue : R →+ ZMod 3) (x : WeightFiber j markedWeight auxWeight W) :
    WeightFiber j markedWeight auxWeight W :=
  ⟨(rotateRight^[(residue W).val]) x.val,
    (totalWeight_iterate_rotateRight markedWeight auxWeight x.val _).trans x.property⟩

private theorem rotate_cube (residue : R →+ ZMod 3) (x : WeightFiber j markedWeight auxWeight W) :
    rotateColumns residue (rotateColumns residue (rotateColumns residue x)) = x := by
  apply Subtype.ext
  change ((rotateRight^[(residue W).val])^[3]) x.val = x.val
  have fullTurn : (rotateRight^[3] : Columns j M E → Columns j M E) = id :=
    funext fun columns => MarkedTupleResidueRotation.rotateRight_three columns
  rw [← Function.iterate_mul, Nat.mul_comm (residue W).val 3, Function.iterate_mul]
  simp only [fullTurn, Function.iterate_id, id_eq]

private theorem statistic_rotate (residue : R →+ ZMod 3) (hW : residue W ≠ 0)
    (x : WeightFiber j markedWeight auxWeight W) :
    columnResidueStatistic markedWeight auxWeight residue (rotateColumns residue x).val =
      columnResidueStatistic markedWeight auxWeight residue x.val + 1 := by
  let weight : Column j M E → ZMod 3 := fun c => residue (columnWeight markedWeight auxWeight c)
  have htotal : MarkedTupleResidueRotation.totalWeight weight x.val = residue W :=
    (totalWeight_eq_residue markedWeight auxWeight residue x.val).trans
      (congrArg (fun w => residue w) x.property)
  have hnonzero : MarkedTupleResidueRotation.totalWeight weight x.val ≠ 0 := by
    rwa [htotal]
  change MarkedTupleResidueRotation.residueStatistic weight ((rotateRight^[(residue W).val]) x.val) =
    MarkedTupleResidueRotation.residueStatistic weight x.val + 1
  simpa only [htotal] using
    MarkedTupleResidueRotation.statistic_rotateRight_totalWeight weight x.val hnonzero

private def rotatePerm (residue : R →+ ZMod 3) : Equiv.Perm (WeightFiber j markedWeight auxWeight W) :=
  MarkedTupleResidueRotation.permOfCube (rotateColumns residue) (rotate_cube residue)

end MarkedTupleWeightedColumns

namespace MarkedTupleAuxFiber

open MarkedTupleResidueRotation (rotateRight)
open MarkedTupleWeightedColumns (Columns WeightFiber columnResidueStatistic)

variable {j : ℕ} {M E : Type*}

/-- The sum of the three auxiliary diagram weights. -/
private def auxTotal (auxWeight : E → ℤ) (columns : Columns j M E) : ℤ :=
  auxWeight columns.1.2 + auxWeight columns.2.1.2 + auxWeight columns.2.2.2

private theorem auxTotal_rotateRight (auxWeight : E → ℤ) (columns : Columns j M E) :
    auxTotal auxWeight (rotateRight columns) = auxTotal auxWeight columns := by
  change auxWeight columns.2.2.2 + auxWeight columns.1.2 + auxWeight columns.2.1.2 =
    auxWeight columns.1.2 + auxWeight columns.2.1.2 + auxWeight columns.2.2.2
  ac_rfl

private theorem auxTotal_iterate_rotateRight (auxWeight : E → ℤ) (columns : Columns j M E) (n : ℕ) :
    auxTotal auxWeight ((rotateRight^[n]) columns) = auxTotal auxWeight columns := by
  induction n generalizing columns with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, auxTotal_rotateRight]

/-- Columns of exact mobile weight `W` and exact auxiliary weight `U`. -/
private abbrev AuxFiber (j : ℕ) (markedWeight : M → ℤ) (auxWeight : E → ℤ) (W U : ℤ) :=
  {x : WeightFiber j markedWeight auxWeight W // auxTotal auxWeight x.val = U}

variable {markedWeight : M → ℤ} {auxWeight : E → ℤ} {W U : ℤ}

/-- Restrict the weighted rotation to a fixed auxiliary total. -/
private def rotatePerm : Equiv.Perm (AuxFiber j markedWeight auxWeight W U) :=
  (MarkedTupleWeightedColumns.rotatePerm (Int.castAddHom (ZMod 3))).subtypeEquiv
    (p := fun x => auxTotal auxWeight x.val = U)
    (q := fun x => auxTotal auxWeight x.val = U) fun x => by
      change auxTotal auxWeight x.val = U ↔
        auxTotal auxWeight ((rotateRight^[((W : ZMod 3).val)]) x.val) = U
      rw [auxTotal_iterate_rotateRight]

@[simp] private theorem rotatePerm_val (x : AuxFiber j markedWeight auxWeight W U) :
    (rotatePerm x).val =
      MarkedTupleWeightedColumns.rotateColumns (Int.castAddHom (ZMod 3)) x.val :=
  rfl

private theorem rotate_cube (x : AuxFiber j markedWeight auxWeight W U) :
    rotatePerm (rotatePerm (rotatePerm x)) = x := by
  apply Subtype.ext
  simp only [rotatePerm_val]
  exact MarkedTupleWeightedColumns.rotate_cube (Int.castAddHom (ZMod 3)) x.val

private theorem statistic_rotate (hW : (W : ZMod 3) ≠ 0) (x : AuxFiber j markedWeight auxWeight W U) :
    columnResidueStatistic markedWeight auxWeight (Int.castAddHom (ZMod 3)) (rotatePerm x).val.val =
      columnResidueStatistic markedWeight auxWeight (Int.castAddHom (ZMod 3)) x.val.val + 1 := by
  rw [rotatePerm_val]
  exact MarkedTupleWeightedColumns.statistic_rotate (Int.castAddHom (ZMod 3)) hW x.val

/-- Rotate within each residual fiber with its two prescribed integer weights. -/
private def rotateSigma {R : Type*} (W U : R → ℤ) :
    Equiv.Perm (Σ r : R, AuxFiber j markedWeight auxWeight (W r) (U r)) :=
  Equiv.sigmaCongrRight fun _ => rotatePerm

end MarkedTupleAuxFiber

namespace YaqubiMirzavaziriThreeCycle

open D5.S3.Combinatorics.Partitions.DesignatedSummands (MarkedTuple)
open MarkedTupleHaoDecomposition (Decomposition coreWeight markedPartitionEquivDecomposition)
open MarkedTupleOriginalIndex (SizedPartition markedTupleEquiv tripleIndexEquiv sum_sizes_reindex)
open MarkedTupleWeightedColumns (Columns groupColumns totalWeight statisticWeight)
open MarkedTupleAuxFiber (AuxFiber rotateSigma)
open scoped BigOperators

noncomputable section

/-- The data of the final component that stay fixed under rotation. -/
private structure Residual where
  m : ℕ
  a : Fin (4 * m + 2 + 1)
  left_capacity : m ≤ a.val
  right_capacity : m ≤ 4 * m + 2 - a.val
  parts : Multiset ℕ
  parts_pos : ∀ p ∈ parts, 0 < p
  parts_dvd : ∀ p ∈ parts, 3 ∣ p
  parts_nodup : parts.Nodup

private def Residual.fixedWeight (r : Residual) : ℤ :=
  coreWeight r.m r.a.val + (r.parts.sum : ℤ)

private def Residual.mobileWeight (N : ℕ) (r : Residual) : ℤ :=
  (N : ℤ) - r.fixedWeight

private def Residual.auxiliaryWeight (r : Residual) : ℤ :=
  (r.m : ℤ) - r.fixedWeight

private def markedWeight (p : SizedPartition) : ℤ := p.1

private def diagramWeight (μ : YoungDiagram) : ℤ := 2 * (μ.card : ℤ)

private abbrev Diagrams := YoungDiagram × YoungDiagram × YoungDiagram

private def diagramTotal (ds : Diagrams) : ℤ :=
  diagramWeight ds.1 + diagramWeight ds.2.1 + diagramWeight ds.2.2

private abbrev DiagramFiber (r : Residual) :=
  {ds : Diagrams // diagramTotal ds = r.auxiliaryWeight}

private def residualOf {m : ℕ} (d : Decomposition m) : Residual where
  m := m
  a := d.a
  left_capacity := d.left_capacity
  right_capacity := d.right_capacity
  parts := d.residual
  parts_pos := d.residual_pos
  parts_dvd := d.residual_dvd
  parts_nodup := d.residual_nodup

private def decompositionOf (r : Residual) (ds : DiagramFiber r) : Decomposition r.m where
  a := r.a
  first := ds.val.1
  second := ds.val.2.1
  third := ds.val.2.2
  residual := r.parts
  left_capacity := r.left_capacity
  right_capacity := r.right_capacity
  residual_pos := r.parts_pos
  residual_dvd := r.parts_dvd
  residual_nodup := r.parts_nodup
  weight := by
    have h := ds.property
    simp only [diagramTotal, diagramWeight, Residual.auxiliaryWeight, Residual.fixedWeight] at h
    omega

private def decompositionEquiv :
    (Σ m : ℕ, Decomposition m) ≃ Σ r : Residual, DiagramFiber r where
  toFun := fun ⟨_, d⟩ => ⟨residualOf d, ⟨(d.first, d.second, d.third), by
    have h := d.weight
    simp only [diagramTotal, diagramWeight, Residual.auxiliaryWeight, Residual.fixedWeight,
      residualOf]
    omega⟩⟩
  invFun := fun ⟨r, ds⟩ => ⟨r.m, decompositionOf r ds⟩
  left_inv := by
    rintro ⟨m, d⟩
    cases d
    rfl
  right_inv := by
    rintro ⟨r, ⟨⟨a, b, c⟩, h⟩⟩
    cases r
    rfl

private def lastEquiv : SizedPartition ≃ Σ r : Residual, DiagramFiber r :=
  (Equiv.sigmaCongrRight markedPartitionEquivDecomposition).trans decompositionEquiv

private abbrev MarkedRows (j : ℕ) :=
  Fin j → SizedPartition × SizedPartition × SizedPartition

private def rowsEquiv (j : ℕ) :
    (Fin (3 * j + 1) → SizedPartition) ≃ MarkedRows j × SizedPartition where
  toFun f :=
    let e := (tripleIndexEquiv j).symm
    (fun i => (f (e (.inl (i, 0))), f (e (.inl (i, 1))), f (e (.inl (i, 2)))),
      f (e (.inr ())))
  invFun rows i :=
    match tripleIndexEquiv j i with
    | .inl (a, b) =>
      Fin.cases (rows.1 a).1 (Fin.cases (rows.1 a).2.1 (fun _ => (rows.1 a).2.2)) b
    | .inr _ => rows.2
  left_inv f := by
    funext i
    generalize hi : tripleIndexEquiv j i = b
    have he := (tripleIndexEquiv j).symm_apply_apply i
    rw [hi] at he
    cases b with
    | inl b =>
      rcases b with ⟨a, c⟩
      simp only [hi]
      fin_cases c <;> exact congrArg f he
    | inr u =>
      cases u
      simp only [hi]
      exact congrArg f he
  right_inv rows := by
    apply Prod.ext
    · funext a
      change (_, _, _) = rows.1 a
      simp only [Equiv.apply_symm_apply]
      rfl
    · change (match tripleIndexEquiv j ((tripleIndexEquiv j).symm (.inr ())) with
        | .inl (a, b) =>
          Fin.cases (rows.1 a).1 (Fin.cases (rows.1 a).2.1 (fun _ => (rows.1 a).2.2)) b
        | .inr _ => rows.2) = rows.2
      rw [Equiv.apply_symm_apply]

private abbrev Layout (j : ℕ) := MarkedRows j × (Σ r : Residual, DiagramFiber r)

private def layoutEquiv (j : ℕ) : (Fin (3 * j + 1) → SizedPartition) ≃ Layout j :=
  (rowsEquiv j).trans (Equiv.prodCongr (Equiv.refl _) lastEquiv)

private def layoutSize {j : ℕ} (x : Layout j) : ℕ :=
  (∑ i : Fin j, ((x.1 i).1.1 + (x.1 i).2.1.1 + (x.1 i).2.2.1)) + x.2.1.m

private theorem layoutEquiv_size (j : ℕ) (f : Fin (3 * j + 1) → SizedPartition) :
    (∑ i, (f i).1) = layoutSize (layoutEquiv j f) := by
  rw [sum_sizes_reindex]
  simp only [Fin.sum_univ_three]
  rfl

private def layoutColumns {j : ℕ} (x : Layout j) : Columns j SizedPartition YoungDiagram :=
  groupColumns (x.1, x.2.2.val)

private theorem layoutColumns_total {j : ℕ} (x : Layout j) :
    totalWeight markedWeight diagramWeight (layoutColumns x) =
      x.2.1.mobileWeight (layoutSize x) := by
  have h := x.2.2.property
  change diagramTotal x.2.2.val = x.2.1.auxiliaryWeight at h
  unfold layoutColumns
  rw [MarkedTupleWeightedColumns.totalWeight_groupColumns]
  simp only [layoutSize, Residual.mobileWeight, Residual.auxiliaryWeight,
    markedWeight, Nat.cast_add, Nat.cast_sum] at h ⊢
  change (∑ i : Fin j, (((x.1 i).1.1 : ℤ) + ((x.1 i).2.1.1 : ℤ) + ((x.1 i).2.2.1 : ℤ))) +
    diagramTotal x.2.2.val =
      (∑ i : Fin j, (((x.1 i).1.1 : ℤ) + ((x.1 i).2.1.1 : ℤ) + ((x.1 i).2.2.1 : ℤ))) +
      (x.2.1.m : ℤ) - x.2.1.fixedWeight
  omega

/-- The mobile and auxiliary totals are prescribed after fixing the residual data. -/
private abbrev ColumnFiber (j N : ℕ) :=
  Σ r : Residual, AuxFiber j markedWeight diagramWeight (r.mobileWeight N) r.auxiliaryWeight

private def encodeLayout {j N : ℕ} (x : {x : Layout j // layoutSize x = N}) :
    ColumnFiber j N :=
  ⟨x.val.2.1, ⟨⟨layoutColumns x.val, by rw [layoutColumns_total, x.property]⟩,
    x.val.2.2.property⟩⟩

private def layoutOfColumns {j N : ℕ} (y : ColumnFiber j N) : Layout j :=
  let rows := groupColumns.symm y.2.val.val
  (rows.1, ⟨y.1, ⟨rows.2, y.2.property⟩⟩)

private theorem layoutOfColumns_columns {j N : ℕ} (y : ColumnFiber j N) :
    layoutColumns (layoutOfColumns y) = y.2.val.val :=
  groupColumns.apply_symm_apply y.2.val.val

private def decodeLayout {j N : ℕ} (y : ColumnFiber j N) :
    {x : Layout j // layoutSize x = N} := by
  refine ⟨layoutOfColumns y, ?_⟩
  have h := layoutColumns_total (layoutOfColumns y)
  rw [layoutOfColumns_columns, y.2.val.property] at h
  change y.1.mobileWeight N = y.1.mobileWeight (layoutSize (layoutOfColumns y)) at h
  unfold Residual.mobileWeight at h
  omega

private def layoutFiberEquiv (j N : ℕ) :
    {x : Layout j // layoutSize x = N} ≃ ColumnFiber j N where
  toFun := encodeLayout
  invFun := decodeLayout
  left_inv := by
    rintro ⟨⟨rows, ⟨r, ⟨ds, hds⟩⟩⟩, h⟩
    apply Subtype.ext
    simp only [decodeLayout, layoutOfColumns, encodeLayout, layoutColumns, Equiv.symm_apply_apply]
  right_inv y := by
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    apply Subtype.ext
    exact layoutOfColumns_columns y

/-- Decompose the last component and transpose the triples into columns.
The inverse transposes back, reconstructs the last marked partition and then
restores the original D5 tuple coordinates. -/
private def markedTupleColumnEquiv (j N : ℕ) : MarkedTuple (3 * j + 1) N ≃ ColumnFiber j N :=
  (markedTupleEquiv (3 * j + 1) N).trans
    (((layoutEquiv j).subtypeEquiv (fun f => by rw [layoutEquiv_size j f])).trans
      (layoutFiberEquiv j N))

/-- The fixed weight has residue zero or one, so the mobile weight at total
size three times n plus two has nonzero residue. -/
private theorem Residual.mobileWeight_ne_zero (r : Residual) (n : ℕ) :
    (r.mobileWeight (3 * n + 2) : ZMod 3) ≠ 0 := by
  obtain ⟨k, hk⟩ := Multiset.dvd_sum r.parts_dvd
  have hparts : (r.parts.sum : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
  have hcore : coreWeight r.m r.a.val % 3 = 0 ∨ coreWeight r.m r.a.val % 3 = 1 :=
    MarkedTupleBetaCharge.charge_mod_three ((r.a.val : ℤ) - ((2 * r.m + 1 : ℕ) : ℤ))
  intro h
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h
  simp only [Residual.mobileWeight, Residual.fixedWeight, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hl
  rcases hcore with h₀ | h₁ <;> omega

/-- Rotate each triple to the right by the least representative of the residue
of the mobile weight, then reconstruct the tuple. -/
def rotate {j N : ℕ} : Equiv.Perm (MarkedTuple (3 * j + 1) N) :=
  (markedTupleColumnEquiv j N).symm.permCongr
    (rotateSigma (fun r => r.mobileWeight N) Residual.auxiliaryWeight)

private theorem equiv_rotate {j N : ℕ} (x : MarkedTuple (3 * j + 1) N) :
    markedTupleColumnEquiv j N (rotate x) =
      rotateSigma (fun r => r.mobileWeight N) Residual.auxiliaryWeight
        (markedTupleColumnEquiv j N x) :=
  (markedTupleColumnEquiv j N).apply_symm_apply _

private theorem rotate_cube {j N : ℕ} (x : MarkedTuple (3 * j + 1) N) :
    rotate (rotate (rotate x)) = x := by
  apply (markedTupleColumnEquiv j N).injective
  simp only [equiv_rotate]
  generalize markedTupleColumnEquiv j N x = y
  rcases y with ⟨r, columns⟩
  exact congrArg (Sigma.mk r) (MarkedTupleAuxFiber.rotate_cube columns)

/-- The cell count of column 1 plus twice the cell count of column 2, with
zero-based column indices. Each auxiliary diagram contributes twice its card. -/
def statistic {j N : ℕ} (x : MarkedTuple (3 * j + 1) N) : ℕ :=
  statisticWeight (fun p : SizedPartition => p.1) (fun μ : YoungDiagram => 2 * μ.card)
    (markedTupleColumnEquiv j N x).2.val.val

private theorem cast_columnWeight {j : ℕ}
    (c : MarkedTupleWeightedColumns.Column j SizedPartition YoungDiagram) :
    ((MarkedTupleWeightedColumns.columnWeight (fun p => p.1) (fun μ => 2 * μ.card) c : ℕ) : ℤ) =
      MarkedTupleWeightedColumns.columnWeight markedWeight diagramWeight c := by
  simp only [MarkedTupleWeightedColumns.columnWeight, markedWeight, diagramWeight,
    Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]

private theorem cast_statistic {j N : ℕ} (x : MarkedTuple (3 * j + 1) N) :
    (statistic x : ZMod 3) =
      MarkedTupleWeightedColumns.columnResidueStatistic markedWeight diagramWeight
        (Int.castAddHom (ZMod 3))
        (markedTupleColumnEquiv j N x).2.val.val := by
  rw [MarkedTupleWeightedColumns.statistic_eq_residue]
  have h : (statistic x : ℤ) =
      statisticWeight markedWeight diagramWeight (markedTupleColumnEquiv j N x).2.val.val := by
    simp only [statistic, statisticWeight, two_nsmul, Nat.cast_add, cast_columnWeight]
  change (statistic x : ZMod 3) =
    ((statisticWeight markedWeight diagramWeight (markedTupleColumnEquiv j N x).2.val.val : ℤ) :
      ZMod 3)
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod 3)) h

private theorem statistic_rotate {j n : ℕ} (x : MarkedTuple (3 * j + 1) (3 * n + 2)) :
    (statistic (rotate x) : ZMod 3) = (statistic x : ZMod 3) + 1 := by
  rw [cast_statistic, cast_statistic, equiv_rotate]
  generalize markedTupleColumnEquiv j (3 * n + 2) x = y
  rcases y with ⟨r, columns⟩
  exact MarkedTupleAuxFiber.statistic_rotate (r.mobileWeight_ne_zero n) columns

/-- The column rotation cubes to the identity, advances the natural statistic by one modulo
three, and gives equal cardinalities for every pair of residue fibers. -/
theorem result (j n : ℕ) :
    (∀ x : MarkedTuple (3 * j + 1) (3 * n + 2), rotate (rotate (rotate x)) = x) ∧
    (∀ x : MarkedTuple (3 * j + 1) (3 * n + 2),
      (statistic (rotate x) : ZMod 3) = (statistic x : ZMod 3) + 1) ∧
    ∀ a b : ZMod 3,
      Fintype.card {x : MarkedTuple (3 * j + 1) (3 * n + 2) // (statistic x : ZMod 3) = a} =
      Fintype.card {x : MarkedTuple (3 * j + 1) (3 * n + 2) // (statistic x : ZMod 3) = b} := by
  refine ⟨rotate_cube (j := j) (N := 3 * n + 2), statistic_rotate (j := j) (n := n), ?_⟩
  intro a b
  exact MarkedTupleResidueRotation.card_fibers_eq rotate (fun x => (statistic x : ZMod 3))
    statistic_rotate a b

end

end YaqubiMirzavaziriThreeCycle

end D5.S3.Combinatorics.Partitions.DesignatedSummandRotation
