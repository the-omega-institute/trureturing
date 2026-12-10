/- GID: D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weight halving and signed charge conservation. -/

import D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedPartitions
import D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.WrightCorrespondence
import Mathlib.Data.Finset.Sum

/-! Theorem 5.1 on four rows of distinct parts and its transport to decorated designated odd partitions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel (OddSize)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.BinaryExpansion (PositivePart DistinctParts)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Wright (Configuration)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim (signedBlockWeight)
open Finset
open scoped BigOperators

abbrev OddRow := Finset OddSize
abbrev Block := Finset ℕ × Finset ℕ

private def measure {α : Type*} (f : α → ℤ) (s : Finset α) : ℤ := ∑ x ∈ s, f x

private def partWeight (s : DistinctParts) : ℤ := measure (fun d => d.val) s
private def oddWeight (s : OddRow) : ℤ := measure (fun d => d.val) s

private def joinRows {α β γ : Type*} (e : α ⊕ β ≃ γ) : Finset α × Finset β ≃ Finset γ :=
  Finset.sumEquiv.symm.toEquiv.trans e.finsetCongr

private theorem measure_joinRows {α β γ : Type*} (e : α ⊕ β ≃ γ) (f : γ → ℤ)
    (x : Finset α × Finset β) :
    measure f (joinRows e x) =
      measure (fun i => f (e (.inl i))) x.1 + measure (fun i => f (e (.inr i))) x.2 := by
  change (∑ i ∈ (x.1.disjSum x.2).map e.toEmbedding, f i) = _
  rw [Finset.sum_map, Finset.sum_disjSum]
  rfl

private theorem card_joinRows {α β γ : Type*} (e : α ⊕ β ≃ γ) (x : Finset α × Finset β) :
    (joinRows e x).card = x.1.card + x.2.card := by
  change ((x.1.disjSum x.2).map e.toEmbedding).card = _
  rw [Finset.card_map, Finset.card_disjSum]

private def posSucc : ℕ ≃ PositivePart where
  toFun n := ⟨n + 1, by omega⟩
  invFun n := n.val - 1
  left_inv n := by simp
  right_inv n := Subtype.ext (by have := n.property; dsimp; omega)

private def posParity : PositivePart ⊕ OddSize ≃ PositivePart where
  toFun
    | .inl n => ⟨2 * n.val, by have := n.property; omega⟩
    | .inr n => ⟨n.val, by have := n.property; omega⟩
  invFun n :=
    if he : n.val % 2 = 0 then .inl ⟨n.val / 2, by have := n.property; omega⟩
    else .inr ⟨n.val, by omega⟩
  left_inv := by
    rintro (n | n)
    · have he : 2 * n.val % 2 = 0 := by omega
      simp only [he, dite_eq_left]
      congr 1
      apply Subtype.ext
      dsimp
      omega
    · have he : ¬ n.val % 2 = 0 := by have := n.property; omega
      simp [he]
  right_inv n := by
    have hp := n.property
    by_cases he : n.val % 2 = 0
    · simp only [he, dite_eq_left]
      exact Subtype.ext (by dsimp; omega)
    · simp [he]

private def oddResidue : ℕ ⊕ ℕ ≃ OddSize where
  toFun
    | .inl n => ⟨4 * n + 1, by omega⟩
    | .inr n => ⟨4 * n + 3, by omega⟩
  invFun n := if n.val % 4 = 1 then .inl (n.val / 4) else .inr (n.val / 4)
  left_inv := by
    rintro (n | n)
    · have h : (4 * n + 1) % 4 = 1 := by omega
      have hdiv : (4 * n + 1) / 4 = n := by omega
      simp [h, hdiv]
    · have h : (4 * n + 3) % 4 ≠ 1 := by omega
      have hdiv : (4 * n + 3) / 4 = n := by omega
      simp [hdiv]
  right_inv n := by
    have ho := n.property
    by_cases hr : n.val % 4 = 1
    · simp only [hr, ite_true]
      exact Subtype.ext (by dsimp; omega)
    · simp only [hr, ite_false]
      exact Subtype.ext (by dsimp; omega)

private def oddIndex : ℕ ≃ OddSize where
  toFun n := ⟨2 * n + 1, by omega⟩
  invFun n := n.val / 2
  left_inv n := by dsimp; omega
  right_inv n := Subtype.ext (by have := n.property; dsimp; omega)

/-- Join doubled positive parts with an odd row. Its inverse halves the even parts. -/
private def parityRows : DistinctParts × OddRow ≃ DistinctParts := joinRows posParity

private theorem parityRows_weight (x : DistinctParts × OddRow) :
    partWeight (parityRows x) = 2 * partWeight x.1 + oddWeight x.2 := by
  rw [partWeight, parityRows, measure_joinRows]
  simp only [partWeight, oddWeight, measure, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => by
    change ((2 * i.val : ℕ) : ℤ) = 2 * (i.val : ℤ)
    simp)]
  rfl

/-- Join the rows with parts `4k+1` and `4k+3`. The inverse uses the remainder
modulo four and sends each part to its quotient by four. -/
private def residueRows : Block ≃ OddRow := joinRows oddResidue

private theorem residueRows_weight (x : Block) :
    oddWeight (residueRows x) =
      measure (fun n : ℕ => 4 * (n : ℤ) + 1) x.1 +
      measure (fun n : ℕ => 4 * (n : ℤ) + 3) x.2 := by
  rw [oddWeight, residueRows, measure_joinRows]
  simp [measure, oddResidue]

private theorem residueRows_card (x : Block) :
    (residueRows x).card = x.1.card + x.2.card := card_joinRows oddResidue x

/-- The parts `2k+1` obtained by halving a row of residue two modulo four. -/
private def halfOddRow : Finset ℕ ≃ OddRow := oddIndex.finsetCongr

private theorem halfOddRow_weight (s : Finset ℕ) :
    oddWeight (halfOddRow s) = measure (fun n : ℕ => 2 * (n : ℤ) + 1) s := by
  change (∑ n ∈ s.map oddIndex.toEmbedding, ((n.val : ℕ) : ℤ)) = _
  rw [Finset.sum_map]
  simp [measure, oddIndex]

@[simp] private theorem halfOddRow_card (s : Finset ℕ) :
    (halfOddRow s).card = s.card := Finset.card_map _

/-- The positive coordinates used for the halved offset-zero block. -/
private def positiveRow : Finset ℕ ≃ DistinctParts := posSucc.finsetCongr

private theorem positiveRow_weight (s : Finset ℕ) :
    partWeight (positiveRow s) = measure (fun n : ℕ => (n : ℤ) + 1) s := by
  change (∑ n ∈ s.map posSucc.toEmbedding, ((n.val : ℕ) : ℤ)) = _
  rw [Finset.sum_map]
  simp [measure, posSucc]

private def positiveHoles : DistinctParts ≃ {s : Finset ℕ // 0 ∉ s} :=
  (Equiv.finsetSubtypeComm (0 < ·)).trans
    (Equiv.subtypeEquivRight fun s => by
      constructor
      · intro h hn
        exact (Nat.lt_irrefl 0) (h _ hn)
      · intro h n hn
        exact Nat.pos_of_ne_zero fun eq => h (eq ▸ hn))

/-- Change from indexed hole rows to the finite configuration used by Wright. -/
private def configuration : Block ≃ Configuration :=
  ((Equiv.refl _).prodCongr (positiveRow.trans positiveHoles)).trans
    { toFun := fun x => ⟨x.1, x.2.val, x.2.property⟩
      invFun := fun x => (x.particles, ⟨x.holes, x.zero_notMem_holes⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

private theorem configuration_holes (x : Block) :
    (configuration x).holes = x.2.map succEmbedding := by
  change (x.2.map posSucc.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ = _
  rw [Finset.map_map]
  rfl

@[simp] private theorem configuration_charge (x : Block) :
    (configuration x).charge = (x.1.card : ℤ) - x.2.card := by
  simp [Configuration.charge, configuration_holes, show (configuration x).particles = x.1 from rfl]

private def blockWeight (offset : ℤ) (x : Block) : ℤ :=
  signedBlockWeight offset (configuration x).particles (configuration x).holes

private theorem blockWeight_rows (offset : ℤ) (x : Block) :
    blockWeight offset x = measure (fun n : ℕ => 4 * (n : ℤ) + offset) x.1 +
      measure (fun n : ℕ => 4 * ((n : ℤ) + 1) - offset) x.2 := by
  rw [blockWeight, signedBlockWeight, configuration_holes, Finset.sum_map]
  change _ + (∑ n ∈ x.2, (4 * ((n + 1 : ℕ) : ℤ) - offset)) = _
  simp [measure, show (configuration x).particles = x.1 from rfl]

/-- Keep the zero separately, and index positive positions by their predecessor. -/
private def zeroRows : Bool × Finset ℕ ≃ Finset ℕ where
  toFun x := if x.1 then insert 0 (x.2.map succEmbedding) else x.2.map succEmbedding
  invFun s := (decide (0 ∈ s), (positiveRow.trans positiveHoles).symm
    ⟨s.erase 0, Finset.notMem_erase _ _⟩)
  left_inv x := by
    rcases x with ⟨b, s⟩
    have hn : 0 ∉ s.map succEmbedding := by simp [succEmbedding]
    have he : ∀ (h : 0 ∉ s.map succEmbedding),
        positiveRow.symm (positiveHoles.symm ⟨s.map succEmbedding, h⟩) = s := by
      intro h
      change (positiveRow.trans positiveHoles).symm _ = _
      apply (positiveRow.trans positiveHoles).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (configuration_holes (∅, s)).symm
    cases b
    · simp [hn, he]
    · simp [Finset.erase_insert hn, he]
  right_inv s := by
    let x := (positiveRow.trans positiveHoles).symm ⟨s.erase 0, Finset.notMem_erase _ _⟩
    have hx : x.map succEmbedding = s.erase 0 := by
      rw [← configuration_holes (∅, x)]
      exact congrArg Subtype.val ((positiveRow.trans positiveHoles).apply_symm_apply _)
    change (if decide (0 ∈ s) then insert 0 (x.map succEmbedding) else x.map succEmbedding) = s
    rw [hx]
    by_cases h : 0 ∈ s
    · simp [h]
    · simp [h]

private theorem zeroRows_card (b : Bool) (s : Finset ℕ) :
    (zeroRows (b, s)).card = s.card + b.toNat := by
  have hn : 0 ∉ s.map succEmbedding := by simp [succEmbedding]
  cases b <;> simp [zeroRows, Finset.card_insert_of_notMem hn]

private theorem zeroRows_measure (b : Bool) (s : Finset ℕ) :
    measure (fun n : ℕ => (n : ℤ)) (zeroRows (b, s)) =
      measure (fun n : ℕ => (n : ℤ) + 1) s := by
  have hn : 0 ∉ s.map succEmbedding := by simp [succEmbedding]
  cases b
  · simp [zeroRows, measure, Finset.sum_map, succEmbedding]
  · change (∑ n ∈ insert 0 (s.map succEmbedding), (n : ℤ)) = _
    rw [Finset.sum_insert hn, Finset.sum_map]
    simp [measure, succEmbedding]

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.BinaryExpansion (DistinctParts)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Wright (wrightEquiv)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim (Charges)
open Finset

@[ext] structure Theta where
  left : DistinctParts
  right : DistinctParts
  positive : OddRow
  negative : OddRow

def Theta.weight (x : Theta) : ℤ :=
  partWeight x.left + partWeight x.right + oddWeight x.positive + oddWeight x.negative

def Theta.charge (x : Theta) : ℤ := (x.positive.card : ℤ) - x.negative.card

def pairWeight (x : Theta × Theta) : ℤ := x.1.weight + x.2.weight
def pairCharge (x : Theta × Theta) : ℤ := x.1.charge + x.2.charge

@[ext] structure Blocks where
  first : Block
  second : Block
  third : Block
  fourth : Block

def Block.charge (b : Block) : ℤ := (b.1.card : ℤ) - b.2.card

def Blocks.charges (b : Blocks) : Charges :=
  ⟨Block.charge b.first, Block.charge b.second, Block.charge b.third, Block.charge b.fourth⟩

def Blocks.signedCharge (b : Blocks) : ℤ := b.charges.third + b.charges.fourth

def Blocks.inputWeight (b : Blocks) : ℤ :=
  blockWeight 1 b.first + blockWeight 1 b.second + blockWeight 1 b.third + blockWeight 3 b.fourth

def Blocks.outputWeight (b : Blocks) : ℤ :=
  blockWeight 0 b.first + blockWeight 2 b.second + blockWeight 2 b.third + blockWeight 2 b.fourth

abbrev EvenBlocks := {b : Blocks // b.charges.total % 2 = 0}
abbrev SideRows := DistinctParts × DistinctParts
abbrev Lane := Blocks × SideRows

def sidesWeight (s : SideRows) : ℤ := partWeight s.1 + partWeight s.2

private def wrightBlock := configuration.trans wrightEquiv

private theorem wrightBlock_charge (b : Block) : (wrightBlock b).2 = Block.charge b :=
  configuration_charge b

private theorem blockWeight_wright (offset : ℤ) (b : Block) :
    blockWeight offset b =
      4 * ((wrightBlock b).1.card : ℤ) + 2 * Block.charge b ^ 2 +
        (offset - 2) * Block.charge b := by
  change blockWeight offset b =
    4 * ((wrightEquiv (configuration b)).1.card : ℤ) +
      2 * Block.charge b ^ 2 + (offset - 2) * Block.charge b
  have h : (configuration b).charge = Block.charge b := configuration_charge b
  rw [← h]
  exact D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Wright.signedBlockWeight_eq offset (configuration b)

private def blockPartitionWeight (b : Blocks) : ℕ :=
  (wrightBlock b.first).1.card + (wrightBlock b.second).1.card +
    (wrightBlock b.third).1.card + (wrightBlock b.fourth).1.card

private theorem inputWeight_wright (b : Blocks) :
    b.inputWeight = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.inputWeight (blockPartitionWeight b) b.charges := by
  simp only [Blocks.inputWeight, blockWeight_wright, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.inputWeight,
    D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.coreWeight, Charges.squares, Blocks.charges, blockPartitionWeight, Nat.cast_add]
  ring

private theorem outputWeight_wright (b : Blocks) :
    b.outputWeight = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.outputWeight (blockPartitionWeight b) b.charges := by
  simp only [Blocks.outputWeight, blockWeight_wright, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.outputWeight,
    D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.coreWeight, Charges.squares, Blocks.charges, blockPartitionWeight, Nat.cast_add]
  ring

private theorem inputWeight_parity (b : Blocks) : b.inputWeight % 2 = b.charges.total % 2 := by
  rw [inputWeight_wright, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.inputWeight_parity]

private def replaceCharge (b : Block) (c : ℤ) : Block :=
  wrightBlock.symm ((wrightBlock b).1, c)

private theorem wrightBlock_replaceCharge (b : Block) (c : ℤ) :
    wrightBlock (replaceCharge b c) = ((wrightBlock b).1, c) :=
  wrightBlock.apply_symm_apply _

private theorem replaceCharge_charge (b : Block) (c : ℤ) :
    Block.charge (replaceCharge b c) = c := by
  rw [← wrightBlock_charge, wrightBlock_replaceCharge]

private theorem replaceCharge_twice (b : Block) (c : ℤ) :
    replaceCharge (replaceCharge b c) (Block.charge b) = b := by
  apply wrightBlock.injective
  rw [wrightBlock_replaceCharge, wrightBlock_replaceCharge]
  exact Prod.ext rfl (wrightBlock_charge b).symm

private def reflect (b : Blocks) : Blocks :=
  let t := D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform b.charges
  ⟨replaceCharge b.first t.first, replaceCharge b.second t.second,
    replaceCharge b.third t.third, replaceCharge b.fourth t.fourth⟩

private theorem reflect_charges (b : Blocks) :
    (reflect b).charges = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform b.charges := by
  simp [reflect, Blocks.charges, replaceCharge_charge]

private theorem reflect_partitionWeight (b : Blocks) :
    blockPartitionWeight (reflect b) = blockPartitionWeight b := by
  simp [blockPartitionWeight, reflect, wrightBlock_replaceCharge]

private theorem reflect_twice (b : Blocks) (h : b.charges.total % 2 = 0) :
    reflect (reflect b) = b := by
  have hh : D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform (reflect b).charges = b.charges := by
    rw [reflect_charges, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform_twice _ h]
  change
    Blocks.mk
      (replaceCharge (reflect b).first (D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform (reflect b).charges).first)
      (replaceCharge (reflect b).second (D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform (reflect b).charges).second)
      (replaceCharge (reflect b).third (D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform (reflect b).charges).third)
      (replaceCharge (reflect b).fourth (D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform (reflect b).charges).fourth)
    = b
  rw [hh]
  cases b
  simp only [reflect, Blocks.charges, replaceCharge_twice]

/-- Wright on each of the four blocks, the Kim charge transform, then inverse Wright. -/
private def kimBlocks : EvenBlocks ≃ EvenBlocks where
  toFun b := ⟨reflect b.val, by
    rw [reflect_charges, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform_total _ b.property]
    exact b.property⟩
  invFun b := ⟨reflect b.val, by
    rw [reflect_charges, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform_total _ b.property]
    exact b.property⟩
  left_inv b := Subtype.ext (reflect_twice b.val b.property)
  right_inv b := Subtype.ext (reflect_twice b.val b.property)

private theorem kimBlocks_weight (b : EvenBlocks) : (kimBlocks b).val.outputWeight = b.val.inputWeight := by
  change (reflect b.val).outputWeight = b.val.inputWeight
  rw [outputWeight_wright, inputWeight_wright, reflect_charges, reflect_partitionWeight]
  exact D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform_weight _ _ b.property

private theorem kimBlocks_charge (b : EvenBlocks) : (kimBlocks b).val.signedCharge = b.val.signedCharge := by
  change (reflect b.val).charges.third + (reflect b.val).charges.fourth = _
  rw [reflect_charges]
  exact (D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.transform_charge _ b.property).1

private def splitInput (x : Theta) : Lane :=
  let left := parityRows.symm x.left
  let right := parityRows.symm x.right
  let positive := residueRows.symm x.positive
  let negative := residueRows.symm x.negative
  (⟨residueRows.symm left.2, residueRows.symm right.2,
    (positive.1, negative.2), (positive.2, negative.1)⟩, (left.1, right.1))

private def joinInput (x : Lane) : Theta :=
  ⟨parityRows (x.2.1, residueRows x.1.first),
    parityRows (x.2.2, residueRows x.1.second),
    residueRows (x.1.third.1, x.1.fourth.1),
    residueRows (x.1.fourth.2, x.1.third.2)⟩

private def inputRows : Theta ≃ Lane where
  toFun := splitInput
  invFun := joinInput
  left_inv x := by
    apply Theta.ext <;> simp [splitInput, joinInput]
  right_inv x := by
    rcases x with ⟨⟨a, b, ⟨c, d⟩, ⟨e, f⟩⟩, ⟨left, right⟩⟩
    simp [splitInput, joinInput]

private theorem joinInput_weight (x : Lane) :
    (joinInput x).weight = x.1.inputWeight + 2 * sidesWeight x.2 := by
  simp only [joinInput, Theta.weight, parityRows_weight, residueRows_weight,
    Blocks.inputWeight, blockWeight_rows, sidesWeight]
  have hole (n : ℕ) : 4 * ((n : ℤ) + 1) - 1 = 4 * (n : ℤ) + 3 := by ring
  have hole' (n : ℕ) : 4 * ((n : ℤ) + 1) - 3 = 4 * (n : ℤ) + 1 := by ring
  simp only [hole, hole']
  ring

private theorem joinInput_charge (x : Lane) : (joinInput x).charge = x.1.signedCharge := by
  simp only [joinInput, Theta.charge, residueRows_card, Blocks.signedCharge, Blocks.charges,
    Block.charge, Nat.cast_add]
  ring

private theorem inputRows_weight (x : Theta) :
    x.weight = (inputRows x).1.inputWeight + 2 * sidesWeight (inputRows x).2 := by
  simpa only [show joinInput (inputRows x) = x from inputRows.symm_apply_apply x]
    using joinInput_weight (inputRows x)

private theorem inputRows_charge (x : Theta) : (inputRows x).1.signedCharge = x.charge := by
  simpa only [show joinInput (inputRows x) = x from inputRows.symm_apply_apply x]
    using (joinInput_charge (inputRows x)).symm

abbrev EvenTheta := {x : Theta // x.weight % 2 = 0}

private def evenLane : {x : Lane // x.1.charges.total % 2 = 0} ≃ EvenBlocks × SideRows where
  toFun x := (⟨x.val.1, x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def evenInputRows : EvenTheta ≃ EvenBlocks × SideRows :=
  (inputRows.subtypeEquiv (fun x => by rw [inputRows_weight x, ← inputWeight_parity]; omega)).trans
    evenLane

private def joinedOutput (x : Lane) : Bool × (Theta × Theta) :=
  let (zero, particles) := zeroRows.symm x.1.first.1
  let odd := x.1.second
  (zero,
    ⟨parityRows (positiveRow particles, halfOddRow odd.1),
      parityRows (positiveRow x.1.first.2, halfOddRow odd.2),
      halfOddRow x.1.third.1, halfOddRow x.1.third.2⟩,
    ⟨x.2.1, x.2.2, halfOddRow x.1.fourth.1, halfOddRow x.1.fourth.2⟩)

private def splitOutput (x : Bool × (Theta × Theta)) : Lane :=
  let left := parityRows.symm x.2.1.left
  let right := parityRows.symm x.2.1.right
  (⟨(zeroRows (x.1, positiveRow.symm left.1), positiveRow.symm right.1),
    (halfOddRow.symm left.2, halfOddRow.symm right.2),
    (halfOddRow.symm x.2.1.positive, halfOddRow.symm x.2.1.negative),
    (halfOddRow.symm x.2.2.positive, halfOddRow.symm x.2.2.negative)⟩,
    (x.2.2.left, x.2.2.right))

private def outputRows : Bool × (Theta × Theta) ≃ Lane where
  toFun := splitOutput
  invFun := joinedOutput
  left_inv x := by
    rcases x with ⟨zero, ⟨left, right, pos, neg⟩, ⟨left', right', pos', neg'⟩⟩
    simp [splitOutput, joinedOutput]
  right_inv x := by
    rcases x with ⟨⟨⟨particles, holes⟩, ⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩, ⟨left, right⟩⟩
    simp [splitOutput, joinedOutput]

private theorem measure_scale {α : Type*} (s : Finset α) (f : α → ℤ) (k : ℤ) :
    measure (fun n => k * f n) s = k * measure f s := by
  simp only [measure, Finset.mul_sum]

private theorem halfOddRow_double (s : Finset ℕ) :
    measure (fun n : ℕ => 4 * (n : ℤ) + 2) s = 2 * oddWeight (halfOddRow s) := by
  rw [halfOddRow_weight, ← measure_scale]
  congr 1
  funext n
  ring

private theorem blockWeight_two (s : Block) :
    blockWeight 2 s = 2 * (oddWeight (halfOddRow s.1) + oddWeight (halfOddRow s.2)) := by
  rw [blockWeight_rows]
  have hole (n : ℕ) : 4 * ((n : ℤ) + 1) - 2 = 4 * (n : ℤ) + 2 := by ring
  simp only [hole, halfOddRow_double]
  ring

private theorem blockWeight_zero (b : Bool) (p h : Finset ℕ) :
    blockWeight 0 (zeroRows (b, p), h) =
      4 * (partWeight (positiveRow p) + partWeight (positiveRow h)) := by
  rw [blockWeight_rows]
  simp only [add_zero, sub_zero, measure_scale, zeroRows_measure,
    positiveRow_weight]
  ring

private theorem outputRows_weight (x : Bool × (Theta × Theta)) :
    (outputRows x).1.outputWeight + 2 * sidesWeight (outputRows x).2 = 2 * pairWeight x.2 := by
  simp only [outputRows, Equiv.coe_fn_mk, splitOutput, Blocks.outputWeight, sidesWeight,
    blockWeight_zero, blockWeight_two, Equiv.apply_symm_apply, pairWeight, Theta.weight]
  have l := parityRows_weight (parityRows.symm x.2.1.left)
  have r := parityRows_weight (parityRows.symm x.2.1.right)
  rw [Equiv.apply_symm_apply] at l r
  rw [l, r]
  ring

private theorem outputRows_charge (x : Bool × (Theta × Theta)) :
    (outputRows x).1.signedCharge = pairCharge x.2 := by
  simp only [outputRows, Equiv.coe_fn_mk, splitOutput, Blocks.signedCharge, Blocks.charges,
    Block.charge, pairCharge, Theta.charge]
  rw [← halfOddRow_card (halfOddRow.symm x.2.1.positive),
    ← halfOddRow_card (halfOddRow.symm x.2.1.negative),
    ← halfOddRow_card (halfOddRow.symm x.2.2.positive),
    ← halfOddRow_card (halfOddRow.symm x.2.2.negative)]
  simp

private def visibleTotal (x : Theta × Theta) : ℤ :=
  (outputRows (false, x)).1.charges.total

private theorem output_total (x : Theta × Theta) (b : Bool) :
    (outputRows (b, x)).1.charges.total = visibleTotal x + (b.toNat : ℤ) := by
  simp only [visibleTotal, outputRows, Equiv.coe_fn_mk, splitOutput, Blocks.charges, Charges.total,
    Block.charge, zeroRows_card, Nat.cast_add, Bool.toNat_false, add_zero]
  ring

private def restoreBit (x : Theta × Theta) : Bool := decide (visibleTotal x % 2 = 1)

private theorem output_even_iff (b : Bool) (x : Theta × Theta) :
    (outputRows (b, x)).1.charges.total % 2 = 0 ↔ b = restoreBit x := by
  rw [output_total]
  have hr := Int.emod_nonneg (visibleTotal x) (by decide : (2 : ℤ) ≠ 0)
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
    add_zero, restoreBit, Bool.false_eq, Bool.true_eq, decide_eq_false_iff_not, decide_eq_true_eq]
  all_goals omega

private def restoreZeroEquiv : (Theta × Theta) ≃ {x : Bool × (Theta × Theta) //
    (outputRows x).1.charges.total % 2 = 0} where
  toFun x := ⟨(restoreBit x, x), (output_even_iff _ _).mpr rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext ((output_even_iff _ _).mp x.property).symm rfl)

private def evenOutputRows : (Theta × Theta) ≃ EvenBlocks × SideRows :=
  restoreZeroEquiv.trans ((outputRows.subtypeEquiv (fun _ => Iff.rfl)).trans evenLane)

/-- Theorem 5.1. The first output combines the offset-zero and offset-two
ordinary blocks after halving. The second output takes the original even tail. -/
def thetaHalveEquiv : EvenTheta ≃ Theta × Theta :=
  evenInputRows.trans ((kimBlocks.prodCongr (Equiv.refl _)).trans evenOutputRows.symm)

private theorem thetaHalveEquiv_weight (x : EvenTheta) :
    2 * pairWeight (thetaHalveEquiv x) = x.val.weight := by
  let y := (kimBlocks.prodCongr (Equiv.refl SideRows)) (evenInputRows x)
  let z := thetaHalveEquiv x
  have hz : evenOutputRows z = y := evenOutputRows.apply_symm_apply y
  have h := outputRows_weight (restoreBit z, z)
  change (evenOutputRows z).1.val.outputWeight + 2 * sidesWeight (evenOutputRows z).2 = _ at h
  rw [hz] at h
  change (kimBlocks (evenInputRows x).1).val.outputWeight +
    2 * sidesWeight (evenInputRows x).2 = _ at h
  rw [kimBlocks_weight] at h
  exact h.symm.trans (inputRows_weight x.val).symm

private theorem thetaHalveEquiv_charge (x : EvenTheta) :
    pairCharge (thetaHalveEquiv x) = x.val.charge := by
  let y := (kimBlocks.prodCongr (Equiv.refl SideRows)) (evenInputRows x)
  let z := thetaHalveEquiv x
  have hz : evenOutputRows z = y := evenOutputRows.apply_symm_apply y
  have h := outputRows_charge (restoreBit z, z)
  change (evenOutputRows z).1.val.signedCharge = pairCharge z at h
  rw [hz] at h
  change (kimBlocks (evenInputRows x).1).val.signedCharge = _ at h
  rw [kimBlocks_charge] at h
  exact h.symm.trans (inputRows_charge x.val)

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel (DesignatedOdd SignedColumns signedColumnsEquiv designatedWeight
  designatedCharge)
open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.BinaryExpansion (glaisherEquiv glaisherEquiv_weight distinctWeight)
open scoped BigOperators

private noncomputable def columnsTheta : SignedColumns ≃ Theta where
  toFun x := ⟨glaisherEquiv x.first, glaisherEquiv x.second, x.positive, x.negative⟩
  invFun x := ⟨glaisherEquiv.symm x.left, glaisherEquiv.symm x.right, x.positive, x.negative⟩
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp

private theorem columnsTheta_weight (x : SignedColumns) :
    (columnsTheta x).weight = (x.weight : ℤ) := by
  have h (p : D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.BinaryExpansion.DistinctParts) : partWeight p = (distinctWeight p : ℤ) := by
    simp [partWeight, measure, distinctWeight]
  simp only [columnsTheta, Equiv.coe_fn_mk, Theta.weight, h, glaisherEquiv_weight]
  simp [SignedColumns.weight, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.BinaryExpansion.oddWeight, oddWeight, measure]

/-- Apply Glaisher to the two ordinary rows and keep the signed odd rows. -/
noncomputable def decoratedTheta : DesignatedOdd ≃ Theta :=
  signedColumnsEquiv.trans columnsTheta

private theorem decoratedTheta_weight (p : DesignatedOdd) :
    (decoratedTheta p).weight = (designatedWeight p : ℤ) := by
  change (columnsTheta (signedColumnsEquiv p)).weight = _
  rw [columnsTheta_weight, D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel.signedColumnsEquiv_weight]

private theorem decoratedTheta_charge (p : DesignatedOdd) :
    (decoratedTheta p).charge = designatedCharge p :=
  D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel.signedColumnsEquiv_charge p

abbrev EvenDecorated := {p : DesignatedOdd // designatedWeight p % 2 = 0}

noncomputable def decoratedPairWeight (p : DesignatedOdd × DesignatedOdd) : ℕ :=
  designatedWeight p.1 + designatedWeight p.2

noncomputable def decoratedPairCharge (p : DesignatedOdd × DesignatedOdd) : ℤ :=
  designatedCharge p.1 + designatedCharge p.2

private noncomputable def decoratedPairTheta := decoratedTheta.prodCongr decoratedTheta

private theorem decoratedPairTheta_weight (p : DesignatedOdd × DesignatedOdd) :
    pairWeight (decoratedPairTheta p) = (decoratedPairWeight p : ℤ) := by
  change (decoratedTheta p.1).weight + (decoratedTheta p.2).weight = _
  rw [decoratedTheta_weight, decoratedTheta_weight]
  exact (Nat.cast_add _ _).symm

private theorem decoratedPairTheta_charge (p : DesignatedOdd × DesignatedOdd) :
    pairCharge (decoratedPairTheta p) = decoratedPairCharge p := by
  change (decoratedTheta p.1).charge + (decoratedTheta p.2).charge = _
  rw [decoratedTheta_charge, decoratedTheta_charge]
  rfl

/-- Transport the theta halving equivalence through the signed encoding. -/
noncomputable def decoratedHalveEquiv : EvenDecorated ≃ DesignatedOdd × DesignatedOdd :=
  (decoratedTheta.subtypeEquiv (fun p => by
    rw [decoratedTheta_weight]
    omega)).trans (thetaHalveEquiv.trans decoratedPairTheta.symm)

private theorem decoratedHalveEquiv_weight (p : EvenDecorated) :
    2 * decoratedPairWeight (decoratedHalveEquiv p) = designatedWeight p.val := by
  let q : EvenTheta := ⟨decoratedTheta p.val, by rw [decoratedTheta_weight]; omega⟩
  have h := thetaHalveEquiv_weight q
  change 2 * pairWeight (thetaHalveEquiv q) = (decoratedTheta p.val).weight at h
  have hpair := decoratedPairTheta_weight (decoratedHalveEquiv p)
  change pairWeight (decoratedPairTheta (decoratedPairTheta.symm (thetaHalveEquiv q))) = _ at hpair
  rw [Equiv.apply_symm_apply] at hpair
  rw [hpair, decoratedTheta_weight] at h
  omega

private theorem decoratedHalveEquiv_charge (p : EvenDecorated) :
    decoratedPairCharge (decoratedHalveEquiv p) = designatedCharge p.val := by
  let q : EvenTheta := ⟨decoratedTheta p.val, by rw [decoratedTheta_weight]; omega⟩
  have h := thetaHalveEquiv_charge q
  change pairCharge (thetaHalveEquiv q) = (decoratedTheta p.val).charge at h
  have hpair := decoratedPairTheta_charge (decoratedHalveEquiv p)
  change pairCharge (decoratedPairTheta (decoratedPairTheta.symm (thetaHalveEquiv q))) = _ at hpair
  rw [Equiv.apply_symm_apply] at hpair
  rw [hpair, decoratedTheta_charge] at h
  exact h

abbrev DecoratedInput (n : ℕ) := {p : DesignatedOdd // designatedWeight p = 2 * n}
abbrev DecoratedOutput (n : ℕ) :=
  {p : DesignatedOdd × DesignatedOdd // decoratedPairWeight p = n}

private def atEvenWeight (n : ℕ) :
    DecoratedInput n ≃ {p : EvenDecorated // designatedWeight p.val = 2 * n} where
  toFun p := ⟨⟨p.val, by rw [p.property]; omega⟩, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The decorated bijection restricts to each weight fiber used by (6.1). -/
noncomputable def decoratedWeightEquiv (n : ℕ) : DecoratedInput n ≃ DecoratedOutput n :=
  (atEvenWeight n).trans (decoratedHalveEquiv.subtypeEquiv fun p => by
    rw [← decoratedHalveEquiv_weight p]
    omega)

private theorem decoratedWeightEquiv_charge (n : ℕ) (p : DecoratedInput n) :
    decoratedPairCharge (decoratedWeightEquiv n p).val = designatedCharge p.val :=
  decoratedHalveEquiv_charge ((atEvenWeight n p).val)

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation (Labeled countEquiv)

variable {n N : ℕ} {A B : Fin (N + 1) → Type} [∀ j, Fintype (A j)]

/-- Apply alternating-path cancellation once occupied-size labeling identifies
the finite decorated fibers with `Labeled A` and `Labeled B` at that weight. -/
noncomputable def countAtWeight
    (a : Labeled A ≃ DecoratedInput n) (b : Labeled B ≃ DecoratedOutput n)
    (ha : ∀ x, designatedCharge (a x).val = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation.charge x)
    (hb : ∀ x, decoratedPairCharge (b x).val = D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation.charge x)
    (k : Fin (N + 1)) : A k ≃ B k :=
  countEquiv (a.trans ((decoratedWeightEquiv n).trans b.symm)) (fun x => by
    change D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation.charge (b.symm (decoratedWeightEquiv n (a x))) =
      D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation.charge x
    rw [← hb, Equiv.apply_symm_apply, decoratedWeightEquiv_charge, ha]) k

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ThetaModel
