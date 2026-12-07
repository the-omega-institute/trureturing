/- GID: D5/S3/Geometry/AngularReadouts/PermanentSuffixChain
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PermanentSuffixChain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Chaining successive principal tails produces a finite nonnegative matrix whose exposed mass is the input permanent times its closed mass. -/
import D5.S3.Geometry.AngularReadouts.MatchingBlockComposition
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S3.Geometry.AngularReadouts.PermanentSuffixChain
open MarkedPermanentComparison MatchingBlockComposition Finset
set_option autoImplicit false

structure Block where
  V : Type
  [finite : Fintype V]
  [decEq : DecidableEq V]
  mat : Matrix V V ℚ
  row : V
  col : V

attribute [instance] Block.finite Block.decEq

def Block.closed (G : Block) := G.mat.permanent
def Block.exposed (G : Block) := exposedMass G.mat G.row G.col

def Block.chain (G H : Block) : Block where
  V := G.V ⊕ H.V
  mat := series G.mat H.mat G.row H.col
  row := Sum.inr H.row
  col := Sum.inl G.col

theorem Block.chain_closed (G H : Block) : (G.chain H).closed = G.closed * H.closed :=
  series_closed G.mat H.mat G.row H.col

theorem Block.chain_exposed (G H : Block) : (G.chain H).exposed = G.exposed * H.exposed :=
  series_exposed G.mat H.mat G.row G.col H.row H.col

def Block.exchange (G : Block) : Block where
  V := Option G.V
  mat := wrap G.mat G.row G.col
  row := none
  col := none

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
def tail {n : ℕ} (A : Sq (n+1)) : Sq n := A.submatrix Fin.succ Fin.succ
def first {n : ℕ} (A : Sq (n+1)) : Block := ⟨Fin (n+1), A, 0, 0⟩

/-- Force the first row into the first column and reindex the other rows
and columns by successor. The empty tail is included. -/
theorem first_exposed {n : ℕ} (A : Sq (n+1)) : (first A).exposed = (tail A).permanent := by
  let e : Fin n ⊕ Unit ≃ Fin (n+1) := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
  let H := A.updateRow 0 (single 0)
  let U : Matrix (Fin n) Unit ℚ := Matrix.of fun i _ => A i.succ 0
  let one : Matrix Unit Unit ℚ := Matrix.of fun _ _ => 1
  have blocks : H.submatrix e e = Matrix.fromBlocks (tail A) U 0 one := by
    ext i j
    cases i <;> cases j <;>
      simp [e,H,U,one,tail,single,Equiv.optionEquivSumPUnit,Matrix.updateRow,Function.update]
  change H.permanent = _
  rw [← relabel e H,blocks,upper,Matrix.permanent_unique one]
  simp [one]

/-- The base is one actual block, so constructing a nonempty suffix chain does
not introduce a dummy vertex. -/
def suffix : (n : ℕ) → Sq (n+1) → Block
  | 0, A => first A
  | n+1, A => (first A).chain (suffix n (tail A))

theorem suffix_ratio (n : ℕ) (A : Sq (n+1)) :
    (suffix n A).closed = A.permanent * (suffix n A).exposed := by
  induction n with
  | zero =>
    change A.permanent = A.permanent * (first A).exposed
    rw [first_exposed,Matrix.permanent_isEmpty (A := tail A),mul_one]
  | succ n ih =>
    rw [suffix,Block.chain_closed,Block.chain_exposed]
    change A.permanent * (suffix n (tail A)).closed =
      A.permanent * ((first A).exposed * (suffix n (tail A)).exposed)
    rw [ih,first_exposed]

theorem diagonal_pos {n : ℕ} (A : Sq n) (hn : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < A i i) :
    0 < A.permanent := by
  have hle := Finset.single_le_sum (s := univ) (f := fun p : Equiv.Perm (Fin n) => ∏ j, A (p j) j)
    (fun p _ => Finset.prod_nonneg (fun i _ => hn _ _)) (mem_univ (1 : Equiv.Perm (Fin n)))
  exact (Finset.prod_pos (fun i _ => hd i)).trans_le hle

theorem suffix_exposed_pos (n : ℕ) (A : Sq (n+1)) (hn : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < A i i) :
    0 < (suffix n A).exposed := by
  induction n with
  | zero =>
    change 0 < (first A).exposed
    rw [first_exposed,Matrix.permanent_isEmpty]
    norm_num
  | succ n ih =>
    rw [suffix,Block.chain_exposed]
    rw [first_exposed]
    exact mul_pos (diagonal_pos _ (fun i j => hn i.succ j.succ) (fun i => hd i.succ))
      (ih _ (fun i j => hn i.succ j.succ) (fun i => hd i.succ))

def Block.Nonnegative (G : Block) := ∀ i j, 0 ≤ G.mat i j

theorem Block.chain_nonnegative (G H : Block) (g : G.Nonnegative) (h : H.Nonnegative) :
    (G.chain H).Nonnegative := by
  rintro (i|i) (j|j)
  · exact g _ _
  · change 0 ≤ edge _ _ 1 _ _
    simp only [edge, Matrix.of_apply]
    split_ifs <;> norm_num
  · exact le_rfl
  · exact h _ _

theorem suffix_nonnegative (n : ℕ) (A : Sq (n+1)) (hn : ∀ i j, 0 ≤ A i j) :
    (suffix n A).Nonnegative := by
  induction n with
  | zero => exact hn
  | succ n ih => exact Block.chain_nonnegative _ _ hn (ih _ fun i j => hn i.succ j.succ)

theorem Block.exchange_nonnegative (G : Block) (h : G.Nonnegative) : G.exchange.Nonnegative := by
  rintro (_|i) (_|j)
  · exact le_rfl
  · change 0 ≤ single G.col j
    simp [single,apply_ite]
  · change 0 ≤ if i = G.row then (1 : ℚ) else 0
    split_ifs <;> norm_num
  · exact h _ _

/-- Twice the vertex count on one side is m(m+1), with m=n+1. -/
theorem suffix_dimension (n : ℕ) (A : Sq (n+1)) :
    2 * Fintype.card (suffix n A).V = (n+1)*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * Fintype.card ((first A).V ⊕ (suffix n (tail A)).V) = _
    rw [Fintype.card_sum]
    change 2 * (Fintype.card (Fin (n+2)) + _) = _
    rw [Fintype.card_fin,Nat.mul_add,ih]
    ring

end D5.S3.Geometry.AngularReadouts.PermanentSuffixChain
