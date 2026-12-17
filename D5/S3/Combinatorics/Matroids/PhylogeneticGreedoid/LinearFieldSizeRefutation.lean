/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.claim; result=D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.result; claim=D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation.claim
   digest: A concave score on 45 leaves has no prefix-minor representation over F₄₇. -/

import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ThreeBlockRank39Obstruction
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.OrderedSubsets
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Specialization
import Lean.Elab.Tactic.Omega
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
A concave score on a 45-leaf tree refutes the linear field-size bound for
prefix-minor representations over the field of order 47.
-/

section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.LinearFieldSizeRefutation

/-- The edge score is computed in the integers after taking the minimum. -/
def incomingScore (k : ℕ) : ℤ :=
  (↑(min k 14) : ℤ) - (k : ℤ)

/-- Each group has fifteen selected leaves and zero terminal edge scores. -/
private def groupTree : Tree ℤ :=
  Tree.node 15 (fun _ => Tree.leaf true) (fun _ _ => 0)

/-- The root has three equal groups of selected leaves. -/
def tree : Tree ℤ :=
  Tree.node 3 (fun _ => groupTree) (fun _ => incomingScore)

theorem tree_size : tree.size = 45 := by decide

private theorem incomingScore_loss (k : ℕ) :
    incomingScore k - incomingScore (k + 1) = if k < 14 then 0 else 1 := by
  unfold incomingScore
  split
  · rename_i hk
    rw [min_eq_left (by omega : k ≤ 14), min_eq_left (by omega : k + 1 ≤ 14)]
    omega
  · rename_i hk
    rw [min_eq_right (by omega : 14 ≤ k), min_eq_right (by omega : 14 ≤ k + 1)]
    omega

private theorem groupTree_concave : groupTree.Concave := by
  intro i
  exact ⟨trivial, fun _ _ _ => le_rfl⟩

theorem tree_concave : tree.Concave := by
  intro i
  refine ⟨groupTree_concave, ?_⟩
  intro a b hab
  change a.val ≤ b.val at hab
  change incomingScore a.val - incomingScore (a.val + 1) ≤
    incomingScore b.val - incomingScore (b.val + 1)
  rw [incomingScore_loss, incomingScore_loss]
  split <;> split <;> omega

/-- Group sizes in the same depth-first indexing as the tree columns. -/
abbrev groupSize (_ : Fin 3) : ℕ := 15

def groupCount (s : Finset (Fin tree.size)) (i : Fin 3) : ℕ :=
  (indexFiber groupSize s i).card

def respectsCap (s : Finset (Fin tree.size)) : Prop :=
  ∀ i : Fin 3, groupCount s i ≤ 14

private theorem childColumns_eq_indexFiber (s : Finset (Fin tree.size)) (i : Fin 3) :
    Tree.childColumns (fun _ : Fin 3 => groupTree) s i = indexFiber groupSize s i := rfl

private theorem groupCount_le (s : Finset (Fin tree.size)) (i : Fin 3) : groupCount s i ≤ 15 :=
  indexFiber_card_le (n := groupSize) s i

private theorem groupTree_score (s : Finset (Fin groupTree.size)) : groupTree.score s = 0 := by
  simp [groupTree, Tree.score]

private theorem score_eq_sum (s : Finset (Fin tree.size)) :
    tree.score s = ∑ i : Fin 3, incomingScore (groupCount s i) := by
  rw [Tree.score.eq_def]
  unfold tree
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  simp only [childColumns_eq_indexFiber, groupCount]
  exact (congrArg (· + _) (groupTree_score (indexFiber groupSize s i))).trans (zero_add _)

private theorem incomingScore_eq_if_full {k : ℕ} (hk : k ≤ 15) :
    incomingScore k = if k = 15 then -1 else 0 := by
  by_cases h : k = 15
  · subst k
    decide
  · have hcap : k ≤ 14 := by omega
    simp [incomingScore, h, min_eq_left hcap]

/-- A full group contributes minus one to the original score. -/
private theorem score_eq_sum_full_groups (s : Finset (Fin tree.size)) :
    tree.score s = ∑ i : Fin 3, (if groupCount s i = 15 then (-1 : ℤ) else 0) := by
  rw [score_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact incomingScore_eq_if_full (groupCount_le s i)

private theorem score_nonpos (s : Finset (Fin tree.size)) : tree.score s ≤ 0 := by
  rw [score_eq_sum_full_groups]
  exact Finset.sum_nonpos fun i _ => by split <;> omega

private theorem score_eq_zero_iff (s : Finset (Fin tree.size)) :
    tree.score s = 0 ↔ respectsCap s := by
  rw [score_eq_sum_full_groups]
  have hterm (i : Fin 3) (hi : i ∈ (Finset.univ : Finset (Fin 3))) :
      (if groupCount s i = 15 then (-1 : ℤ) else 0) ≤ 0 := by
    split <;> omega
  rw [Finset.sum_eq_zero_iff_of_nonpos hterm]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hle := groupCount_le s i
    change groupCount s i ≤ 14
    split at hi <;> omega
  · intro h i _
    have hi := h i
    have hn : groupCount s i ≠ 15 := by omega
    simp [hn]

private def firstThirteen : Finset (Fin 15) :=
  Finset.univ.map (Fin.castLEEmb (by decide : 13 ≤ 15))

private theorem firstThirteen_card : firstThirteen.card = 13 := by
  simp [firstThirteen]

/-- Select the first thirteen leaves from each of the three groups. -/
private def balancedSelection : Finset (Fin tree.size) :=
  (Finset.univ.sigma fun i : Fin 3 => (firstThirteen : Finset (Fin (groupSize i)))).map
    finSigmaFinEquiv.toEmbedding

private theorem groupCount_balancedSelection (i : Fin 3) : groupCount balancedSelection i = 13 := by
  have h : indexFiber groupSize balancedSelection i = firstThirteen := by
    ext j
    refine (mem_indexFiber (n := groupSize) (s := balancedSelection) (i := i) (j := j)).trans ?_
    change ((finSigmaFinEquiv (n := groupSize)).toEmbedding ⟨i, j⟩ ∈
      (Finset.univ.sigma fun a : Fin 3 => (firstThirteen : Finset (Fin (groupSize a)))).map
        (finSigmaFinEquiv (n := groupSize)).toEmbedding) ↔ j ∈ firstThirteen
    rw [Finset.mem_map', Finset.mem_sigma]
    exact and_iff_right (Finset.mem_univ i)
  exact (congrArg Finset.card h).trans firstThirteen_card

private theorem balancedSelection_card : balancedSelection.card = 39 := by
  calc
    balancedSelection.card = ∑ i : Fin 3, groupCount balancedSelection i :=
      (sum_card_indexFiber (n := groupSize) balancedSelection).symm
    _ = 39 := by simp only [groupCount_balancedSelection, Fin.sum_univ_three]

private theorem balancedSelection_score : tree.score balancedSelection = 0 := by
  apply (score_eq_zero_iff _).2
  intro i
  rw [groupCount_balancedSelection]
  decide

/-- Among sets of cardinality 39 the original score is maximized exactly at the cap. -/
theorem maximizes_score_iff (s : Finset (Fin tree.size)) (hs : s.card = 39) :
    (∀ a : Finset (Fin tree.size), a.card = s.card → tree.score a ≤ tree.score s) ↔
      respectsCap s := by
  constructor
  · intro h
    have hcard : balancedSelection.card = s.card := balancedSelection_card.trans hs.symm
    have hge := h balancedSelection hcard
    rw [balancedSelection_score] at hge
    exact (score_eq_zero_iff s).1 (le_antisymm (score_nonpos s) hge)
  · intro h a _
    rw [(score_eq_zero_iff s).2 h]
    exact score_nonpos a

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

/-- Identify a group and its leaf with the corresponding depth-first column. -/
def blockEquiv : ThreeBlockRank39Obstruction.Coord ≃ Fin tree.size :=
  (Equiv.sigmaEquivProd (Fin 3) (Fin 15)).symm.trans
    (finSigmaFinEquiv (n := groupSize))

set_option maxHeartbeats 600000 in
-- Elaborating the fiber comparison through blockEquiv reduces the dependent
-- depth-first indexing of the 45 leaves.
private theorem respectsCap_map_blockEquiv (S : Finset ThreeBlockRank39Obstruction.Coord) :
    respectsCap (S.map blockEquiv.toEmbedding) ↔ ThreeBlockRank39Obstruction.Capped S := by
  have hf (i : ThreeBlockRank39Obstruction.Group) :
      (indexFiber groupSize (S.map blockEquiv.toEmbedding) i).map
          (ThreeBlockRank39Obstruction.groupEmbedding i) =
        ThreeBlockRank39Obstruction.block i ∩ S := by
    ext c
    rcases c with ⟨a, j⟩
    rw [Finset.mem_inter, ThreeBlockRank39Obstruction.mem_block]
    constructor
    · intro hc
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp hc
      have ha : i = a := congrArg Prod.fst hkj
      have hj : k = j := congrArg Prod.snd hkj
      subst a
      subst k
      refine ⟨rfl, (Finset.mem_map' blockEquiv.toEmbedding).mp ?_⟩
      exact (mem_indexFiber (n := groupSize)).mp hk
    · rintro ⟨ha, hj⟩
      change a = i at ha
      subst a
      apply (Finset.mem_map' (ThreeBlockRank39Obstruction.groupEmbedding i)).mpr
      apply (mem_indexFiber (n := groupSize) (s := S.map blockEquiv.toEmbedding)
        (i := i) (j := j)).mpr
      exact (Finset.mem_map' blockEquiv.toEmbedding).mpr hj
  have hc (i : ThreeBlockRank39Obstruction.Group) :
      groupCount (S.map blockEquiv.toEmbedding) i =
        (ThreeBlockRank39Obstruction.block i ∩ S).card :=
    (Finset.card_map (f := ThreeBlockRank39Obstruction.groupEmbedding i)).symm.trans
      (congrArg Finset.card (hf i))
  change (∀ i, groupCount (S.map blockEquiv.toEmbedding) i ≤ 14) ↔
    ∀ i, (ThreeBlockRank39Obstruction.block i ∩ S).card ≤ 14
  simp only [hc]

/-- Take the first 39 rows and label the columns by group and leaf. -/
def restrictRows (A : Matrix (Fin tree.size) (Fin tree.size) (ZMod 47)) :
    ThreeBlockRank39Obstruction.Generator :=
  A.submatrix (Fin.castLE (by decide : 39 ≤ tree.size)) blockEquiv

theorem rootMinor_ne_zero_iff_linearIndepOn
    (A : Matrix (Fin tree.size) (Fin tree.size) (ZMod 47))
    (S : Finset ThreeBlockRank39Obstruction.Coord) (hS : S.card = 39) :
    rootMinor A (S.map blockEquiv.toEmbedding) ≠ 0 ↔
      LinearIndepOn (ZMod 47) (restrictRows A).col (S : Set ThreeBlockRank39Obstruction.Coord) := by
  let s := S.map blockEquiv.toEmbedding
  have hs : s.card = 39 := (Finset.card_map (f := blockEquiv.toEmbedding)).trans hS
  let e : Fin s.card ≃ Fin 39 := finCongr hs
  let u : Fin 39 → ThreeBlockRank39Obstruction.Coord := blockEquiv.symm ∘ columns s ∘ e.symm
  let M : Matrix (Fin 39) (Fin 39) (ZMod 47) := (restrictRows A).submatrix id u
  have hsub : M.submatrix e e = A.submatrix (prefixRows s) (columns s) := by
    ext i j
    have hr : Fin.castLE (by decide : 39 ≤ tree.size) (e i) = prefixRows s i :=
      Fin.ext rfl
    have hc : blockEquiv (u (e j)) = columns s j := by
      simp [u]
    change A (Fin.castLE _ (e i)) (blockEquiv (u (e j))) = A (prefixRows s i) (columns s j)
    rw [hr, hc]
  have hdet : rootMinor A s = M.det :=
    (congrArg Matrix.det hsub).symm.trans (Matrix.det_submatrix_equiv_self e M)
  have hu : Function.Injective u :=
    blockEquiv.symm.injective.comp ((columns s).injective.comp e.symm.injective)
  have hcolumns : Set.range (columns s : Fin s.card → Fin tree.size) = (s : Set (Fin tree.size)) :=
    s.range_orderEmbOfFin rfl
  have hrange : Set.range u = (S : Set ThreeBlockRank39Obstruction.Coord) := by
    ext c
    have hm : blockEquiv c ∈ s ↔ c ∈ S := Finset.mem_map' blockEquiv.toEmbedding
    constructor
    · rintro ⟨j, rfl⟩
      apply hm.mp
      change blockEquiv (blockEquiv.symm (columns s (e.symm j))) ∈ s
      rw [Equiv.apply_symm_apply]
      exact (s.orderEmbOfFin_mem rfl (e.symm j))
    · intro hc
      obtain ⟨j, hj⟩ := hcolumns.symm ▸ (show blockEquiv c ∈ (s : Set _) from hm.mpr hc)
      exact ⟨e j, by simp [u, hj]⟩
  change rootMinor A s ≠ 0 ↔ _
  rw [hdet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff,
    ← hrange, linearIndepOn_range_iff hu]
  rfl

/-- The rank-39 prefix already fails to represent the maximizing subsets. -/
theorem no_rank39_score_representation :
    ¬ ∃ A : Matrix (Fin tree.size) (Fin tree.size) (ZMod 47),
      ∀ s : Finset (Fin tree.size), s.card = 39 →
        (rootMinor A s ≠ 0 ↔
          ∀ a : Finset (Fin tree.size), a.card = s.card → tree.score a ≤ tree.score s) := by
  rintro ⟨A, hA⟩
  apply ThreeBlockRank39Obstruction.rank39Obstruction (restrictRows A)
  intro S hS
  have hs : (S.map blockEquiv.toEmbedding).card = 39 :=
    (Finset.card_map (f := blockEquiv.toEmbedding)).trans hS
  exact (rootMinor_ne_zero_iff_linearIndepOn A S hS).symm.trans
    ((hA _ hs).trans ((maximizes_score_iff _ hs).trans (respectsCap_map_blockEquiv S)))

/-- The linear field-size suggestion for representing all cardinality-wise maximizers. -/
def claim : Prop :=
  ∀ (F : Type) [Field F] (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (t : Tree Γ), t.Concave → (t.size : ℕ∞) ≤ ENat.card F →
    ∃ A : Matrix (Fin t.size) (Fin t.size) F,
      ∀ s : Finset (Fin t.size), rootMinor A s ≠ 0 ↔
        ∀ a : Finset (Fin t.size), a.card = s.card → t.score a ≤ t.score s

/-- The 45-leaf tree over the prime field of order 47 refutes the linear size bound. -/
theorem result : ¬ claim := by
  intro h
  have hsize : (tree.size : ℕ∞) ≤ ENat.card (ZMod 47) := by
    rw [tree_size, ENat.card_eq_coe_fintype_card, ZMod.card]
    decide
  obtain ⟨A, hA⟩ := h (ZMod 47) ℤ tree tree_concave hsize
  exact no_rank39_score_representation ⟨A, fun s _ => hA s⟩

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.LinearFieldSizeRefutation

end
