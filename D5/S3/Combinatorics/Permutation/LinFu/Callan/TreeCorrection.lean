/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeCorrection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/TreeCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transporting stream correction to trees gives a leaf-preserving threshold equivalence. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeReadouts

/-! Transporting stream correction to trees gives a leaf-preserving threshold equivalence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- The paper's parent statistic. The singleton has no parent. -/
def Tree.parentStat (t : Tree) : Nat := (t.lastParent.map (· + 1)).getD 0

private theorem streamToTree_parentStat {m : Nat} (x : Streams m) (hm : 0 < m) :
    (streamToTree x).1.parentStat = parentPlusOne x.1 := by
  simp [Tree.parentStat, streamToTree_lastParentPlusOne x hm]

private theorem treeToStream_firstLeaf {m : Nat} (t : Trees m) :
    firstLeaf (treeToStream t).1 = t.1.firstLeaf := by
  have he := (streamTreeEquiv m).apply_symm_apply t
  change streamToTree (treeToStream t) = t at he
  rw [← streamToTree_firstLeaf, he]

private theorem treeToStream_parentStat {m : Nat} (t : Trees m) (hm : 0 < m) :
    parentPlusOne (treeToStream t).1 = t.1.parentStat := by
  have he := (streamTreeEquiv m).apply_symm_apply t
  change streamToTree (treeToStream t) = t at he
  rw [← streamToTree_parentStat _ hm, he]

abbrev TreeThresholdSource (m s : Nat) :=
  {t : Trees m // s ≤ t.1.firstLeaf ∧ s < t.1.parentStat}

abbrev TreeThresholdTarget (m s : Nat) :=
  {t : Trees m // s < t.1.firstLeaf}

def thresholdSourceTreeEquiv (m s : Nat) (hm : 0 < m) :
    {x : Word // ThresholdSource m s x} ≃ TreeThresholdSource m s where
  toFun x :=
    let y : Streams m := ⟨x.1, x.2.1, x.2.2.1⟩
    ⟨streamToTree y, by
      rw [streamToTree_firstLeaf, streamToTree_parentStat y hm]
      exact x.2.2.2⟩
  invFun t :=
    let y := treeToStream t.1
    ⟨y.1, by
      refine ⟨y.2.1, y.2.2, ?_⟩
      dsimp only [y]
      rw [treeToStream_firstLeaf, treeToStream_parentStat t.1 hm]
      exact t.2⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : Streams m => z.1) ((streamTreeEquiv m).symm_apply_apply ⟨x.1, x.2.1, x.2.2.1⟩)
  right_inv t := by
    apply Subtype.ext
    exact (streamTreeEquiv m).apply_symm_apply t.1

def thresholdTargetTreeEquiv (m s : Nat) :
    {x : Word // ThresholdTarget m s x} ≃ TreeThresholdTarget m s where
  toFun x :=
    let y : Streams m := ⟨x.1, x.2.1, x.2.2.1⟩
    ⟨streamToTree y, by
      rw [streamToTree_firstLeaf]
      exact x.2.2.2⟩
  invFun t :=
    let y := treeToStream t.1
    ⟨y.1, by
      refine ⟨y.2.1, y.2.2, ?_⟩
      dsimp only [y]
      rw [treeToStream_firstLeaf]
      exact t.2⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : Streams m => z.1) ((streamTreeEquiv m).symm_apply_apply ⟨x.1, x.2.1, x.2.2.1⟩)
  right_inv t := by
    apply Subtype.ext
    exact (streamTreeEquiv m).apply_symm_apply t.1

/-- The compiled local correction on the paper's independently specified trees. -/
def treeThresholdEquiv (m s : Nat) (hs : s < m) :
    TreeThresholdSource m s ≃ TreeThresholdTarget m s :=
  ((thresholdSourceTreeEquiv m s (by omega)).symm.trans
    (thresholdEquiv m s hs)).trans (thresholdTargetTreeEquiv m s)

theorem treeThresholdEquiv_leafCount {m s : Nat} (hs : s < m) (x : TreeThresholdSource m s) :
    (treeThresholdEquiv m s hs x).1.1.leafLabels.length = x.1.1.leafLabels.length := by
  let y := (thresholdSourceTreeEquiv m s (show 0 < m by omega)).symm x
  let z := thresholdEquiv m s hs y
  have hsrc : (thresholdSourceTreeEquiv m s _ y).1 = x.1 :=
    congrArg Subtype.val ((thresholdSourceTreeEquiv m s _).apply_symm_apply x)
  have hm : m ≠ 0 := by omega
  change (thresholdTargetTreeEquiv m s z).1.1.leafLabels.length = x.1.1.leafLabels.length
  rw [← hsrc]
  change (streamToTree (⟨z.1, z.2.1, z.2.2.1⟩ : Streams m)).1.leafLabels.length =
    (streamToTree (⟨y.1, y.2.1, y.2.2.1⟩ : Streams m)).1.leafLabels.length
  simp only [streamToTree_leafCount, hm, ite_false]
  exact threshold_leaves hs y

theorem treeThresholdEquiv_stat {m s : Nat} (hs : s < m) (x : TreeThresholdSource m s) :
    D s (treeToStream (treeThresholdEquiv m s hs x).1).1 = C s (treeToStream x.1).1 := by
  let y := (thresholdSourceTreeEquiv m s (show 0 < m by omega)).symm x
  let z := thresholdEquiv m s hs y
  have he := (thresholdTargetTreeEquiv m s).symm_apply_apply z
  have hz : (treeToStream (treeThresholdEquiv m s hs x).1).1 = z.1 := congrArg Subtype.val he
  rw [hz]
  exact threshold_stat hs y

theorem treeThresholdEquiv_zero {m : Nat} (hm : 0 < m) (X : TreeThresholdSource m 0) :
    (treeThresholdEquiv m 0 hm X).1 = X.1 := by
  apply (streamTreeEquiv m).symm.injective
  apply Subtype.ext
  let x := (thresholdSourceTreeEquiv m 0 hm).symm X
  let u := thresholdEquiv m 0 hm x
  have he := congrArg Subtype.val ((thresholdTargetTreeEquiv m 0).symm_apply_apply u)
  change (treeToStream (treeThresholdEquiv m 0 hm X).1).1 = u.1 at he
  exact he.trans (thresholdEquiv_apply hm x)

end D5.S3.Combinatorics.Permutation.LinFu.Callan
