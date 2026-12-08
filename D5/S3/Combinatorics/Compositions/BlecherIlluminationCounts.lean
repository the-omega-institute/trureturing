/- GID: D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/BlecherIlluminationCounts
   mirror-E: none(waiver:symbolic-composition-proof)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.BlecherIllumination]
   utility: none
   digest: Two marked-object bijections yield an additive identity for lit cells. -/

import D5.S3.Combinatorics.Compositions.BlecherIllumination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum

/-! Aggregate counts for northwest illumination of integer compositions. -/

namespace BlecherIllumination

open Finset
open scoped BigOperators

private theorem card_markedNode (n : ℕ) : Fintype.card (MarkedNode n) = totalNodes n := by
  rw [Fintype.card_sigma, totalNodes]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.card_sigma, nodeCount]
  simp only [Fintype.card_coe]
  exact Fin.sum_univ_eq_sum_range (fun j => (litNodeHeights c j).card) c.length

private theorem card_fin_subtype_eq_sum_range (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    Fintype.card {j : Fin k // p (j : ℕ)} =
      ∑ j ∈ range k, if p j then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j => if p j then 1 else 0) k

private theorem card_markedRecord (n : ℕ) : Fintype.card (MarkedRecord n) = totalColumns n := by
  rw [Fintype.card_sigma, totalColumns]
  exact Finset.sum_congr rfl fun c _ =>
    card_fin_subtype_eq_sum_range c.length (StrictRecord c)

private theorem card_markedNonfirstRecord (n : ℕ) :
    Fintype.card (MarkedNonfirstRecord n) =
      ∑ c : Composition n, ∑ j ∈ range c.length, if 0 < j ∧ StrictRecord c j then 1 else 0 := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun c _ =>
    card_fin_subtype_eq_sum_range c.length (fun j => 0 < j ∧ StrictRecord c j)

private theorem card_markedLargeJump (n : ℕ) :
    Fintype.card (MarkedLargeJump n) = ∑ c : Composition n, largeJumpCount c := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun c _ =>
    card_fin_subtype_eq_sum_range c.length (LargeJump c)

private abbrev IsTopNode {n : ℕ} (x : MarkedNode n) : Prop :=
  (x.2.2 : ℕ) = height x.1 (x.2.1 : ℕ)

private theorem markedNode_ext {n : ℕ} {x y : MarkedNode n}
    (hc : x.1 = y.1) (hj : (x.2.1 : ℕ) = (y.2.1 : ℕ))
    (hh : (x.2.2 : ℕ) = (y.2.2 : ℕ)) : x = y := by
  rcases x with ⟨c, j, h⟩
  rcases y with ⟨d, k, b⟩
  change c = d at hc
  subst d
  have hj' : j = k := Fin.ext hj
  subst k
  have hh' : h = b := Subtype.ext hh
  subst b
  rfl

private def topNodeEquiv (n : ℕ) : {x : MarkedNode n // IsTopNode x} ≃ MarkedRecord n where
  toFun := by
    rintro ⟨⟨c, j, h⟩, htop⟩
    change (h : ℕ) = height c j at htop
    have hvis := (mem_litNodeHeights c (Nat.le_of_lt j.isLt)).mp h.property
    refine ⟨c, ⟨j, (strictRecord_iff c j).mpr ?_⟩⟩
    rw [skewHeight, ← htop]
    exact hvis.2.2
  invFun := by
    rintro ⟨c, j, hrecord⟩
    have hmem : height c j ∈ litNodeHeights c j :=
      (mem_litNodeHeights c (Nat.le_of_lt j.isLt)).mpr
        ⟨height_pos c j.isLt, le_rfl, (strictRecord_iff c j).mp hrecord⟩
    exact ⟨⟨c, j, ⟨height c j, hmem⟩⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨c, j, h⟩, htop⟩
    change (h : ℕ) = height c j at htop
    apply Subtype.ext
    exact markedNode_ext rfl rfl htop.symm
  right_inv := by
    rintro ⟨c, j, hrecord⟩
    rfl

/-- Replacing the marked part preserves the mark when the new part contains its height. -/
private def replaceMarkedNode {n m : ℕ} (x : MarkedNode n) (a : ℕ) (ha : 0 < a)
    (hw : n + a = m + height x.1 (x.2.1 : ℕ)) (hfit : (x.2.2 : ℕ) ≤ a) :
    MarkedNode m := by
  rcases x with ⟨c, j, h⟩
  let d := replacePart c j a j.isLt ha hw
  have hlen : d.length = c.length := replacePart_length c _ _ _ _ _
  have hj : (j : ℕ) < d.length := hlen.symm ▸ j.isLt
  have hpref : prefixMax d j = prefixMax c j := prefixMax_replacePart c j.isLt ha hw le_rfl
  have hpart : height d j = a := height_replacePart_self c _ _ _ _ _
  have hvis := (mem_litNodeHeights c (Nat.le_of_lt j.isLt)).mp h.property
  refine ⟨d, ⟨(j : ℕ), hj⟩, ⟨(h : ℕ), ?_⟩⟩
  exact (mem_litNodeHeights d (Nat.le_of_lt hj)).mpr
    ⟨hvis.1, hpart.symm ▸ hfit, hpref.symm ▸ hvis.2.2⟩

private def lowerNode (n : ℕ) (x : {x : MarkedNode (n + 1) // ¬ IsTopNode x}) :
    MarkedNode n := by
  rcases x with ⟨⟨c, j, h⟩, htop⟩
  change (h : ℕ) ≠ height c j at htop
  have hvis := (mem_litNodeHeights c (Nat.le_of_lt j.isLt)).mp h.property
  have hpos := hvis.1
  have hle := hvis.2.1
  have ha : 0 < height c j - 1 := by omega
  have hw : (n + 1) + (height c j - 1) = n + height c j := by omega
  have hfit : (h : ℕ) ≤ height c j - 1 := by omega
  exact replaceMarkedNode ⟨c, j, h⟩ (height c j - 1) ha hw hfit

private def raiseNode (n : ℕ) (x : MarkedNode n) :
    {x : MarkedNode (n + 1) // ¬ IsTopNode x} := by
  rcases x with ⟨c, j, h⟩
  have hle := ((mem_litNodeHeights c (Nat.le_of_lt j.isLt)).mp h.property).2.1
  have ha : 0 < height c j + 1 := Nat.succ_pos _
  have hw : n + (height c j + 1) = (n + 1) + height c j := by omega
  have hfit : (h : ℕ) ≤ height c j + 1 := by omega
  refine ⟨replaceMarkedNode ⟨c, j, h⟩ (height c j + 1) ha hw hfit, ?_⟩
  change (h : ℕ) ≠ height (replacePart c j (height c j + 1) j.isLt ha hw) j
  rw [height_replacePart_self]
  omega

private def nonTopNodeEquiv (n : ℕ) :
    {x : MarkedNode (n + 1) // ¬ IsTopNode x} ≃ MarkedNode n where
  toFun := lowerNode n
  invFun := raiseNode n
  left_inv := by
    rintro ⟨⟨c, j, h⟩, htop⟩
    apply Subtype.ext
    apply markedNode_ext
    · apply Composition.ext
      change ((c.blocks.set j (height c j - 1)).set j
        (height (lowerNode n ⟨⟨c, j, h⟩, htop⟩).1 j + 1)) = c.blocks
      have hedit : height (lowerNode n ⟨⟨c, j, h⟩, htop⟩).1 j = height c j - 1 := by
        change (c.blocks.set j (height c j - 1))[(j : ℕ)]?.getD 0 = _
        simp only [List.getElem?_set_self j.isLt, Option.getD_some]
      have hpos := height_pos c j.isLt
      have hrestore : height c j - 1 + 1 = height c j := by omega
      rw [hedit, List.set_set, hrestore, height_eq_getElem c j.isLt, List.set_getElem_self j.isLt]
    · rfl
    · rfl
  right_inv := by
    rintro ⟨c, j, h⟩
    apply markedNode_ext
    · apply Composition.ext
      change ((c.blocks.set j (height c j + 1)).set j
        (height (raiseNode n ⟨c, j, h⟩).1.1 j - 1)) = c.blocks
      have hedit : height (raiseNode n ⟨c, j, h⟩).1.1 j = height c j + 1 := by
        change (c.blocks.set j (height c j + 1))[(j : ℕ)]?.getD 0 = _
        simp only [List.getElem?_set_self j.isLt, Option.getD_some]
      rw [hedit, Nat.add_sub_cancel, List.set_set, height_eq_getElem c j.isLt,
        List.set_getElem_self j.isLt]
    · rfl
    · rfl

/-- A top mark is a strict record. Lowering a non-top marked part leaves a lit mark
in a composition of one lower weight. -/
private def markedNodeSuccEquiv (n : ℕ) :
    MarkedNode (n + 1) ≃ MarkedRecord (n + 1) ⊕ MarkedNode n :=
  (Equiv.sumCompl (IsTopNode (n := n + 1))).symm.trans
    (Equiv.sumCongr (topNodeEquiv (n + 1)) (nonTopNodeEquiv n))

private theorem totalNodes_succ (n : ℕ) :
    totalNodes (n + 1) = totalNodes n + totalColumns (n + 1) := by
  rw [← card_markedNode (n + 1), Fintype.card_congr (markedNodeSuccEquiv n),
    Fintype.card_sum, card_markedRecord, card_markedNode]
  exact Nat.add_comm _ _

private theorem columnCount_eq_nonfirst_add_one {n : ℕ} (c : Composition n) (hn : 0 < n) :
    columnCount c =
      (∑ j ∈ range c.length, if 0 < j ∧ StrictRecord c j then 1 else 0) + 1 := by
  have hlen := c.length_pos_iff.mpr hn
  have hzero : StrictRecord c 0 := by
    change 0 < recordJump c 0
    rw [recordJump_zero]
    exact height_pos c hlen
  have hfirst : (∑ j ∈ range c.length, if j = 0 then (1 : ℕ) else 0) = 1 := by
    calc
      _ = (if (0 : ℕ) = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_eq_single_of_mem 0 (mem_range.mpr hlen)
        intro j _ hj
        simp [hj]
      _ = 1 := by simp
  calc
    columnCount c = ∑ j ∈ range c.length,
        ((if 0 < j ∧ StrictRecord c j then 1 else 0) + if j = 0 then 1 else 0) := by
      unfold columnCount
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 0
      · subst j
        have hnot : ¬ (0 < (0 : ℕ) ∧ StrictRecord c 0) := fun h => (Nat.lt_irrefl 0) h.1
        rw [ite_eq_left hzero, ite_eq_right hnot, ite_eq_left rfl, zero_add]
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
        simp [hj, hjpos]
    _ = _ := by rw [Finset.sum_add_distrib, hfirst]

/-- Every composition of positive weight contributes one first record. -/
private theorem totalColumns_succ_eq_card_markedNonfirstRecord_add_pow (n : ℕ) :
    totalColumns (n + 1) = Fintype.card (MarkedNonfirstRecord (n + 1)) + 2 ^ n := by
  rw [totalColumns, card_markedNonfirstRecord]
  calc
    _ = ∑ c : Composition (n + 1),
        ((∑ j ∈ range c.length, if 0 < j ∧ StrictRecord c j then 1 else 0) + 1) :=
      Finset.sum_congr rfl fun c _ => columnCount_eq_nonfirst_add_one c (Nat.succ_pos n)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [composition_card]

private theorem totalCells_add_card_markedLargeJump (n : ℕ) :
    totalCells n + Fintype.card (MarkedLargeJump n) = totalNodes n := by
  rw [card_markedLargeJump, totalCells, totalNodes, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => cellCount_add_largeJumpCount c

private theorem totalCells_add_totalColumns_succ (n : ℕ) :
    totalCells (n + 2) + totalColumns (n + 1) = totalNodes (n + 2) + 2 ^ n := by
  rw [totalColumns_succ_eq_card_markedNonfirstRecord_add_pow, ← Nat.add_assoc,
    ← Fintype.card_congr (nonfirstJumpEquiv (n + 1)), totalCells_add_card_markedLargeJump]

/-- Additive aggregate form of the northwest cell correction at every weight (n+2). -/
theorem totalCells_add_totalNodes_succ (n : ℕ) :
    totalCells (n + 2) + totalNodes (n + 1) =
      totalNodes (n + 2) + totalNodes n + 2 ^ n := by
  have hnodes := totalNodes_succ n
  have hcells := totalCells_add_totalColumns_succ n
  omega

end BlecherIllumination
