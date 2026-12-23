/- GID: D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DesignatedSummandRotation/FiniteBetaSets
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Finite beta sets, two-runner decomposition, signed charge and runner capacity. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith

/-! Finite beta sets and two-runner decomposition for Yaqubi and Mirzavaziri,
*Partitions with designated summands: k-tuples and their congruences*
(arXiv:2611.05623v2, Problem 6.5), using the two-quotient in Hao
(arXiv:2103.02135v1, Lemma 3.1). The ranked enumeration and reversal of rows
also appear in
`D5.S3.Combinatorics.Partitions.KPlancherelComplement.exists_abacus_translate`.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.DesignatedSummandRotation

namespace MarkedTupleBetaSet

open scoped BigOperators

/-- Subtracting the zero-based rank from a strictly increasing natural-valued
enumeration gives a weakly increasing integer-valued sequence. -/
private theorem rankSubMonotone {t : ℕ} {e : Fin t → ℕ} (he : StrictMono e) :
    Monotone (fun i : Fin t => (e i : ℤ) - (i.val : ℤ)) := by
  cases t with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h : e i.castSucc < e i.succ := he Fin.castSucc_lt_succ
    change (e i.castSucc : ℤ) - (i.castSucc.val : ℤ) ≤
      (e i.succ : ℤ) - (i.succ.val : ℤ)
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

/-- Every value in the enumeration is at least its zero-based rank. -/
theorem rank_le {t : ℕ} {e : Fin t → ℕ} (he : StrictMono e) (i : Fin t) : i.val ≤ e i := by
  cases t with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h := rankSubMonotone he (Fin.zero_le i)
    change (e 0 : ℤ) - ((0 : Fin (n + 1)).val : ℤ) ≤
      (e i : ℤ) - (i.val : ℤ) at h
    simp only [Fin.val_zero, Int.natCast_zero, sub_zero] at h
    omega

private theorem rankSubNatMonotone {t : ℕ} {e : Fin t → ℕ} (he : StrictMono e) :
    Monotone (fun i : Fin t => e i - i.val) := by
  intro i j hij
  have h := rankSubMonotone he hij
  change (e i : ℤ) - (i.val : ℤ) ≤ (e j : ℤ) - (j.val : ℤ) at h
  have hi := rank_le he i
  have hj := rank_le he j
  rw [← Int.ofNat_sub hi, ← Int.ofNat_sub hj] at h
  exact Int.ofNat_le.mp h

/-- A finite beta set with the specified padding length. -/
abbrev BetaSet (t : ℕ) := {B : Finset ℕ // B.card = t}

/-- Nonincreasing row lengths indexed from the top, with trailing zero rows allowed. -/
abbrev PaddedRows (t : ℕ) := {rows : Fin t → ℕ // Antitone rows}

private def betaEntry {t : ℕ} (rows : PaddedRows t) (i : Fin t) : ℕ :=
  rows.1 i.rev + i.val

private theorem betaEntry_strictMono {t : ℕ} (rows : PaddedRows t) :
    StrictMono (betaEntry rows) := by
  intro i j hij
  have hrows : rows.1 i.rev ≤ rows.1 j.rev := rows.2 (Fin.rev_le_rev.mpr hij.le)
  exact Nat.add_lt_add_of_le_of_lt hrows (show i.val < j.val from hij)

private def betaEmbedding {t : ℕ} (rows : PaddedRows t) : Fin t ↪ ℕ :=
  ⟨betaEntry rows, (betaEntry_strictMono rows).injective⟩

private def rowsToBeta {t : ℕ} (rows : PaddedRows t) : BetaSet t :=
  ⟨Finset.univ.map (betaEmbedding rows), by
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

private def betaToRows {t : ℕ} (B : BetaSet t) : PaddedRows t :=
  ⟨fun i => B.1.orderEmbOfFin B.2 i.rev - i.rev.val, by
    intro i j hij
    exact rankSubNatMonotone (B.1.orderEmbOfFin B.2).strictMono (Fin.rev_le_rev.mpr hij)⟩

private theorem orderEmbOfFin_rowsToBeta {t : ℕ} (rows : PaddedRows t) :
    betaEntry rows = ⇑((rowsToBeta rows).1.orderEmbOfFin (rowsToBeta rows).2) :=
  Finset.orderEmbOfFin_unique (rowsToBeta rows).2
    (fun i => Finset.mem_map_of_mem (betaEmbedding rows) (Finset.mem_univ i))
    (betaEntry_strictMono rows)

/-- Encoding adds the rank to the reversed rows. Decoding subtracts the rank
from the increasing enumeration and reads it in reverse. -/
def rowsBetaEquiv (t : ℕ) : PaddedRows t ≃ BetaSet t where
  toFun := rowsToBeta
  invFun := betaToRows
  left_inv rows := by
    apply Subtype.ext
    funext i
    change (rowsToBeta rows).1.orderEmbOfFin (rowsToBeta rows).2 i.rev - i.rev.val = rows.1 i
    rw [← congrFun (orderEmbOfFin_rowsToBeta rows) i.rev]
    simp only [betaEntry, Fin.rev_rev, Nat.add_sub_cancel]
  right_inv B := by
    apply Subtype.ext
    change Finset.univ.map (betaEmbedding (betaToRows B)) = B.1
    calc
      _ = Finset.univ.map (B.1.orderEmbOfFin B.2).toEmbedding := by
        apply congrArg (fun e : Fin t ↪ ℕ => Finset.univ.map e)
        apply Function.Embedding.ext
        intro i
        change (B.1.orderEmbOfFin B.2 i.rev.rev - i.rev.rev.val) + i.val =
          B.1.orderEmbOfFin B.2 i
        rw [Fin.rev_rev, Nat.sub_add_cancel (rank_le (B.1.orderEmbOfFin B.2).strictMono i)]
      _ = B.1 := Finset.map_orderEmbOfFin_univ B.1 B.2

private theorem rows_beta_sum (t : ℕ) (rows : PaddedRows t) :
    (∑ b ∈ (rowsBetaEquiv t rows).1, b) =
      (∑ i : Fin t, rows.1 i) + ∑ i : Fin t, i.val := by
  change (∑ b ∈ Finset.univ.map (betaEmbedding rows), b) = _
  rw [Finset.sum_map]
  change (∑ i : Fin t, (rows.1 i.rev + i.val)) = _
  have hrev : (∑ i : Fin t, rows.1 i.rev) = ∑ i : Fin t, rows.1 i :=
    Equiv.sum_comp Fin.revPerm rows.1
  rw [Finset.sum_add_distrib, hrev]

/-- Young diagrams with at most `t` nonzero rows. -/
abbrev RowsAtMost (t : ℕ) := {μ : YoungDiagram // μ.colLen 0 ≤ t}

private theorem rowLen_eq_zero_of_colLen_le (μ : YoungDiagram) {i : ℕ}
    (hi : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hrow
  have hcell : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hrow
  exact (Nat.not_lt_of_ge hi) (YoungDiagram.mem_iff_lt_colLen.mp hcell)

private def diagramToRows {t : ℕ} (μ : RowsAtMost t) : PaddedRows t :=
  ⟨fun i => μ.1.rowLen i.val, fun i j hij => μ.1.rowLen_anti i.val j.val hij⟩

private def rowsToDiagram {t : ℕ} (rows : PaddedRows t) : RowsAtMost t := by
  let w := List.ofFn rows.1
  have hw : w.SortedGE := List.sortedGE_ofFn_iff.mpr rows.2
  refine ⟨YoungDiagram.ofRowLens w hw, ?_⟩
  apply Nat.le_of_not_lt
  intro ht
  have hcell : (t, 0) ∈ YoungDiagram.ofRowLens w hw :=
    YoungDiagram.mem_iff_lt_colLen.mpr ht
  obtain ⟨hi, _⟩ := YoungDiagram.mem_ofRowLens.mp hcell
  exact (Nat.lt_irrefl t) (by simpa only [w, List.length_ofFn] using hi)

private theorem rowLen_rowsToDiagram {t : ℕ} (rows : PaddedRows t) (i : Fin t) :
    (rowsToDiagram rows).1.rowLen i.val = rows.1 i := by
  have hi : i.val < (List.ofFn rows.1).length := by
    simpa only [List.length_ofFn] using i.isLt
  change (YoungDiagram.ofRowLens (List.ofFn rows.1)
    (List.sortedGE_ofFn_iff.mpr rows.2)).rowLen i.val = rows.1 i
  rw [YoungDiagram.rowLen_ofRowLens (w := List.ofFn rows.1) ⟨i.val, hi⟩]
  change (List.ofFn rows.1).get ⟨i.val, hi⟩ = rows.1 i
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta]

private def diagramRowsEquiv (t : ℕ) : RowsAtMost t ≃ PaddedRows t where
  toFun := diagramToRows
  invFun := rowsToDiagram
  left_inv μ := by
    apply Subtype.ext
    apply YoungDiagram.ext
    apply Finset.ext
    rintro ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < t
    · have h := rowLen_rowsToDiagram (diagramToRows μ) ⟨i, hi⟩
      change (rowsToDiagram (diagramToRows μ)).1.rowLen i = μ.1.rowLen i at h
      rw [h]
    · have h := Nat.le_of_not_lt hi
      rw [rowLen_eq_zero_of_colLen_le _ ((rowsToDiagram (diagramToRows μ)).2.trans h),
        rowLen_eq_zero_of_colLen_le _ (μ.2.trans h)]
  right_inv rows := by
    apply Subtype.ext
    funext i
    exact rowLen_rowsToDiagram rows i

/-- Young diagram beta sets with a fixed number of padded rows. -/
def betaEquiv (t : ℕ) : RowsAtMost t ≃ BetaSet t :=
  (diagramRowsEquiv t).trans (rowsBetaEquiv t)

theorem beta_sum (t : ℕ) (μ : RowsAtMost t) :
    (∑ b ∈ (betaEquiv t μ).1, b) = μ.1.card + ∑ i ∈ Finset.range t, i := by
  have hcard : (∑ i ∈ Finset.range (μ.1.colLen 0), μ.1.rowLen i) = μ.1.card := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hpadded : (∑ i ∈ Finset.range (μ.1.colLen 0), μ.1.rowLen i) =
      ∑ i ∈ Finset.range t, μ.1.rowLen i := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr μ.2)
    intro i _ hi
    apply rowLen_eq_zero_of_colLen_le
    exact Nat.le_of_not_lt (fun h => hi (Finset.mem_range.mpr h))
  change (∑ b ∈ (rowsBetaEquiv t (diagramToRows μ)).1, b) = _
  rw [rows_beta_sum]
  change (∑ i : Fin t, μ.1.rowLen i.val) + (∑ i : Fin t, i.val) = _
  rw [Fin.sum_univ_eq_sum_range μ.1.rowLen t, Fin.sum_univ_eq_sum_range (fun i : ℕ => i) t,
    ← hpadded, hcard]

end MarkedTupleBetaSet

namespace MarkedTupleBetaRunners

open scoped BigOperators

private def splitRunner (B : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (B.filter (fun x => x % 2 = r)).image (fun x => x / 2)

/-- Split a finite beta set by parity and divide each position by two.
The even runner comes first. -/
def splitRunners (B : Finset ℕ) : Finset ℕ × Finset ℕ :=
  (splitRunner B 0, splitRunner B 1)

private def runnerEmbedding (r : ℕ) : ℕ ↪ ℕ where
  toFun q := 2 * q + r
  inj' := by
    intro a b h
    change 2 * a + r = 2 * b + r at h
    omega

private theorem mem_splitRunner {B : Finset ℕ} {r q : ℕ} (hr : r < 2) :
    q ∈ splitRunner B r ↔ 2 * q + r ∈ B := by
  change q ∈ (B.filter (fun x => x % 2 = r)).image (fun x => x / 2) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hdiv⟩
    obtain ⟨hxB, hmod⟩ := Finset.mem_filter.mp hx
    have hpos : 2 * q + r = x := by omega
    rw [hpos]
    exact hxB
  · intro hq
    refine ⟨2 * q + r, Finset.mem_filter.mpr ⟨hq, ?_⟩, ?_⟩
    · omega
    · omega

private theorem mem_runnerMap {A : Finset ℕ} {r x : ℕ} (hr : r < 2) :
    x ∈ A.map (runnerEmbedding r) ↔ x % 2 = r ∧ x / 2 ∈ A := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q, hq, hpos⟩
    change 2 * q + r = x at hpos
    have hdiv : x / 2 = q := by omega
    exact ⟨by omega, by simpa only [hdiv] using hq⟩
  · rintro ⟨hmod, hq⟩
    refine ⟨x / 2, hq, ?_⟩
    change 2 * (x / 2) + r = x
    omega

/-- Restore even and odd positions and take their disjoint union. -/
def mergeRunners (even odd : Finset ℕ) : Finset ℕ :=
  (even.map (runnerEmbedding 0)).disjUnion (odd.map (runnerEmbedding 1)) (by
    apply Finset.disjoint_left.mpr
    intro x hEven hOdd
    have h0 := ((mem_runnerMap (by decide : 0 < 2)).mp hEven).1
    have h1 := ((mem_runnerMap (by decide : 1 < 2)).mp hOdd).1
    omega)

private theorem mem_mergeRunners {even odd : Finset ℕ} {x : ℕ} :
    x ∈ mergeRunners even odd ↔
      (x % 2 = 0 ∧ x / 2 ∈ even) ∨ (x % 2 = 1 ∧ x / 2 ∈ odd) := by
  rw [mergeRunners, Finset.mem_disjUnion, mem_runnerMap (by decide : 0 < 2),
    mem_runnerMap (by decide : 1 < 2)]

/-- Finite beta sets are equivalent to ordered pairs of finite runners. -/
def runnerEquiv : Finset ℕ ≃ Finset ℕ × Finset ℕ where
  toFun := splitRunners
  invFun runners := mergeRunners runners.1 runners.2
  left_inv B := by
    apply Finset.ext
    intro x
    change x ∈ mergeRunners (splitRunner B 0) (splitRunner B 1) ↔ x ∈ B
    rw [mem_mergeRunners, mem_splitRunner (by decide : 0 < 2),
      mem_splitRunner (by decide : 1 < 2)]
    by_cases hEven : x % 2 = 0
    · have hpos : 2 * (x / 2) + 0 = x := by omega
      rw [hpos]
      simp [hEven]
    · have hOdd : x % 2 = 1 := by omega
      have hpos : 2 * (x / 2) + 1 = x := by omega
      rw [hpos]
      simp [hOdd]
  right_inv := by
    rintro ⟨even, odd⟩
    apply Prod.ext
    · change splitRunner (mergeRunners even odd) 0 = even
      apply Finset.ext
      intro q
      rw [mem_splitRunner (by decide : 0 < 2), mem_mergeRunners]
      have hmod : (2 * q + 0) % 2 = 0 := by omega
      have hdiv : (2 * q + 0) / 2 = q := by omega
      simp only [hmod, hdiv, eq_self, Nat.zero_ne_one, true_and, false_and, or_false]
    · change splitRunner (mergeRunners even odd) 1 = odd
      apply Finset.ext
      intro q
      rw [mem_splitRunner (by decide : 1 < 2), mem_mergeRunners]
      have hmod : (2 * q + 1) % 2 = 1 := by omega
      have hdiv : (2 * q + 1) / 2 = q := by omega
      simp only [hmod, hdiv, eq_self, Nat.one_ne_zero, true_and, false_and, false_or]

theorem merge_card (even odd : Finset ℕ) :
    (mergeRunners even odd).card = even.card + odd.card := by
  rw [mergeRunners, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

theorem merge_sum (even odd : Finset ℕ) :
    (∑ x ∈ mergeRunners even odd, x) =
      2 * ((∑ q ∈ even, q) + (∑ q ∈ odd, q)) + odd.card := by
  rw [mergeRunners, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  have runnerEmbedding_apply (r q : ℕ) : runnerEmbedding r q = 2 * q + r := rfl
  simp only [runnerEmbedding_apply, Nat.add_zero, Nat.two_mul, Finset.sum_add_distrib,
    ← Finset.card_eq_sum_ones]
  omega

end MarkedTupleBetaRunners

namespace MarkedTupleBetaCharge

open scoped BigOperators

open MarkedTupleBetaRunners (mergeRunners merge_sum)

theorem packed_sum (a b : ℕ) :
    (∑ x ∈ mergeRunners (Finset.range a) (Finset.range b), x) =
      2 * ((∑ i ∈ Finset.range a, i) + (∑ i ∈ Finset.range b, i)) + b := by
  simpa only [Finset.card_range] using merge_sum (Finset.range a) (Finset.range b)

private theorem two_mul_range_sum (n : ℕ) :
    2 * ((∑ i ∈ Finset.range n, i : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hsum : 2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
    rw [Finset.sum_range_id, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]
  have hpred : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, hpred] using
    congrArg (fun m : ℕ => (m : ℤ)) hsum

/-- The difference between the packed beta sum and the empty diagram's beta sum. -/
theorem packed_sum_sub_range_sum {a b t h : ℕ} (ht : t = 2 * h) (hab : a + b = t) :
    ((∑ x ∈ mergeRunners (Finset.range a) (Finset.range b), x : ℕ) : ℤ) -
      ((∑ i ∈ Finset.range t, i : ℕ) : ℤ) =
        2 * ((a : ℤ) - (h : ℤ)) ^ 2 - ((a : ℤ) - (h : ℤ)) := by
  let d : ℤ := (a : ℤ) - (h : ℤ)
  change _ = 2 * d ^ 2 - d
  have ha : (a : ℤ) = (h : ℤ) + d := by
    dsimp only [d]
    omega
  have hb : (b : ℤ) = (h : ℤ) - d := by
    dsimp only [d]
    omega
  have ht' : (t : ℤ) = 2 * (h : ℤ) := by omega
  have hEven := two_mul_range_sum a
  have hOdd := two_mul_range_sum b
  have hTotal := two_mul_range_sum t
  rw [ha] at hEven
  rw [hb] at hOdd
  rw [ht'] at hTotal
  rw [packed_sum]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hb]
  nlinarith only [hEven, hOdd, hTotal]

/-- The correction has residue zero or one for every integer runner imbalance. -/
theorem charge_mod_three (d : ℤ) :
    (2 * d ^ 2 - d) % 3 = 0 ∨ (2 * d ^ 2 - d) % 3 = 1 := by
  have hd := (Int.mod_modEq d 3).symm
  have hcharge := (((hd.pow 2).mul_left 2).sub hd).eq
  have hres : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hres with h0 | h1 | h2
  · left
    rw [hcharge, h0] <;> decide
  · right
    rw [hcharge, h1] <;> decide
  · left
    rw [hcharge, h2] <;> decide

end MarkedTupleBetaCharge

namespace MarkedTupleFixedRunnerEquiv

open scoped BigOperators

open MarkedTupleBetaSet (BetaSet RowsAtMost betaEquiv beta_sum)
open MarkedTupleBetaRunners (runnerEquiv mergeRunners merge_card merge_sum)
open MarkedTupleBetaCharge (packed_sum packed_sum_sub_range_sum)

private abbrev RunnersWithTotal (t : ℕ) :=
  {r : Finset ℕ × Finset ℕ // r.1.card + r.2.card = t}

/-- The split and merge preserve total cardinality. Their inverse laws restrict
to the fixed-cardinality subtypes by subtype extensionality. -/
private def splitEquiv (t : ℕ) : BetaSet t ≃ RunnersWithTotal t :=
  runnerEquiv.subtypeEquiv (fun B => by
    have h : mergeRunners (runnerEquiv B).1 (runnerEquiv B).2 = B :=
      runnerEquiv.symm_apply_apply B
    rw [← merge_card, h])

private def indexEquiv (t : ℕ) :
    RunnersWithTotal t ≃ (Σ a : Fin (t + 1), BetaSet a.val × BetaSet (t - a.val)) where
  toFun r := by
    have h : r.val.1.card + r.val.2.card = t := r.property
    refine ⟨⟨r.val.1.card, by omega⟩, (⟨r.val.1, rfl⟩, ⟨r.val.2, ?_⟩)⟩
    change r.val.2.card = t - r.val.1.card
    omega
  invFun r := by
    refine ⟨(r.2.1.val, r.2.2.val), ?_⟩
    change r.2.1.val.card + r.2.2.val.card = t
    rw [r.2.1.property, r.2.2.property]
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ r.1.isLt)
  left_inv r := by
    apply Subtype.ext
    exact Prod.ext rfl rfl
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨⟨even, he⟩, ⟨odd, ho⟩⟩⟩
    change even.card = a at he
    subst a
    rfl

private def decodeEquiv (t : ℕ) :
    (Σ a : Fin (t + 1), BetaSet a.val × BetaSet (t - a.val)) ≃
      (Σ a : Fin (t + 1), RowsAtMost a.val × RowsAtMost (t - a.val)) :=
  Equiv.sigmaCongrRight fun a =>
    Equiv.prodCongr (betaEquiv a.val).symm (betaEquiv (t - a.val)).symm

/-- Split the padded beta set and decode the even and odd runners in order.
The index is the number of even positions in the original beta set. -/
def fixedRunnerEquiv (t : ℕ) :
    RowsAtMost t ≃ (Σ a : Fin (t + 1), RowsAtMost a.val × RowsAtMost (t - a.val)) :=
  (betaEquiv t).trans ((splitEquiv t).trans ((indexEquiv t).trans (decodeEquiv t)))

private theorem merged_weight {t h : ℕ} (ht : t = 2 * h)
    (q : Σ a : Fin (t + 1), RowsAtMost a.val × RowsAtMost (t - a.val)) :
    let d : ℤ := (q.1.val : ℤ) - (h : ℤ)
    (((fixedRunnerEquiv t).symm q).val.card : ℤ) =
      2 * ((q.2.1.val.card : ℤ) + (q.2.2.val.card : ℤ)) + 2 * d ^ 2 - d := by
  let a := q.1.val
  let b := t - a
  let even := betaEquiv a q.2.1
  let odd := betaEquiv b q.2.2
  let μ := (fixedRunnerEquiv t).symm q
  change (μ.val.card : ℤ) =
    2 * ((q.2.1.val.card : ℤ) + (q.2.2.val.card : ℤ)) +
      2 * ((a : ℤ) - (h : ℤ)) ^ 2 - ((a : ℤ) - (h : ℤ))
  have hab : a + b = t := Nat.add_sub_of_le (Nat.le_of_lt_succ q.1.isLt)
  have hbeta : (betaEquiv t μ).val = mergeRunners even.val odd.val := by
    let B := (splitEquiv t).symm ((indexEquiv t).symm ((decodeEquiv t).symm q))
    calc
      (betaEquiv t μ).val = B.val :=
        congrArg (fun S : BetaSet t => S.val) ((betaEquiv t).apply_symm_apply B)
      _ = mergeRunners even.val odd.val := rfl
  have hEven : (∑ x ∈ even.val, x) = q.2.1.val.card + ∑ i ∈ Finset.range a, i :=
    beta_sum a q.2.1
  have hOdd : (∑ x ∈ odd.val, x) = q.2.2.val.card + ∑ i ∈ Finset.range b, i :=
    beta_sum b q.2.2
  have hTotal := beta_sum t μ
  rw [hbeta, merge_sum, hEven, hOdd, odd.property] at hTotal
  have hTotalInt := congrArg (fun n : ℕ => (n : ℤ)) hTotal
  have hCharge := packed_sum_sub_range_sum ht hab
  rw [packed_sum] at hCharge
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hTotalInt hCharge
  omega

/-- With even padding, the size is twice the total quotient size plus the
signed runner correction. The imbalance is taken in the integers. -/
theorem signed_weight (h : ℕ) (μ : RowsAtMost (2 * h)) :
    let q := fixedRunnerEquiv (2 * h) μ
    let d : ℤ := (q.1.val : ℤ) - (h : ℤ)
    (μ.val.card : ℤ) =
      2 * ((q.2.1.val.card : ℤ) + (q.2.2.val.card : ℤ)) + 2 * d ^ 2 - d := by
  simpa only [Equiv.symm_apply_apply] using
    merged_weight (t := 2 * h) (h := h) rfl (fixedRunnerEquiv (2 * h) μ)

end MarkedTupleFixedRunnerEquiv

namespace MarkedTupleRunnerCapacity

open MarkedTupleBetaSet (RowsAtMost betaEquiv rank_le rowsBetaEquiv)
open MarkedTupleBetaRunners (splitRunners)

/-- A column contains at most as many cells as the whole diagram. -/
theorem colLen_le_card (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_filter_le μ.cells (fun c => c.snd = j)

private theorem betaEquiv_entry {t : ℕ} (μ : RowsAtMost t) (i : Fin t) :
    (betaEquiv t μ).1.orderEmbOfFin (betaEquiv t μ).2 i = μ.1.rowLen i.rev.val + i.val := by
  let B := betaEquiv t μ
  have hrow : ((rowsBetaEquiv t).symm (betaEquiv t μ)).1 i.rev = μ.1.rowLen i.rev.val := by
    unfold betaEquiv
    rw [Equiv.trans_apply, Equiv.symm_apply_apply] <;> with_unfolding_all rfl
  with_unfolding_all
    change B.1.orderEmbOfFin B.2 i.rev.rev - i.rev.rev.val = μ.1.rowLen i.rev.val at hrow
  simp only [Fin.rev_rev] at hrow
  have hrank : i.val ≤ B.1.orderEmbOfFin B.2 i :=
    rank_le (B.1.orderEmbOfFin B.2).strictMono i
  calc
    B.1.orderEmbOfFin B.2 i = (B.1.orderEmbOfFin B.2 i - i.val) + i.val :=
      (Nat.sub_add_cancel hrank).symm
    _ = μ.1.rowLen i.rev.val + i.val := congrArg (fun a : ℕ => a + i.val) hrow

/-- The first `t - N` positions are filled by the padded zero rows. -/
private theorem beta_prefix {t N : ℕ} (μ : RowsAtMost t) (hμ : μ.1.colLen 0 ≤ N) :
    Finset.range (t - N) ⊆ (betaEquiv t μ).1 := by
  intro k hk
  have hk' : k < t - N := Finset.mem_range.mp hk
  let i : Fin t := ⟨k, by omega⟩
  have hi : i.val = k := rfl
  have hrev : N ≤ i.rev.val := by
    rw [Fin.val_rev, hi]
    omega
  have hzero : μ.1.rowLen i.rev.val = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hcell : (i.rev.val, 0) ∈ μ.1 := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    exact (Nat.not_lt_of_ge (hμ.trans hrev)) (YoungDiagram.mem_iff_lt_colLen.mp hcell)
  have hmem := (betaEquiv t μ).1.orderEmbOfFin_mem (betaEquiv t μ).2 i
  simpa only [betaEquiv_entry, hzero, Nat.zero_add, hi] using hmem

private theorem runner_card_of_prefix {B : Finset ℕ} {N r : ℕ}
    (hprefix : Finset.range (2 * N) ⊆ B) (hr : r < 2) :
    N ≤ ((B.filter (fun x => x % 2 = r)).image (fun x => x / 2)).card := by
  have hsubset : Finset.range N ⊆ (B.filter (fun x => x % 2 = r)).image (fun x => x / 2) := by
    intro q hq
    have hq' : q < N := Finset.mem_range.mp hq
    have hpos : 2 * q + r < 2 * N := by omega
    have hmod : (2 * q + r) % 2 = r := by omega
    have hdiv : (2 * q + r) / 2 = q := by omega
    exact Finset.mem_image.mpr
      ⟨2 * q + r, Finset.mem_filter.mpr ⟨hprefix (Finset.mem_range.mpr hpos), hmod⟩, hdiv⟩
  simpa only [Finset.card_range] using Finset.card_le_card hsubset

/-- Regard a diagram of size at most `N` as having `4 * N + 2` padded rows. -/
def paddedDiagram (N : ℕ) (μ : YoungDiagram) (hμ : μ.card ≤ N) : RowsAtMost (4 * N + 2) :=
  ⟨μ, (colLen_le_card μ 0).trans (hμ.trans (by omega))⟩

/-- With global padding `4 * N + 2`, both runners have capacity at least `N`. -/
theorem runner_capacity (N : ℕ) (μ : YoungDiagram) (hμ : μ.card ≤ N) :
    let runners := splitRunners (betaEquiv (4 * N + 2) (paddedDiagram N μ hμ)).1
    N ≤ runners.1.card ∧ N ≤ runners.2.card := by
  let B := (betaEquiv (4 * N + 2) (paddedDiagram N μ hμ)).1
  change N ≤ (splitRunners B).1.card ∧ N ≤ (splitRunners B).2.card
  have hrows : (paddedDiagram N μ hμ).1.colLen 0 ≤ N := (colLen_le_card μ 0).trans hμ
  have hprefix : Finset.range (4 * N + 2 - N) ⊆ B :=
    beta_prefix (paddedDiagram N μ hμ) hrows
  have hlength : 2 * N ≤ 4 * N + 2 - N := by omega
  have hcovered : Finset.range (2 * N) ⊆ B :=
    (Finset.range_subset_range.mpr hlength).trans hprefix
  constructor
  · with_unfolding_all
      change N ≤ ((B.filter (fun x => x % 2 = 0)).image (fun x => x / 2)).card
    exact runner_card_of_prefix hcovered (r := 0) (by decide)
  · with_unfolding_all
      change N ≤ ((B.filter (fun x => x % 2 = 1)).image (fun x => x / 2)).card
    exact runner_card_of_prefix hcovered (r := 1) (by decide)

end MarkedTupleRunnerCapacity

end D5.S3.Combinatorics.Partitions.DesignatedSummandRotation
