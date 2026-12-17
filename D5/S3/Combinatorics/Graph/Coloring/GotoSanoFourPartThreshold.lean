/- GID: D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite]
   utility: none
   digest: Four equal parts have an exact three-color defect threshold and an attained all-rebel utility optimum. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-! Exact three-color defect and all-rebel utility on four equal parts. -/

namespace D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold

namespace FourByThreeDefect

open scoped BigOperators

private abbrev Counts := Fin 4 → Fin 3 → ℕ

private def columnMass (A : Counts) (j : Fin 3) : ℕ := ∑ i, A i j

/-- The total in the same column outside the given row. -/
private def defect (A : Counts) (i : Fin 4) (j : Fin 3) : ℕ :=
  ∑ k ∈ Finset.univ.erase i, A k j

private structure Feasible (A : Counts) (s d : ℕ) : Prop where
  row_sum : ∀ i, (∑ j, A i j) = s
  defect_le : ∀ i j, A i j ≠ 0 → defect A i j ≤ d

private def columnSupport (A : Counts) (j : Fin 3) : Finset (Fin 4) :=
  Finset.univ.filter fun i => A i j ≠ 0

private def rowSupport (A : Counts) (i : Fin 4) : Finset (Fin 3) :=
  Finset.univ.filter fun j => A i j ≠ 0

@[simp] private theorem mem_columnSupport {A : Counts} {i : Fin 4} {j : Fin 3} :
    i ∈ columnSupport A j ↔ A i j ≠ 0 := by
  simp [columnSupport]

@[simp] private theorem mem_rowSupport {A : Counts} {i : Fin 4} {j : Fin 3} :
    j ∈ rowSupport A i ↔ A i j ≠ 0 := by
  simp [rowSupport]

private theorem defect_add_entry (A : Counts) (i : Fin 4) (j : Fin 3) :
    defect A i j + A i j = columnMass A j :=
  Finset.sum_erase_add _ _ (Finset.mem_univ i)

private theorem sum_columnSupport (A : Counts) (j : Fin 3) :
    (∑ i ∈ columnSupport A j, A i j) = columnMass A j :=
  Finset.sum_filter_ne_zero Finset.univ

private theorem sum_rowSupport (A : Counts) (i : Fin 4) :
    (∑ j ∈ rowSupport A i, A i j) = ∑ j, A i j :=
  Finset.sum_filter_ne_zero Finset.univ

private theorem sum_columnMass {A : Counts} {s d : ℕ} (h : Feasible A s d) :
    (∑ j, columnMass A j) = 4 * s := by
  unfold columnMass
  rw [Finset.sum_comm]
  simp [h.row_sum]

/-- Count nonzero entries by columns or by rows. -/
private theorem sum_columnSupport_card (A : Counts) :
    (∑ j, (columnSupport A j).card) = ∑ i, (rowSupport A i).card := by
  simp only [columnSupport, rowSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- The per-color inequality obtained by summing the defect over its support. -/
private theorem columnMass_mul_support_pred_le {A : Counts} {s d : ℕ}
    (h : Feasible A s d) (j : Fin 3) :
    ((columnSupport A j).card - 1) * columnMass A j ≤ (columnSupport A j).card * d := by
  let r := (columnSupport A j).card
  let N := columnMass A j
  have hsum : r * N ≤ r * d + N := by
    calc
      r * N = ∑ i ∈ columnSupport A j, N := by simp [r]
      _ ≤ ∑ i ∈ columnSupport A j, (d + A i j) := by
        apply Finset.sum_le_sum
        intro i hi
        change columnMass A j ≤ _
        rw [← defect_add_entry A i j]
        exact Nat.add_le_add_right (h.defect_le i j (mem_columnSupport.mp hi)) _
      _ = r * d + N := by simp [Finset.sum_add_distrib, r, N, sum_columnSupport]
  change (r - 1) * N ≤ r * d
  by_cases hr : r = 0
  · simp [hr]
  · have hr' : r - 1 + 1 = r := by omega
    have he := congrArg (fun n : ℕ => n * N) hr'
    rw [Nat.add_mul, Nat.one_mul] at he
    omega

/-- The integral weights for support sizes two, three and four. -/
private def supportWeight (r : ℕ) : ℕ :=
  if r = 2 then 12 else if r = 3 then 9 else 8

private theorem supportWeight_le {r : ℕ} (hr₂ : 2 ≤ r) (hr₄ : r ≤ 4) :
    supportWeight r ≤ 16 - 2 * r := by
  have hr : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl <;> decide

private theorem six_mul_columnMass_le {A : Counts} {s d : ℕ} (h : Feasible A s d)
    (j : Fin 3) (hr : 2 ≤ (columnSupport A j).card) :
    6 * columnMass A j ≤ supportWeight (columnSupport A j).card * d := by
  have hr₄ : (columnSupport A j).card ≤ 4 := by
    simpa using Finset.card_le_univ (columnSupport A j)
  have he : (columnSupport A j).card = 2 ∨ (columnSupport A j).card = 3 ∨
      (columnSupport A j).card = 4 := by omega
  have hc := columnMass_mul_support_pred_le h j
  rcases he with he | he | he <;> rw [he] at hc ⊢ <;>
    simp [supportWeight] at hc ⊢ <;> omega

private theorem columnMass_le_of_small_support {A : Counts} {s d : ℕ}
    (h : Feasible A s d) (j : Fin 3) (hr : (columnSupport A j).card ≤ 1) :
    columnMass A j ≤ s := by
  rw [← sum_columnSupport]
  calc
    (∑ i ∈ columnSupport A j, A i j) ≤ ∑ _i ∈ columnSupport A j, s := by
      apply Finset.sum_le_sum
      intro i _
      rw [← h.row_sum i]
      exact Finset.single_le_sum (fun k _ => Nat.zero_le (A i k)) (Finset.mem_univ j)
    _ ≤ s := by
      simpa using Nat.mul_le_mul_right s hr

private theorem columnMass_le_max {A : Counts} {s d : ℕ}
    (h : Feasible A s d) (j : Fin 3) : columnMass A j ≤ max s (2 * d) := by
  by_cases hr : (columnSupport A j).card ≤ 1
  · exact (columnMass_le_of_small_support h j hr).trans (le_max_left _ _)
  · have hw := six_mul_columnMass_le h j (by omega)
    have hr₄ : (columnSupport A j).card ≤ 4 := by
      simpa using Finset.card_le_univ (columnSupport A j)
    have hw₁₂ : supportWeight (columnSupport A j).card ≤ 12 :=
      (supportWeight_le (by omega) hr₄).trans (by omega)
    have hm := Nat.mul_le_mul_right d hw₁₂
    exact (show columnMass A j ≤ 2 * d by omega).trans (le_max_right _ _)

private theorem two_le_columnSupport_card {A : Counts} {s d : ℕ}
    (h : Feasible A s d) (hsmall : 4 * d < 3 * s) (j : Fin 3) :
    2 ≤ (columnSupport A j).card := by
  by_contra! hj
  have hjMass := columnMass_le_of_small_support h j (by omega)
  have htotal := sum_columnMass h
  have hrest : (∑ k ∈ Finset.univ.erase j, columnMass A k) ≤ 2 * max s (2 * d) := by
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase j, max s (2 * d) :=
        Finset.sum_le_sum fun k _ => columnMass_le_max h k
      _ = _ := by simp
  have hsplit := Finset.sum_erase_add Finset.univ (columnMass A) (Finset.mem_univ j)
  by_cases hm : 2 * d ≤ s
  · rw [max_eq_left hm] at hrest
    omega
  · rw [max_eq_right (by omega)] at hrest
    omega

private theorem two_le_rowSupport_card {A : Counts} {s d : ℕ}
    (h : Feasible A s d) (hsmall : 4 * d < 3 * s) (i : Fin 4) :
    2 ≤ (rowSupport A i).card := by
  by_contra! hi
  have hmass := sum_rowSupport A i
  rw [h.row_sum i] at hmass
  have hnonempty : (rowSupport A i).Nonempty := by
    by_contra hnone
    have he : rowSupport A i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    rw [he, Finset.sum_empty] at hmass
    omega
  obtain ⟨j, hj⟩ := hnonempty
  have hsingle : rowSupport A i = {j} := by
    apply Finset.Subset.antisymm
    · intro k hk
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp (by omega) k hk j hj)
    · exact Finset.singleton_subset_iff.mpr hj
  rw [hsingle, Finset.sum_singleton] at hmass
  have hcol := two_le_columnSupport_card h hsmall j
  have hex : ∃ k ∈ columnSupport A j, k ≠ i := by
    by_contra! hall
    have hsub : columnSupport A j ⊆ {i} := fun k hk => Finset.mem_singleton.mpr (hall k hk)
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  obtain ⟨k, hk, hki⟩ := hex
  have hs_le : s ≤ defect A k j := by
    rw [← hmass]
    exact Finset.single_le_sum (fun row _ => Nat.zero_le (A row j))
      (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
  have := hs_le.trans (h.defect_le k j (mem_columnSupport.mp hk))
  omega

/-- Below the threshold each row requires at least two nonzero entries. The resulting
support count bounds the combined weighted column masses. -/
private theorem lower_bound {A : Counts} {s d : ℕ} (h : Feasible A s d) : 3 * s ≤ 4 * d := by
  by_contra! hsmall
  have hsupport : 8 ≤ ∑ j, (columnSupport A j).card := by
    rw [sum_columnSupport_card]
    calc
      8 = ∑ _i : Fin 4, (2 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => two_le_rowSupport_card h hsmall i
  have hcol (j : Fin 3) :
      6 * columnMass A j + 2 * (columnSupport A j).card * d ≤ 16 * d := by
    let r := (columnSupport A j).card
    have hr₂ : 2 ≤ r := two_le_columnSupport_card h hsmall j
    have hr₄ : r ≤ 4 := by simpa [r] using Finset.card_le_univ (columnSupport A j)
    have he : 16 - 2 * r + 2 * r = 16 := by omega
    calc
      _ ≤ (16 - 2 * r) * d + 2 * r * d :=
        Nat.add_le_add_right
          ((six_mul_columnMass_le h j hr₂).trans
            (Nat.mul_le_mul_right d (supportWeight_le hr₂ hr₄))) _
      _ = _ := by rw [← Nat.add_mul, he]
  have hweighted : 6 * (4 * s) + 2 * (∑ j, (columnSupport A j).card) * d ≤ 48 * d := by
    have hsums := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun j _ => hcol j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_columnMass h] at hsums
    simp at hsums
    omega
  have hm := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hsupport)
  omega

/-- The ceiling of three quarters of the row size. -/
def optimalDefect (s : ℕ) : ℕ := (3 * s + 3) / 4

private theorem optimalDefect_le_iff (s d : ℕ) : optimalDefect s ≤ d ↔ 3 * s ≤ 4 * d := by
  unfold optimalDefect
  omega

end FourByThreeDefect

end D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold

/-!
# Native graph counting bridge

An ordinary three-coloring is any vertex-to-color map. The defect of a vertex counts
its neighbors of the same color. The matrix constraints apply only to occupied cells.
-/

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold

abbrev Vertex (s : ℕ) := Fin 4 × Fin s
abbrev ThreeColoring (s : ℕ) := Vertex s → Fin 3
private abbrev Counts := Fin 4 → Fin 3 → ℕ

variable {s : ℕ}

/-- The number of vertices of color `a` in part `i`. -/
private def rowCounts (color : ThreeColoring s) : Counts :=
  fun i a => ((Finset.univ : Finset (Fin s)).filter fun x => color (i, x) = a).card

/-- Same-color neighbors of a vertex in Mathlib's complete equipartite graph. -/
noncomputable def vertexDefect (color : ThreeColoring s) (v : Vertex s) : ℕ :=
  (((SimpleGraph.completeEquipartiteGraph 4 s).neighborFinset v).filter
    fun w => color w = color v).card

/-- The mass of color `a` outside part `i`. -/
private def outsideCount (counts : Counts) (i : Fin 4) (a : Fin 3) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, counts j a

/-- The matrix input for a defect bound `d`. -/
private def MatrixBound (s d : ℕ) (counts : Counts) : Prop :=
  (∀ i, ∑ a, counts i a = s) ∧
  (∀ i a, 0 < counts i a → outsideCount counts i a ≤ d)

private theorem sum_rowCounts (color : ThreeColoring s) (i : Fin 4) :
    ∑ a, rowCounts color i a = s := by
  simpa [rowCounts] using
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ
      (fun x : Fin s => color (i, x)))

private theorem rowCounts_pos_iff (color : ThreeColoring s) (i : Fin 4) (a : Fin 3) :
    0 < rowCounts color i a ↔ ∃ x : Fin s, color (i, x) = a := by
  simp [rowCounts, Finset.card_pos, Finset.Nonempty]

private theorem vertexDefect_eq_outsideCount (color : ThreeColoring s) (v : Vertex s) :
    vertexDefect color v = outsideCount (rowCounts color) v.1 (color v) := by
  unfold vertexDefect outsideCount
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := Finset.univ.erase v.1)]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjv : j ≠ v.1 := (Finset.mem_erase.mp hj).1
    unfold rowCounts
    refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
    · intro w hw
      have h := Finset.mem_filter.mp hw
      have hc := (Finset.mem_filter.mp h.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← h.2] using hc⟩
    · intro w hw u hu heq
      exact Prod.ext ((Finset.mem_filter.mp hw).2.trans
        (Finset.mem_filter.mp hu).2.symm) heq
    · intro x hx
      refine ⟨(j, x), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨by simpa only [SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph_adj]
            using Ne.symm hjv,
          (Finset.mem_filter.mp hx).2⟩, rfl⟩
  · intro w hw
    have hadj : (SimpleGraph.completeEquipartiteGraph 4 s).Adj v w := by
      simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp hw).1
    exact Finset.mem_erase.mpr
      ⟨Ne.symm (SimpleGraph.completeEquipartiteGraph_adj.mp hadj), Finset.mem_univ _⟩

private theorem matrixBound_iff_vertexDefect_le (color : ThreeColoring s) (d : ℕ) :
    MatrixBound s d (rowCounts color) ↔ ∀ v, vertexDefect color v ≤ d := by
  constructor
  · intro h v
    rw [vertexDefect_eq_outsideCount]
    exact h.2 _ _ ((rowCounts_pos_iff color v.1 (color v)).2 ⟨v.2, rfl⟩)
  · intro h
    refine ⟨sum_rowCounts color, ?_⟩
    intro i a ha
    obtain ⟨x, hx⟩ := (rowCounts_pos_iff color i a).1 ha
    simpa only [vertexDefect_eq_outsideCount, hx] using h (i, x)

/-- The first two parts use color 0, and the last two use color 1,
on the first `h` vertices. All remaining vertices use color 2. -/
private def thresholdColoring (s h : ℕ) : ThreeColoring s :=
  fun v => if v.2.val < h then (if v.1.val < 2 then 0 else 1) else 2

private theorem card_initialSegment (h s : ℕ) (hs : h ≤ s) :
    ((Finset.univ : Finset (Fin s)).filter fun x => x.val < h).card = h := by
  trans (Finset.range h).card
  swap
  · exact Finset.card_range h
  apply Finset.card_nbij Fin.val
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · exact Fin.val_injective.injOn
  · intro k hk
    have hkh := Finset.mem_range.mp hk
    exact ⟨⟨k, hkh.trans_le hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkh⟩, rfl⟩

private theorem rowCounts_thresholdColoring (h : ℕ) (hs : h ≤ s) (i : Fin 4) (a : Fin 3) :
    rowCounts (thresholdColoring s h) i a =
      if a = 2 then s - h else if a = (if i.val < 2 then 0 else 1) then h else 0 := by
  let primary : Fin 3 := if i.val < 2 then 0 else 1
  have hprimary : primary ≠ 2 := by
    dsimp [primary]
    split <;> decide
  have hinitial := card_initialSegment h s hs
  have hrest : ((Finset.univ : Finset (Fin s)).filter fun x => ¬x.val < h).card = s - h := by
    have hpartition := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s))) (fun x => x.val < h)
    rw [hinitial, Finset.card_univ, Fintype.card_fin] at hpartition
    omega
  change ((Finset.univ : Finset (Fin s)).filter
    (fun x => (if x.val < h then primary else 2) = a)).card =
      if a = 2 then s - h else if a = primary then h else 0
  by_cases ha : a = 2
  · subst a
    change _ = s - h
    refine Eq.trans (congrArg Finset.card ?_) hrest
    ext x
    by_cases hx : x.val < h <;> simp [*]
  by_cases ha' : a = primary
  · subst a
    simp only [ite_eq_right hprimary]
    refine Eq.trans (congrArg Finset.card ?_) hinitial
    ext x
    by_cases hx : x.val < h <;> simp [hx, Ne.symm hprimary]
  · rw [ite_eq_right ha, ite_eq_right ha']
    apply Finset.card_eq_zero.mpr
    ext x
    by_cases hx : x.val < h <;> simp [hx, Ne.symm ha, Ne.symm ha']

/-- The split coloring constructed here has defect at most `⌈3s/4⌉` at every vertex. -/
private theorem vertexDefect_thresholdColoring_le (s : ℕ) (v : Vertex s) :
    vertexDefect (thresholdColoring s ((3 * s + 3) / 4)) v ≤ (3 * s + 3) / 4 := by
  let h := (3 * s + 3) / 4
  have hs : h ≤ s := by dsimp [h]; omega
  have htail : 3 * (s - h) ≤ h := by dsimp [h]; omega
  change vertexDefect (thresholdColoring s h) v ≤ h
  apply (matrixBound_iff_vertexDefect_le _ _).mp _ v
  refine ⟨sum_rowCounts _, ?_⟩
  intro i a ha
  unfold outsideCount
  rw [← Finset.filter_ne', Finset.sum_filter]
  simp_rw [rowCounts_thresholdColoring h hs] at ha ⊢
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases a <;> simp (disch := decide) at ha ⊢ <;> omega

/-- The graph threshold follows from the matrix lower bound for the same row size. -/
private theorem exists_coloring_iff (d : ℕ)
    (matrixLowerBound : ∀ counts, MatrixBound s d counts → 3 * s ≤ 4 * d) :
    (∃ color : ThreeColoring s, ∀ v, vertexDefect color v ≤ d) ↔ 3 * s ≤ 4 * d := by
  constructor
  · rintro ⟨color, hcolor⟩
    exact matrixLowerBound _ ((matrixBound_iff_vertexDefect_le color d).mpr hcolor)
  · intro hd
    exact ⟨thresholdColoring s ((3 * s + 3) / 4),
      fun v => (vertexDefect_thresholdColoring_le s v).trans (by omega)⟩

end D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold

namespace D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold

open FourByThreeDefect (optimalDefect optimalDefect_le_iff)

/-- An ordinary three-coloring of the native graph with defect at most `d`
exists exactly at this threshold. -/
private theorem native_threshold (s d : ℕ) :
    (∃ color : ThreeColoring s, ∀ v, vertexDefect color v ≤ d) ↔ 3 * s ≤ 4 * d :=
  exists_coloring_iff d fun counts bound =>
    FourByThreeDefect.lower_bound (A := counts) (s := s) (d := d)
      ⟨bound.1, fun i a ha => bound.2 i a (Nat.pos_of_ne_zero ha)⟩

/-- The explicit coloring minimizes the maximum vertex defect.
The finite supremum uses zero for the empty graph. -/
private theorem optimal_max_defect (s : ℕ) :
    (Finset.univ.sup (vertexDefect (thresholdColoring s (optimalDefect s))) =
      optimalDefect s) ∧
    (∀ color : ThreeColoring s, optimalDefect s ≤ Finset.univ.sup (vertexDefect color)) := by
  have lower (color : ThreeColoring s) : optimalDefect s ≤ Finset.univ.sup (vertexDefect color) :=
    (optimalDefect_le_iff _ _).mpr ((native_threshold _ _).mp
      ⟨color, fun v => Finset.le_sup (Finset.mem_univ v)⟩)
  exact ⟨le_antisymm (Finset.sup_le fun v _ => vertexDefect_thresholdColoring_le s v)
    (lower _), lower⟩

/-- The signed number of differently colored neighbors minus same-colored neighbors. -/
noncomputable def allRebelUtility {s : ℕ} (color : ThreeColoring s) (v : Vertex s) : ℤ :=
  ((((SimpleGraph.completeEquipartiteGraph 4 s).neighborFinset v).filter
    fun w => ¬ color w = color v).card : ℤ) - (vertexDefect color v : ℤ)

private theorem allRebelUtility_eq {s : ℕ} (color : ThreeColoring s) (v : Vertex s) :
    allRebelUtility color v = 3 * (s : ℤ) - 2 * (vertexDefect color v : ℤ) := by
  let neighbors := (SimpleGraph.completeEquipartiteGraph 4 s).neighborFinset v
  let same := (neighbors.filter fun w => color w = color v).card
  let different := (neighbors.filter fun w => ¬ color w = color v).card
  have hpartition : same + different = neighbors.card :=
    Finset.card_filter_add_card_filter_not (s := neighbors) (fun w => color w = color v)
  have hdegree : neighbors.card = 3 * s := by
    change (SimpleGraph.completeEquipartiteGraph 4 s).degree v = 3 * s
    exact SimpleGraph.degree_completeEquipartiteGraph v
  have hcounts : same + different = 3 * s := hpartition.trans hdegree
  change (different : ℤ) - (same : ℤ) = 3 * (s : ℤ) - 2 * (same : ℤ)
  omega

/-- The explicit coloring realizes the greatest minimum signed utility on a nonempty graph. -/
private theorem optimal_min_allRebelUtility {s : ℕ} (hs : 0 < s) :
    IsGreatest {u : ℤ | ∃ color : ThreeColoring s, IsLeast (Set.range (allRebelUtility color)) u}
      (3 * (s : ℤ) - 2 * (optimalDefect s : ℤ)) := by
  let v₀ : Vertex s := (0, ⟨0, hs⟩)
  have huniv : (Finset.univ : Finset (Vertex s)).Nonempty := ⟨v₀, Finset.mem_univ _⟩
  obtain ⟨hopt, hbound⟩ := optimal_max_defect s
  let color := thresholdColoring s (optimalDefect s)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup _ huniv (vertexDefect color)
  have huv : vertexDefect color v = optimalDefect s := hv.symm.trans hopt
  constructor
  · refine ⟨color, ⟨v, ?_⟩, ?_⟩
    · rw [allRebelUtility_eq, huv]
    · rintro _ ⟨w, rfl⟩
      have hw := vertexDefect_thresholdColoring_le s w
      change vertexDefect color w ≤ optimalDefect s at hw
      rw [allRebelUtility_eq]
      omega
  · rintro u ⟨other, hu⟩
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup _ huniv (vertexDefect other)
    have hdefect := hbound other
    rw [hw] at hdefect
    have hutility : u ≤ allRebelUtility other w := hu.2 ⟨w, rfl⟩
    rw [allRebelUtility_eq] at hutility
    change u ≤ 3 * (s : ℤ) - 2 * (optimalDefect s : ℤ)
    omega

/-- The exact defect threshold and greatest attainable minimum all-rebel utility.
The threshold includes empty parts, while the minimum utility requires a vertex. -/
theorem exact_threshold_and_allRebel_utility (s : ℕ) :
    (∀ d : ℕ, (∃ color : ThreeColoring s, ∀ v, vertexDefect color v ≤ d) ↔ 3 * s ≤ 4 * d) ∧
    (0 < s → IsGreatest
      {u : ℤ | ∃ color : ThreeColoring s, IsLeast (Set.range (allRebelUtility color)) u}
      (3 * (s : ℤ) - 2 * (((3 * s + 3) / 4 : ℕ) : ℤ))) :=
  ⟨native_threshold s, optimal_min_allRebelUtility⟩

end D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold
