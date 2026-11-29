/- GID: D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-difference label graphs and prefix-fibre edge densities. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import OmegaBuild.Commands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# First-difference edge colorings of finite products

The first coordinate distinguishing the endpoints chooses both the factor
coloring and its palette. A label graph lies inside the disjoint complete
graphs on fibres of the prefix restriction.
-/

compile_only_with_mathlib

public section

open SimpleGraph

namespace OmegaMath.FirstDifferenceColoring

variable {L : ℕ} {V K : Fin L → Type*}

private theorem exists_difference {x y : ∀ j, V j} (h : x ≠ y) :
    ∃ j : Fin L, x j ≠ y j := by
  by_contra! heq
  exact h (funext heq)

private noncomputable def firstDifference {x y : ∀ j, V j} (h : x ≠ y) : Fin L := by
  classical
  exact Finset.min' (Finset.univ.filter fun j => x j ≠ y j)
    (by obtain ⟨j, hj⟩ := exists_difference h; exact ⟨j, by simp [hj]⟩)

private theorem firstDifference_ne {x y : ∀ j, V j} (h : x ≠ y) :
    x (firstDifference h) ≠ y (firstDifference h) := by
  classical
  have hm : firstDifference h ∈ Finset.univ.filter (fun j : Fin L => x j ≠ y j) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

private theorem eq_before_firstDifference {x y : ∀ j, V j} (h : x ≠ y)
    {i : Fin L} (hi : i < firstDifference h) : x i = y i := by
  classical
  by_contra hne
  exact (not_le_of_gt hi) (Finset.min'_le _ _ (by simp [hne]))

private theorem firstDifference_comm {x y : ∀ j, V j} (h : x ≠ y) :
    firstDifference h.symm = firstDifference h := by
  apply le_antisymm <;> apply le_of_not_gt <;> intro hlt
  · exact firstDifference_ne h (eq_before_firstDifference h.symm hlt).symm
  · exact firstDifference_ne h.symm (eq_before_firstDifference h hlt).symm

private noncomputable def edgeColor (C : ∀ j, TopEdgeLabeling (V j) (K j))
    (x y : ∀ j, V j) (h : x ≠ y) : Σ j, K j :=
  ⟨firstDifference h, (C _).get _ _ (firstDifference_ne h)⟩

private theorem factorColors_comm (C : ∀ j, TopEdgeLabeling (V j) (K j))
    (x y : ∀ j, V j) {i j : Fin L} (hij : i = j)
    (hi : y i ≠ x i) (hj : x j ≠ y j) :
    (⟨i, (C i).get (y i) (x i) hi⟩ : Σ i, K i) = ⟨j, (C j).get (x j) (y j) hj⟩ := by
  subst j
  exact congrArg (Sigma.mk i) (EdgeLabeling.get_comm (C := C i) (x i) (y i) hi)

/-- An edge uses the base label at the first coordinate where its endpoints differ. -/
noncomputable def labeling (C : ∀ j, TopEdgeLabeling (V j) (K j)) :
    TopEdgeLabeling (∀ j, V j) (Σ j, K j) :=
  EdgeLabeling.mk (edgeColor C) fun x y h =>
    factorColors_comm C x y (firstDifference_comm h) _ _

/-- The union of complete graphs on the fibres of the restriction to coordinates below `j`. -/
def prefixGraph (V : Fin L → Type*) (j : Fin L) : SimpleGraph (∀ i, V i) where
  Adj x y := x ≠ y ∧ ∀ i, i < j → x i = y i
  symm := ⟨fun _ _ ⟨hne, hall⟩ => ⟨hne.symm, fun i hi => (hall i hi).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem factorAdj_of_color (C : ∀ j, TopEdgeLabeling (V j) (K j))
    (x y : ∀ i, V i) {i j : Fin L} (h : x i ≠ y i) (k : K j)
    (hcolor : (⟨i, (C i).get (x i) (y i) h⟩ : Σ i, K i) = ⟨j, k⟩) :
    ((C j).labelGraph k).Adj (x j) (y j) := by
  obtain ⟨rfl, hcolor⟩ := Sigma.mk.inj_iff.mp hcolor
  exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨h, eq_of_heq hcolor⟩

private theorem labelGraph_adj_components (C : ∀ j, TopEdgeLabeling (V j) (K j))
    (j : Fin L) (k : K j) {x y : ∀ i, V i}
    (h : ((labeling C).labelGraph ⟨j, k⟩).Adj x y) :
    (prefixGraph V j).Adj x y ∧ ((C j).labelGraph k).Adj (x j) (y j) := by
  obtain ⟨hne, hcolor⟩ := TopEdgeLabeling.labelGraph_adj x y |>.mp h
  change edgeColor C x y hne = ⟨j, k⟩ at hcolor
  have hj : firstDifference hne = j := congrArg Sigma.fst hcolor
  exact ⟨⟨hne, fun i hi => eq_before_firstDifference hne (hj.symm ▸ hi)⟩,
    factorAdj_of_color C x y _ k hcolor⟩

theorem labelGraph_le_prefixGraph (C : ∀ j, TopEdgeLabeling (V j) (K j))
    (j : Fin L) (k : K j) : (labeling C).labelGraph ⟨j, k⟩ ≤ prefixGraph V j :=
  fun _ _ h => (labelGraph_adj_components C j k h).1

theorem labelGraph_cliqueFree (C : ∀ j, TopEdgeLabeling (V j) (K j))
    (j : Fin L) (k : K j) (hC : ((C j).labelGraph k).CliqueFree 3) :
    ((labeling C).labelGraph ⟨j, k⟩).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
  exact hC _ (is3Clique_triple_iff.mpr
    ⟨(labelGraph_adj_components C j k hxy).2,
      (labelGraph_adj_components C j k hxz).2, (labelGraph_adj_components C j k hyz).2⟩)

private noncomputable def prefixGraphDarts (V : Fin L → Type*) (j : Fin L) :
    (prefixGraph V j).Dart ≃
      (∀ i : {i : Fin L // i < j}, V i) ×
        (⊤ : SimpleGraph (∀ i : {i : Fin L // ¬i < j}, V i)).Dart := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i < j) V
  have adj (x y : ∀ i, V i) :
      (prefixGraph V j).Adj x y ↔ (e x).1 = (e y).1 ∧ (e x).2 ≠ (e y).2 := by
    change (x ≠ y ∧ ∀ i, i < j → x i = y i) ↔ _
    constructor
    · rintro ⟨hne, hp⟩
      have hp' : (e x).1 = (e y).1 := funext fun i => hp i i.2
      exact ⟨hp', fun h => hne (e.injective (Prod.ext hp' h))⟩
    · rintro ⟨hp, hne⟩
      exact ⟨fun h => hne (congrArg (fun z => (e z).2) h),
        fun i hi => congrFun hp ⟨i, hi⟩⟩
  refine
    { toFun := fun d => ⟨(e d.fst).1, ⟨((e d.fst).2, (e d.snd).2), (adj _ _).mp d.adj |>.2⟩⟩
      invFun := fun ⟨p, d⟩ => ⟨(e.symm (p, d.fst), e.symm (p, d.snd)), by
        apply (adj _ _).mpr
        simpa only [Equiv.apply_symm_apply, true_and, and_true, top_adj] using d.adj⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro d
    apply Dart.ext
    apply Prod.ext
    · exact e.symm_apply_apply d.fst
    · change e.symm ((e d.fst).1, (e d.snd).2) = d.snd
      rw [(adj _ _).mp d.adj |>.1]
      exact e.symm_apply_apply d.snd
  · rintro ⟨p, d⟩
    apply Prod.ext
    · change (e (e.symm (p, d.fst))).1 = p
      rw [e.apply_symm_apply]
    · apply Dart.ext
      change ((e (e.symm (p, d.fst))).2, (e (e.symm (p, d.snd))).2) = d.toProd
      rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Every prefix has a complete fibre with the same number of vertices. -/
theorem prefixGraph_card_edgeSet (V : Fin L → Type*) [∀ i, Fintype (V i)] (j : Fin L) :
    (prefixGraph V j).edgeSet.ncard =
      Fintype.card (∀ i : {i : Fin L // i < j}, V i) *
        (Fintype.card (∀ i : {i : Fin L // ¬i < j}, V i)).choose 2 := by
  classical
  have h := Fintype.card_congr (prefixGraphDarts V j)
  rw [Fintype.card_prod, dart_card_eq_twice_card_edges, dart_card_eq_twice_card_edges,
    card_edgeFinset_top_eq_card_choose_two] at h
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h.trans (by ac_rfl))

private theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  classical
  let G := completeGraph (Fin n)
  have h := G.sum_degrees_eq_twice_card_edges
  change ∑ v : Fin n, (completeGraph (Fin n)).degree v = _ at h
  rw [card_edgeFinset_top_eq_card_choose_two] at h
  simpa using h.symm

/-- If the product has at least two vertices, the fraction of its edges that
stay within a prefix fibre is determined by the product order and prefix count. -/
theorem prefixGraph_edge_density (V : Fin L → Type*) [∀ i, Fintype (V i)] (j : Fin L)
    (horder : 2 ≤ Fintype.card (∀ i, V i)) :
    let N := Fintype.card (∀ i, V i)
    let P := Fintype.card (∀ i : {i : Fin L // i < j}, V i)
    ((prefixGraph V j).edgeSet.ncard : ℝ) / (N.choose 2 : ℝ) =
      ((N : ℝ) - (P : ℝ)) / ((P : ℝ) * ((N : ℝ) - 1)) := by
  classical
  let N := Fintype.card (∀ i, V i)
  let P := Fintype.card (∀ i : {i : Fin L // i < j}, V i)
  let T := Fintype.card (∀ i : {i : Fin L // ¬i < j}, V i)
  have hN : N = P * T := (Fintype.card_congr (Equiv.piEquivPiSubtypeProd
    (fun i => i < j) V)).trans (Fintype.card_prod _ _)
  change 2 ≤ N at horder
  have hP : 0 < P := Nat.pos_of_ne_zero (fun h => by rw [hN, h, zero_mul] at horder; omega)
  have hT : 0 < T := Nat.pos_of_ne_zero (fun h => by rw [hN, h, mul_zero] at horder; omega)
  have hchoose (n : ℕ) (hn : 1 ≤ n) :
      (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    apply (eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mpr
    have h := congrArg (fun k : ℕ => (k : ℝ)) (twice_choose_two n)
    push_cast [Nat.cast_sub hn] at h
    simpa [mul_comm] using h
  have hNr : (N : ℝ) = (P : ℝ) * (T : ℝ) := by exact_mod_cast hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast horder
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [prefixGraph_card_edgeSet]
  push_cast
  change (P : ℝ) * (T.choose 2 : ℝ) / (N.choose 2 : ℝ) =
    ((N : ℝ) - (P : ℝ)) / ((P : ℝ) * ((N : ℝ) - 1))
  rw [hchoose T hT, hchoose N (by omega)]
  field_simp [hP'.ne', (zero_lt_one.trans hN').ne', (sub_pos.mpr hN').ne']
  rw [hNr]
  ring

/-- Multiplying a palette's edge count by the number of prefixes leaves at most
the total number of edges in the product. -/
theorem prefix_mul_labelGraph_card_le (C : ∀ j, TopEdgeLabeling (V j) (K j))
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (j : Fin L) (k : K j) :
    Fintype.card (∀ i : {i : Fin L // i < j}, V i) *
        ((labeling C).labelGraph ⟨j, k⟩).edgeSet.ncard ≤
      (Fintype.card (∀ i, V i)).choose 2 := by
  classical
  let P := Fintype.card (∀ i : {i : Fin L // i < j}, V i)
  let T := Fintype.card (∀ i : {i : Fin L // ¬i < j}, V i)
  let N := Fintype.card (∀ i, V i)
  have hN : N = P * T := (Fintype.card_congr (Equiv.piEquivPiSubtypeProd
    (fun i => i < j) V)).trans (Fintype.card_prod _ _)
  have hP : 0 < P := Fintype.card_pos
  have hpref := Set.ncard_le_ncard (edgeSet_mono (labelGraph_le_prefixGraph C j k))
  rw [prefixGraph_card_edgeSet] at hpref
  change P * ((labeling C).labelGraph ⟨j, k⟩).edgeSet.ncard ≤ N.choose 2
  refine (Nat.mul_le_mul_left P hpref).trans ?_
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    2 * (P * (P * T.choose 2)) = P * (P * (2 * T.choose 2)) := by ac_rfl
    _ = P * (P * (T * (T - 1))) := by rw [twice_choose_two]
    _ = N * (P * (T - 1)) := by rw [hN]; ring
    _ ≤ N * (N - 1) := by
      apply Nat.mul_le_mul_left
      rw [hN, Nat.mul_sub_left_distrib, mul_one]
      omega
    _ = 2 * N.choose 2 := (twice_choose_two N).symm

end OmegaMath.FirstDifferenceColoring
