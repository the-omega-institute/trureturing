/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Gives the sharp induced-edge count and classifies every maximizing vertex set in a power of a cycle. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerReduction
import D5.S3.Combinatorics.Graph.Walks.MatchingCliqueCycle
import D5.S3.Combinatorics.Graph.WellCoveredPowerCliqueProduct
import D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Maximizing induced edges in powers of cycles

This classifies the maximizers asked for after Theorem 1 of Vasilev's
*The Edge-Isoperimetric Inequality for Powers of Cycles*. Short cycles give complete
graphs. At larger orders a small side of the cut must be a clique, described by
signed offsets, and in the interior range the maximizers are exactly cyclic intervals.
The smaller-side description includes the antipodal transversals at order `2 * s + 2`.
-/

set_option autoImplicit false

namespace CyclePowerClassification

open SimpleGraph
open WellCoveredPowerCliqueProduct (cycleMetric metricPower power)
open D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation (graphPower)

open private adj_iff_offset edgeCount_le_mul_card edgeCount_lt_interval_bound
  exists_isCyclicInterval_card isCyclicInterval_of_compl val_sub_eq_ite from
  D5.S3.Combinatorics.Graph.PowerGraphs.CyclePowerReduction

open scoped BigOperators

/-- Every pair of distinct vertices is adjacent once the radius covers the cycle. -/
theorem metricPower_eq_top_of_le {n s : ℕ} (hn : n ≤ 2 * s + 1) :
    metricPower n s = ⊤ := by
  ext x y
  rw [SimpleGraph.top_adj]
  change (x ≠ y ∧ min (Nat.dist x.val y.val) (n - Nat.dist x.val y.val) ≤ s) ↔ x ≠ y
  refine ⟨And.left, fun hxy => ⟨hxy, ?_⟩⟩
  by_cases hd : Nat.dist x.val y.val ≤ s
  · exact (min_le_left _ _).trans hd
  · exact (min_le_right _ _).trans (by omega)

theorem edgeCount_eq_choose_two_of_cycle_le {n s : ℕ} (hn : n ≤ 2 * s + 1)
    (U : Finset (Fin n)) : edgeCount n s U = U.card.choose 2 := by
  apply (edgeCount_eq_choose_two_iff n s U).2
  rw [metricPower_eq_top_of_le hn]
  intro x _ y _ hxy
  exact (SimpleGraph.top_adj x y).2 hxy

private theorem adj_add_iff_of_lt {n s : ℕ} [NeZero n] (a i j : Fin n) (hij : i < j) :
    (metricPower n s).Adj (a + i) (a + j) ↔
      j.val - i.val ≤ s ∨ n ≤ j.val - i.val + s := by
  rw [adj_iff_offset, add_sub_add_left_eq_sub, Fin.sub_val_of_le hij.le]
  exact and_iff_right (Nat.sub_pos_of_lt (show i.val < j.val from hij))

/-- Intervals of size at most `s + 1` induce complete graphs. -/
theorem isClique_of_isCyclicInterval_of_card_le {n s : ℕ} {U : Finset (Fin n)}
    (hU : IsCyclicInterval U) (hk : U.card ≤ s + 1) :
    (metricPower n s).IsClique (U : Set (Fin n)) := by
  rcases hU with rfl | ⟨a, ha⟩
  · intro x hx
    exact (Finset.notMem_empty x hx).elim
  · let : NeZero n := ⟨Nat.ne_of_gt a.pos⟩
    have adjOfLt (i j : Fin n) (hj : j.val < U.card) (hij : i < j) :
        (metricPower n s).Adj (a + i) (a + j) :=
      (adj_add_iff_of_lt a i j hij).2 (Or.inl (by omega))
    intro x hx y hy hxy
    let i := x - a
    let j := y - a
    have hi : i.val < U.card := (ha x).1 hx
    have hj : j.val < U.card := (ha y).1 hy
    have hix : a + i = x := by
      change a + (x - a) = x
      rw [add_comm, sub_add_cancel]
    have hjy : a + j = y := by
      change a + (y - a) = y
      rw [add_comm, sub_add_cancel]
    have hne : i ≠ j := fun h => hxy (hix.symm.trans ((congrArg (a + ·) h).trans hjy))
    rw [← hix, ← hjy]
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact adjOfLt i j hj hij
    · exact (adjOfLt j i hi hji).symm

theorem edgeCount_of_isCyclicInterval_of_card_le {n s : ℕ} {U : Finset (Fin n)}
    (hU : IsCyclicInterval U) (hk : U.card ≤ s + 1) :
    edgeCount n s U = U.card.choose 2 :=
  (edgeCount_eq_choose_two_iff n s U).2 (isClique_of_isCyclicInterval_of_card_le hU hk)

/-- List the vertices by increasing forward offset from the start of the interval. -/
private def intervalOffsetEquiv {n : ℕ} [NeZero n] {U : Finset (Fin n)} (a : Fin n)
    (ha : ∀ x : Fin n, x ∈ U ↔ (x - a).val < U.card) :
    Fin U.card ≃ (U : Set (Fin n)) where
  toFun i := ⟨a + i.castLE (card_finset_fin_le U), (ha _).2 (by
    rw [add_sub_cancel_left]
    exact i.isLt)⟩
  invFun x := ⟨(x.val - a).val, (ha x.val).1 x.property⟩
  left_inv i := by
    apply Fin.ext
    change (a + i.castLE (card_finset_fin_le U) - a).val = i.val
    rw [add_sub_cancel_left]
    rfl
  right_inv x := by
    let i : Fin U.card := ⟨(x.val - a).val, (ha x.val).1 x.property⟩
    apply Subtype.ext
    change a + i.castLE (card_finset_fin_le U) = x.val
    have hcast : i.castLE (card_finset_fin_le U) = x.val - a := Fin.ext rfl
    rw [hcast, add_comm, sub_add_cancel]

/-- On an ordered list of vertices, an edge is specified by its positive difference and
the position of its lower endpoint. -/
private theorem card_edgeSet_of_ordered_offsets {V : Type*} {k s : ℕ}
    (G : SimpleGraph V) [Fintype G.edgeSet] (e : Fin k ≃ V)
    (hAdj : ∀ i j : Fin k, i < j → (G.Adj (e i) (e j) ↔ j.val - i.val ≤ s)) :
    Fintype.card G.edgeSet = ∑ d : Fin s, (k - (d.val + 1)) := by
  let Index := Σ d : Fin s, Fin (k - (d.val + 1))
  let lo (p : Index) : Fin k := ⟨p.2.val, p.2.isLt.trans_le (Nat.sub_le _ _)⟩
  let hi (p : Index) : Fin k := ⟨p.2.val + (p.1.val + 1), by
    have hp := p.2.isLt
    omega⟩
  have hlt (p : Index) : lo p < hi p := by
    change p.2.val < p.2.val + (p.1.val + 1)
    omega
  let edge (p : Index) : G.edgeSet :=
    ⟨s(e (lo p), e (hi p)), (hAdj _ _ (hlt p)).2 (by
      change p.2.val + (p.1.val + 1) - p.2.val ≤ s
      have hp := p.1.isLt
      omega)⟩
  have lift_edge (i j : Fin k) (hij : i < j) (h : G.Adj (e i) (e j)) :
      ∃ p : Index, (edge p).val = s(e i, e j) := by
    have hdiff := (hAdj i j hij).1 h
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    let d : Fin s := ⟨j.val - i.val - 1, by omega⟩
    let start : Fin (k - (d.val + 1)) := ⟨i.val, by
      change i.val < k - (j.val - i.val - 1 + 1)
      omega⟩
    have hlo : lo ⟨d, start⟩ = i := Fin.ext rfl
    have hhi : hi ⟨d, start⟩ = j := Fin.ext (by
      change i.val + (j.val - i.val - 1 + 1) = j.val
      omega)
    refine ⟨⟨d, start⟩, ?_⟩
    change s(e (lo ⟨d, start⟩), e (hi ⟨d, start⟩)) = _
    rw [hlo, hhi]
  have hBij : Function.Bijective edge := by
    constructor
    · intro p q hpq
      have h : s(e (lo p), e (hi p)) = s(e (lo q), e (hi q)) := congrArg Subtype.val hpq
      rcases Sym2.eq_iff.mp h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · rcases p with ⟨d, i⟩
        rcases q with ⟨d', i'⟩
        have hstart : i.val = i'.val := congrArg Fin.val (e.injective hlo)
        have hend : i.val + (d.val + 1) = i'.val + (d'.val + 1) :=
          congrArg Fin.val (e.injective hhi)
        have hd : d = d' := Fin.ext (by omega)
        subst d'
        have hstart' : i = i' := Fin.ext hstart
        subst i'
        rfl
      · have hlo' := e.injective hlo
        have hhi' := e.injective hhi
        have hreverse : hi q < lo q := by simpa only [hlo', hhi'] using hlt p
        exact ((not_lt_of_ge (hlt q).le) hreverse).elim
    · intro b
      obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective b.val
      change s(x, y) = b.val at hxy
      obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      have h : G.Adj (e i) (e j) := (show s(e i, e j) ∈ G.edgeSet from hxy.symm ▸ b.property)
      have hne : i ≠ j := fun hij => h.ne (congrArg e hij)
      rcases lt_or_gt_of_ne hne with hij | hji
      · obtain ⟨p, hp⟩ := lift_edge i j hij h
        exact ⟨p, Subtype.ext (hp.trans hxy)⟩
      · obtain ⟨p, hp⟩ := lift_edge j i hji h.symm
        exact ⟨p, Subtype.ext (hp.trans (Sym2.eq_swap.trans hxy))⟩
  calc
    Fintype.card G.edgeSet = Fintype.card (Σ d : Fin s, Fin (k - (d.val + 1))) :=
      (Fintype.card_congr (Equiv.ofBijective edge hBij)).symm
    _ = ∑ d : Fin s, (k - (d.val + 1)) := by simp only [Fintype.card_sigma, Fintype.card_fin]

private theorem sum_forward_offsets {k s : ℕ} (hk : s + 1 ≤ k) :
    (∑ d : Fin s, (k - (d.val + 1))) = s * k - (s + 1).choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun d => k - (d + 1)) s]
  have hTriangle : (∑ d ∈ Finset.range s, (d + 1)) = (s + 1).choose 2 := by
    calc
      (∑ d ∈ Finset.range s, (d + 1)) = ∑ d ∈ Finset.range (s + 1), d := by
        rw [Finset.sum_range_succ' (fun d : ℕ => d), Nat.add_zero]
      _ = (s + 1).choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]
  calc
    (∑ d ∈ Finset.range s, (k - (d + 1))) =
        (∑ _ ∈ Finset.range s, k) - ∑ d ∈ Finset.range s, (d + 1) :=
      Finset.sum_tsub_distrib (Finset.range s) (f := fun _ => k) (g := fun d => d + 1)
        (fun d hd => by have := Finset.mem_range.mp hd; omega)
    _ = s * k - (s + 1).choose 2 := by
      rw [hTriangle, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]

/-- When the complement has size at least `s`, only the forward difference between
ordered interval offsets can give adjacency. This applies to wrapping intervals as well. -/
private theorem edgeCount_of_isCyclicInterval {n s : ℕ} {U : Finset (Fin n)}
    (hU : IsCyclicInterval U) (hk : s + 1 ≤ U.card) (hn : U.card + s ≤ n) :
    edgeCount n s U = s * U.card - (s + 1).choose 2 := by
  obtain rfl | ⟨a, ha⟩ := hU
  · simp only [Finset.card_empty] at hk
    omega
  · let : NeZero n := ⟨Nat.ne_of_gt a.pos⟩
    let e := intervalOffsetEquiv a ha
    let G := (metricPower n s).induce (U : Set (Fin n))
    have hAdj (i j : Fin U.card) (hij : i < j) :
        G.Adj (e i) (e j) ↔ j.val - i.val ≤ s := by
      have hcard := card_finset_fin_le U
      have hij' : i.castLE hcard < j.castLE hcard := hij
      have h := adj_add_iff_of_lt (s := s) a (i.castLE hcard) (j.castLE hcard) hij'
      change G.Adj (e i) (e j) ↔ j.val - i.val ≤ s ∨ n ≤ j.val - i.val + s at h
      have hj := j.isLt
      have hwrap : ¬ n ≤ j.val - i.val + s := by omega
      simpa only [hwrap, or_false] using h
    calc
      edgeCount n s U = Fintype.card G.edgeSet := SimpleGraph.edgeFinset_card
      _ = ∑ d : Fin s, (U.card - (d.val + 1)) := card_edgeSet_of_ordered_offsets G e hAdj
      _ = s * U.card - (s + 1).choose 2 := sum_forward_offsets hk

private theorem metricPower_eq_cycleGraph_power {n s : ℕ} (hn : 3 ≤ n) :
    metricPower n s = power (cycleGraph n) s := by
  have hn' : n - 3 + 3 = n := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, hn'.symm⟩
  ext u v
  change (u ≠ v ∧ cycleMetric (m + 3) u v ≤ s) ↔
    (u ≠ v ∧ (cycleGraph (m + 3)).dist u v ≤ s)
  rw [MatchingCliqueCycle.cycle_distance]

/-- The cycle is preconnected, so ordinary and extended distance give the same power. -/
theorem metricPower_eq_graphPower {n s : ℕ} (hn : 3 ≤ n) :
    metricPower n s = graphPower (cycleGraph n) s := by
  rw [metricPower_eq_cycleGraph_power hn]
  ext x y
  change (x ≠ y ∧ (cycleGraph n).dist x y ≤ s) ↔
    (x ≠ y ∧ (cycleGraph n).edist x y ≤ (s : ℕ∞))
  rw [← (preconnected_cycleGraph x y).coe_dist_eq_edist, ENat.natCast_le_natCast]

/-- The distance-power correspondence also holds for the two-vertex cycle,
including at radius zero. -/
theorem metricPower_two_eq_graphPower (s : ℕ) :
    metricPower 2 s = graphPower (cycleGraph 2) s := by
  ext x y
  rw [cycleGraph_two_eq_top]
  change (x ≠ y ∧ cycleMetric 2 x y ≤ s) ↔
    (x ≠ y ∧ (⊤ : SimpleGraph (Fin 2)).edist x y ≤ (s : ℕ∞))
  by_cases hxy : x = y
  · simp [hxy]
  · have hdist : ∀ a b : Fin 2, a ≠ b → cycleMetric 2 a b = 1 := by decide
    rw [hdist x y hxy, edist_top_of_ne hxy, ← ENat.natCast_one, ENat.natCast_le_natCast]

theorem edgeCount_eq_card_graphPower_edgeSet {n s : ℕ} (hn : 2 ≤ n)
    (U : Finset (Fin n)) :
    edgeCount n s U = Nat.card (((graphPower (cycleGraph n) s).induce (U : Set (Fin n))).edgeSet) := by
  have hpower : metricPower n s = graphPower (cycleGraph n) s := by
    by_cases h : n = 2
    · subst n
      exact metricPower_two_eq_graphPower s
    · exact metricPower_eq_graphPower (by omega)
  rw [← hpower, edgeCount, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

private theorem card_add_card_compl_fin {n : ℕ} (U : Finset (Fin n)) :
    U.card + Uᶜ.card = n := by
  rw [Finset.card_add_card_compl, Fintype.card_fin]

/-- In the interior range the sharp upper bound is attained exactly by cyclic intervals. -/
theorem interior_edgeCount_classification {n s k : ℕ} (hs : 0 < s) (hn : 2 * s + 3 ≤ n)
    (hk : s + 1 ≤ k) (hkc : s + 1 ≤ n - k)
    (U : Finset (Fin n)) (hcard : U.card = k) :
    edgeCount n s U ≤ s * k - (s + 1).choose 2 ∧
      (edgeCount n s U = s * k - (s + 1).choose 2 ↔ IsCyclicInterval U) := by
  subst k
  have hsum := card_add_card_compl_fin U
  have hUc : s + 1 ≤ Uᶜ.card := by omega
  by_cases hinterval : IsCyclicInterval U
  · have heq := edgeCount_of_isCyclicInterval hinterval hk (by omega)
    exact ⟨heq.le, ⟨fun _ => hinterval, fun _ => heq⟩⟩
  · have hlt := edgeCount_lt_interval_bound hs hn U hk hUc hinterval
    exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim, fun h => (hinterval h).elim⟩⟩

/-- An interval of size at least `s + 1` attains the interval count when its
complement has at least `s` vertices. -/
theorem exists_interior_edgeCount_eq {n s k : ℕ} (hk : s + 1 ≤ k) (hks : k + s ≤ n) :
    ∃ U : Finset (Fin n), U.card = k ∧ edgeCount n s U = s * k - (s + 1).choose 2 := by
  obtain ⟨U, hU, hinterval⟩ := exists_isCyclicInterval_card (show k ≤ n by omega)
  subst k
  exact ⟨U, rfl, edgeCount_of_isCyclicInterval hinterval hk hks⟩

/-- A set maximizes induced edges among all sets of its cardinality. -/
def IsEdgeMaximizer {n : ℕ} (s : ℕ) (U : Finset (Fin n)) : Prop :=
  ∀ V : Finset (Fin n), V.card = U.card → edgeCount n s V ≤ edgeCount n s U

private theorem edgeCount_compl_le_iff {n s : ℕ} (hn : 2 * s < n)
    {U V : Finset (Fin n)} (hcard : V.card = U.card) :
    edgeCount n s Vᶜ ≤ edgeCount n s Uᶜ ↔ edgeCount n s V ≤ edgeCount n s U := by
  have hU := deficit_compl hn U
  have hV := deficit_compl hn V
  have hcardC : Vᶜ.card = Uᶜ.card := by
    have := card_add_card_compl_fin U
    have := card_add_card_compl_fin V
    omega
  rw [hcard, hcardC] at hV
  have hboundU := edgeCount_le_mul_card hn U
  have hboundV := edgeCount_le_mul_card hn V
  have hboundUc := edgeCount_le_mul_card hn Uᶜ
  have hboundVc := edgeCount_le_mul_card hn Vᶜ
  rw [hcard] at hboundV
  rw [hcardC] at hboundVc
  omega

theorem isEdgeMaximizer_compl_iff {n s : ℕ} (hn : 2 * s < n) (U : Finset (Fin n)) :
    IsEdgeMaximizer s Uᶜ ↔ IsEdgeMaximizer s U := by
  have forward (W : Finset (Fin n)) (h : IsEdgeMaximizer s Wᶜ) : IsEdgeMaximizer s W := by
    intro V hcard
    have hcardC : Vᶜ.card = Wᶜ.card := by
      have := card_add_card_compl_fin W
      have := card_add_card_compl_fin V
      omega
    exact (edgeCount_compl_le_iff hn hcard).1 (h Vᶜ hcardC)
  exact ⟨forward U, fun h => forward Uᶜ (by simpa only [compl_compl] using h)⟩

theorem isEdgeMaximizer_of_cycle_le {n s : ℕ} (hn : n ≤ 2 * s + 1) (U : Finset (Fin n)) :
    IsEdgeMaximizer s U := by
  intro V hcard
  rw [edgeCount_eq_choose_two_of_cycle_le hn V, edgeCount_eq_choose_two_of_cycle_le hn U, hcard]

theorem isEdgeMaximizer_iff_isClique_of_card_le {n s : ℕ} {U : Finset (Fin n)}
    (hcard : U.card ≤ s + 1) :
    IsEdgeMaximizer s U ↔ (metricPower n s).IsClique (U : Set (Fin n)) := by
  rw [← edgeCount_eq_choose_two_iff]
  constructor
  · intro hmax
    obtain ⟨V, hV, hinterval⟩ := exists_isCyclicInterval_card (card_finset_fin_le U)
    have hle := hmax V hV
    rw [edgeCount_of_isCyclicInterval_of_card_le hinterval (by omega : V.card ≤ s + 1), hV] at hle
    exact le_antisymm (edgeCount_le_choose_two n s U) hle
  · intro heq V hV
    rw [heq, ← hV]
    exact edgeCount_le_choose_two n s V

theorem isEdgeMaximizer_iff_isCyclicInterval {n s : ℕ} (hs : 0 < s) (hn : 2 * s + 3 ≤ n)
    {U : Finset (Fin n)} (hU : s + 1 ≤ U.card) (hUc : s + 1 ≤ Uᶜ.card) :
    IsEdgeMaximizer s U ↔ IsCyclicInterval U := by
  have hsum := card_add_card_compl_fin U
  have hkc : s + 1 ≤ n - U.card := by omega
  rw [← (interior_edgeCount_classification hs hn hU hkc U rfl).2]
  constructor
  · intro hmax
    have hatt : U.card + s ≤ n := by omega
    obtain ⟨V, hV, heq⟩ := exists_interior_edgeCount_eq (n := n) (k := U.card) hU hatt
    have hle := hmax V hV
    rw [heq] at hle
    exact le_antisymm (interior_edgeCount_classification hs hn hU hkc U rfl).1 hle
  · intro heq V hV
    rw [heq]
    exact (interior_edgeCount_classification hs hn hU hkc V hV).1

/-- The smaller side of the cut, taking the original set in a tie. -/
def smallerSide {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n) :=
  if U.card ≤ Uᶜ.card then U else Uᶜ

private theorem isCyclicInterval_smallerSide {n : ℕ} {U : Finset (Fin n)}
    (hU : IsCyclicInterval U) : IsCyclicInterval (smallerSide U) := by
  unfold smallerSide
  split
  · exact hU
  · exact isCyclicInterval_of_compl Uᶜ (by simpa only [compl_compl] using hU)

theorem card_smallerSide {n : ℕ} (U : Finset (Fin n)) :
    (smallerSide U).card = min U.card (n - U.card) := by
  have hsum := card_add_card_compl_fin U
  have hcomp : n - U.card = Uᶜ.card := by omega
  unfold smallerSide
  rw [hcomp]
  split
  · exact (min_eq_left (by assumption)).symm
  · exact (min_eq_right (by omega)).symm

theorem isEdgeMaximizer_iff_smallerSide_isClique {n s : ℕ} (hn : 2 * s < n)
    (U : Finset (Fin n)) (hm : (smallerSide U).card ≤ s + 1) :
    IsEdgeMaximizer s U ↔ (metricPower n s).IsClique (smallerSide U : Set (Fin n)) := by
  rw [← isEdgeMaximizer_iff_isClique_of_card_le hm]
  unfold smallerSide
  split
  · rfl
  · exact (isEdgeMaximizer_compl_iff hn U).symm

/-- A uniform expression for the maximum at a given cardinality. -/
def maxEdgeCount (n s k : ℕ) : ℕ :=
  if n ≤ 2 * s + 1 then k.choose 2 else
    let m := min k (n - k)
    if m ≤ s + 1 then s * k - (s * m - m.choose 2)
    else s * k - (s + 1).choose 2

/-- The formula is an upper bound and is attained at every feasible cardinality. -/
theorem maxEdgeCount_spec {n s k : ℕ} (hs : 0 < s) (hk : k ≤ n) :
    (∀ U : Finset (Fin n), U.card = k → edgeCount n s U ≤ maxEdgeCount n s k) ∧
      ∃ U : Finset (Fin n), U.card = k ∧ edgeCount n s U = maxEdgeCount n s k := by
  by_cases hcomplete : n ≤ 2 * s + 1
  · obtain ⟨V, hV, _⟩ := exists_isCyclicInterval_card hk
    simp only [maxEdgeCount, ite_eq_left hcomplete]
    refine ⟨fun U hU => ?_, V, hV, ?_⟩
    · rw [edgeCount_eq_choose_two_of_cycle_le hcomplete U, hU]
    · rw [edgeCount_eq_choose_two_of_cycle_le hcomplete V, hV]
  have hn : 2 * s < n := by omega
  simp only [maxEdgeCount, ite_eq_right hcomplete]
  let m := min k (n - k)
  change (∀ U : Finset (Fin n), U.card = k → edgeCount n s U ≤
      (if m ≤ s + 1 then s * k - (s * m - m.choose 2) else s * k - (s + 1).choose 2)) ∧
    ∃ U : Finset (Fin n), U.card = k ∧ edgeCount n s U =
      (if m ≤ s + 1 then s * k - (s * m - m.choose 2) else s * k - (s + 1).choose 2)
  by_cases hm : m ≤ s + 1
  · simp only [ite_eq_left hm]
    have deficit (U : Finset (Fin n)) (hU : U.card = k) :
        s * k - edgeCount n s U = s * m - edgeCount n s (smallerSide U) := by
      have hcard := card_smallerSide U
      rw [hU] at hcard
      change (smallerSide U).card = m at hcard
      by_cases hle : U.card ≤ Uᶜ.card
      · simp only [smallerSide, ite_eq_left hle] at hcard ⊢
        rw [← hcard, hU]
      · simp only [smallerSide, ite_eq_right hle] at hcard ⊢
        rw [← hcard, ← hU, deficit_compl hn U]
    constructor
    · intro U hU
      have hdef := deficit U hU
      have hcap := edgeCount_le_choose_two n s (smallerSide U)
      rw [card_smallerSide U, hU] at hcap
      change edgeCount n s (smallerSide U) ≤ m.choose 2 at hcap
      have hbound := edgeCount_le_mul_card hn U
      rw [hU] at hbound
      omega
    · obtain ⟨U, hU, hinterval⟩ := exists_isCyclicInterval_card hk
      have hcard : (smallerSide U).card = m := by rw [card_smallerSide, hU]
      have hedge := edgeCount_of_isCyclicInterval_of_card_le (s := s)
        (isCyclicInterval_smallerSide hinterval) (by omega)
      rw [hcard] at hedge
      have hbound := edgeCount_le_mul_card hn U
      rw [hU] at hbound
      refine ⟨U, hU, ?_⟩
      have hdef := deficit U hU
      omega
  · simp only [ite_eq_right hm]
    have hmk : m ≤ k := min_le_left _ _
    have hmkc : m ≤ n - k := min_le_right _ _
    have hni : 2 * s + 3 ≤ n := by omega
    exact ⟨fun U hU => (interior_edgeCount_classification hs hni (by omega) (by omega) U hU).1,
      exists_interior_edgeCount_eq (n := n) (s := s) (k := k) (by omega) (by omega)⟩

theorem isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount {n s : ℕ} (hs : 0 < s)
    (U : Finset (Fin n)) :
    IsEdgeMaximizer s U ↔ edgeCount n s U = maxEdgeCount n s U.card := by
  obtain ⟨hupper, V, hV, heq⟩ := maxEdgeCount_spec hs (card_finset_fin_le U)
  constructor
  · intro h
    exact le_antisymm (hupper U rfl) (heq ▸ h V hV)
  · intro h W hW
    rw [h]
    exact hupper W hW

/-- Every cyclic interval attains the maximum at its cardinality. -/
theorem edgeCount_eq_maxEdgeCount_of_isCyclicInterval {n s : ℕ} (hs : 0 < s)
    {U : Finset (Fin n)} (hU : IsCyclicInterval U) :
    edgeCount n s U = maxEdgeCount n s U.card := by
  apply (isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount hs U).1
  by_cases hcomplete : n ≤ 2 * s + 1
  · exact isEdgeMaximizer_of_cycle_le hcomplete U
  by_cases hm : (smallerSide U).card ≤ s + 1
  · exact (isEdgeMaximizer_iff_smallerSide_isClique (by omega) U hm).2
      (isClique_of_isCyclicInterval_of_card_le (isCyclicInterval_smallerSide hU) hm)
  have hsum := card_add_card_compl_fin U
  rw [card_smallerSide] at hm
  have hmin := Nat.lt_of_not_ge hm
  have hcard := hmin.trans_le (min_le_left _ _)
  have hcompl := hmin.trans_le (min_le_right _ _)
  exact (isEdgeMaximizer_iff_isCyclicInterval hs (by omega) (by omega) (by omega)).2 hU

/-- The opposite vertex on the cycle of even length `2 * s + 2`. -/
def antipode {s : ℕ} (x : Fin (2 * s + 2)) : Fin (2 * s + 2) :=
  x + ⟨s + 1, by omega⟩

private theorem antipode_involutive (s : ℕ) :
    Function.Involutive (antipode (s := s)) := by
  let h : Fin (2 * s + 2) := ⟨s + 1, by omega⟩
  have hdouble : h + h = 0 := by
    apply Fin.ext
    change ((s + 1) + (s + 1)) % (2 * s + 2) = 0
    rw [show (s + 1) + (s + 1) = 2 * s + 2 by omega, Nat.mod_self]
  intro x
  change x + h + h = x
  rw [add_assoc, hdouble, add_zero]

private theorem adj_iff_ne_antipode {s : ℕ} (x y : Fin (2 * s + 2)) :
    (metricPower (2 * s + 2) s).Adj x y ↔ x ≠ y ∧ y ≠ antipode x := by
  let h : Fin (2 * s + 2) := ⟨s + 1, by omega⟩
  have hopposite : y = antipode x ↔ (y - x).val = s + 1 := by
    change y = x + h ↔ (y - x).val = h.val
    rw [Fin.val_eq_val]
    constructor
    · rintro rfl
      exact add_sub_cancel_left x h
    · intro hy
      rw [← hy, add_comm x (y - x), sub_add_cancel]
  have hzero : (y - x).val = 0 ↔ x = y := by
    rw [← Fin.val_zero (n := 2 * s + 2), Fin.val_eq_val, sub_eq_zero, eq_comm]
  have hpos : 0 < (y - x).val ↔ x ≠ y :=
    Nat.pos_iff_ne_zero.trans (not_congr hzero)
  have hnop : y ≠ antipode x ↔ (y - x).val ≠ s + 1 := not_congr hopposite
  rw [adj_iff_offset, hpos, and_congr_right_iff]
  intro _
  rw [hnop]
  omega

/-- At the middle size on the even exceptional cycle, a maximizer contains exactly
one vertex from every antipodal pair. -/
theorem isEdgeMaximizer_iff_antipodal_transversal {s : ℕ}
    (U : Finset (Fin (2 * s + 2))) (hU : U.card = s + 1) :
    IsEdgeMaximizer s U ↔ ∀ x, x ∈ U ↔ antipode x ∉ U := by
  rw [isEdgeMaximizer_iff_isClique_of_card_le hU.le]
  constructor
  · intro hclique
    have hsep : ∀ x ∈ U, antipode x ∉ U := by
      intro x hx hy
      have hne : x ≠ antipode x := by
        intro heq
        have hoff : (antipode x - x).val = s + 1 := by
          change (x + (⟨s + 1, by omega⟩ : Fin (2 * s + 2)) - x).val = s + 1
          rw [add_sub_cancel_left]
        rw [← heq, sub_self] at hoff
        change 0 = s + 1 at hoff
        omega
      exact ((adj_iff_ne_antipode x (antipode x)).1 (hclique hx hy hne)).2 rfl
    have hsub : U.image antipode ⊆ Uᶜ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_compl.mpr (hsep x hx)
    have himage : U.image antipode = Uᶜ := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_image_of_injective _ (antipode_involutive s).injective]
      have hsum := card_add_card_compl_fin U
      omega
    intro x
    refine ⟨hsep x, fun hx => ?_⟩
    have hx' : antipode x ∈ U.image antipode := by
      rw [himage]
      exact Finset.mem_compl.mpr hx
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hx'
    exact (antipode_involutive s).injective heq ▸ hy
  · intro htrans x hx y hy hxy
    apply (adj_iff_ne_antipode x y).2
    exact ⟨hxy, fun heq => (htrans x).1 hx (heq ▸ hy)⟩

private theorem adj_signed_offsets {n s : ℕ} [NeZero n] (hn : 2 * s < n)
    (a p q : Fin n) (hp : p.val ≤ s) (hq : q.val ≤ s) (hqpos : 0 < q.val) :
    (metricPower n s).Adj (a - q) (a + p) ↔
      p.val + q.val ≤ s ∨ n - s ≤ p.val + q.val := by
  have hd : a + p - (a - q) = p + q := by abel
  rw [adj_iff_offset, hd, Fin.val_add_eq_of_add_lt (by omega)]
  omega

private theorem adj_of_small_offsets {n s : ℕ} {i j : Fin n}
    (hi : i.val ≤ s) (hj : j.val ≤ s) (hne : i ≠ j) :
    (metricPower n s).Adj i j := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [adj_iff_offset, Fin.sub_val_of_le hij.le]
    change i.val < j.val at hij
    exact ⟨by omega, Or.inl (by omega)⟩
  · apply SimpleGraph.Adj.symm
    rw [adj_iff_offset, Fin.sub_val_of_le hji.le]
    change j.val < i.val at hji
    exact ⟨by omega, Or.inl (by omega)⟩

/-- The small cliques can be enumerated by choosing an anchor and offsets on either side. -/
def HasSignedOffsets {n : ℕ} (s : ℕ) (U : Finset (Fin n)) : Prop :=
  ∃ a : Fin n, ∃ P Q : Finset (Fin n),
    (∀ p ∈ P, 0 < p.val ∧ p.val ≤ s) ∧
    (∀ q ∈ Q, 0 < q.val ∧ q.val ≤ s) ∧
    P.card + Q.card = U.card - 1 ∧
    U = insert a (P.image (fun p => a + p) ∪ Q.image (fun q => a - q)) ∧
    ∀ p ∈ P, ∀ q ∈ Q, p.val + q.val ≤ s ∨ n - s ≤ p.val + q.val

private theorem isClique_iff_hasSignedOffsets {n s : ℕ} (hn : 2 * s < n)
    {U : Finset (Fin n)} (hU : U.Nonempty) :
    (metricPower n s).IsClique (U : Set (Fin n)) ↔ HasSignedOffsets s U := by
  let : NeZero n := ⟨by omega⟩
  constructor
  · intro hclique
    obtain ⟨a, ha⟩ := hU
    let P := Finset.univ.filter (fun p : Fin n => 0 < p.val ∧ p.val ≤ s ∧ a + p ∈ U)
    let Q := Finset.univ.filter (fun q : Fin n => 0 < q.val ∧ q.val ≤ s ∧ a - q ∈ U)
    have hP (p : Fin n) : p ∈ P ↔ 0 < p.val ∧ p.val ≤ s ∧ a + p ∈ U := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    have hQ (q : Fin n) : q ∈ Q ↔ 0 < q.val ∧ q.val ≤ s ∧ a - q ∈ U := by
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiff {p q : Fin n} (hp : p ∈ P) (hq : q ∈ Q) : a - q ≠ a + p := by
      intro heq
      have hd : a + p - (a - q) = p + q := by abel
      have hsum : p.val + q.val < n := by
        have := ((hP p).1 hp).2.1
        have := ((hQ q).1 hq).2.1
        omega
      rw [heq, sub_self] at hd
      have hv := congrArg Fin.val hd
      rw [Fin.val_zero, Fin.val_add_eq_of_add_lt hsum] at hv
      have := ((hP p).1 hp).1
      omega
    have hpair : Disjoint (P.image (fun p => a + p)) (Q.image (fun q => a - q)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hy
      exact hdiff hp hq heq
    have hanchor : a ∉ P.image (fun p => a + p) ∪ Q.image (fun q => a - q) := by
      intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx
        have hpzero : p = 0 := add_left_cancel (heq.trans (add_zero a).symm)
        simpa [hpzero] using ((hP p).1 hp).1
      · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hx
        have hqzero : q = 0 := sub_right_injective (heq.trans (sub_zero a).symm)
        simpa [hqzero] using ((hQ q).1 hq).1
    have hset : U = insert a (P.image (fun p => a + p) ∪ Q.image (fun q => a - q)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        have hadj := (adj_iff_offset (s := s) a x).1 (hclique ha hx (fun h => hxa h.symm))
        have hforward : a + (x - a) = x := by rw [add_comm, sub_add_cancel]
        have hback : a - (a - x) = x := sub_sub_cancel a x
        refine Or.inr ?_
        rcases hadj.2 with hshort | hlong
        · exact Or.inl ⟨x - a, (hP _).2 ⟨hadj.1, hshort, by simpa only [hforward] using hx⟩, hforward⟩
        · have hneg : a - x = -(x - a) := by abel
          have hval : (a - x).val = n - (x - a).val := by
            have hnonzero : ¬ (x - a).val ≤ 0 := Nat.not_le.mpr hadj.1
            calc
              (a - x).val = ((0 : Fin n) - (x - a)).val := by rw [hneg, zero_sub]
              _ = n - (x - a).val := by
                rw [val_sub_eq_ite, Fin.val_zero, ite_eq_right hnonzero, Nat.add_zero]
          have hx' := (x - a).isLt
          exact Or.inr ⟨a - x, (hQ _).2 ⟨by omega, by omega, by simpa only [hback] using hx⟩, hback⟩
      · rintro (rfl | ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ha
        · exact ((hP p).1 hp).2.2
        · exact ((hQ q).1 hq).2.2
    refine ⟨a, P, Q, fun p hp => ⟨((hP p).1 hp).1, ((hP p).1 hp).2.1⟩,
      fun q hq => ⟨((hQ q).1 hq).1, ((hQ q).1 hq).2.1⟩, ?_, hset, ?_⟩
    · rw [hset, Finset.card_insert_of_notMem hanchor, Finset.card_union_of_disjoint hpair,
        Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),
        Finset.card_image_of_injective _ (fun _ _ h => sub_right_injective h)]
      omega
    · intro p hp q hq
      obtain ⟨_, hps, hpU⟩ := (hP p).1 hp
      obtain ⟨hqpos, hqs, hqU⟩ := (hQ q).1 hq
      exact (adj_signed_offsets hn a p q hps hqs hqpos).1 (hclique hqU hpU (hdiff hp hq))
  · rintro ⟨a, P, Q, hP, hQ, _, hset, hmixed⟩
    have hoff (x : Fin n) (hx : x ∈ U) :
        (∃ p : Fin n, (p = 0 ∨ p ∈ P) ∧ a + p = x) ∨
        (∃ q : Fin n, q ∈ Q ∧ a - q = x) := by
      rw [hset, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with hxa | hx | hx
      · exact Or.inl ⟨0, Or.inl rfl, (add_zero a).trans hxa.symm⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact Or.inl ⟨p, Or.inr hp, rfl⟩
      · exact Or.inr (Finset.mem_image.mp hx)
    have hpos (p : Fin n) (hp : p = 0 ∨ p ∈ P) : p.val ≤ s := by
      rcases hp with rfl | hp
      · exact Nat.zero_le s
      · exact (hP p hp).2
    have hadj (p q : Fin n) (hp : p = 0 ∨ p ∈ P) (hq : q ∈ Q) :
        (metricPower n s).Adj (a - q) (a + p) := by
      apply (adj_signed_offsets hn a p q (hpos p hp) (hQ q hq).2 (hQ q hq).1).2
      rcases hp with rfl | hp
      · exact Or.inl (by simpa using (hQ q hq).2)
      · exact hmixed p hp q hq
    intro x hx y hy hxy
    rcases hoff x hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
      rcases hoff y hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [adj_iff_offset, add_sub_add_left_eq_sub, ← adj_iff_offset]
      exact adj_of_small_offsets (hpos p hp) (hpos q hq) (fun heq => hxy (heq ▸ rfl))
    · exact (hadj p q hp hq).symm
    · exact hadj q p hq hp
    · have hd : a - q - (a - p) = p - q := by abel
      rw [adj_iff_offset, hd, ← adj_iff_offset]
      exact adj_of_small_offsets (hQ q hq).2 (hQ p hp).2 (fun heq => hxy (heq ▸ rfl))

theorem isEdgeMaximizer_iff_smallerSide_hasSignedOffsets {n s : ℕ}
    (hn : 2 * s < n) (U : Finset (Fin n)) (hm : (smallerSide U).card ≤ s + 1) :
    IsEdgeMaximizer s U ↔ smallerSide U = ∅ ∨ HasSignedOffsets s (smallerSide U) := by
  rw [isEdgeMaximizer_iff_smallerSide_isClique hn U hm]
  by_cases h : smallerSide U = ∅
  · rw [h]
    refine ⟨fun _ => Or.inl rfl, ?_⟩
    intro _ x hx
    exact (Finset.notMem_empty x hx).elim
  · rw [or_iff_right h]
    exact isClique_iff_hasSignedOffsets hn (Finset.nonempty_iff_ne_empty.mpr h)

/-- The maximizing sets at all cardinalities for positive radius. The small-side
case includes the empty set and applies at the overlap with the interval theorem. -/
theorem isEdgeMaximizer_classification {n s : ℕ} (hs : 0 < s) (U : Finset (Fin n)) :
    IsEdgeMaximizer s U ↔
      if n ≤ 2 * s + 1 then True
      else if (smallerSide U).card ≤ s + 1 then
        smallerSide U = ∅ ∨ HasSignedOffsets s (smallerSide U)
      else IsCyclicInterval U := by
  by_cases hcomplete : n ≤ 2 * s + 1
  · simp only [ite_eq_left hcomplete, iff_true]
    exact isEdgeMaximizer_of_cycle_le hcomplete U
  · rw [ite_eq_right hcomplete]
    by_cases hm : (smallerSide U).card ≤ s + 1
    · rw [ite_eq_left hm]
      exact isEdgeMaximizer_iff_smallerSide_hasSignedOffsets (by omega) U hm
    · rw [ite_eq_right hm]
      have hsum := card_add_card_compl_fin U
      rw [card_smallerSide] at hm
      have hmk : min U.card (n - U.card) ≤ U.card := min_le_left _ _
      have hmkc : min U.card (n - U.card) ≤ n - U.card := min_le_right _ _
      exact isEdgeMaximizer_iff_isCyclicInterval hs (by omega) (by omega) (by omega)

/-- A maximizing set in the graph power is characterized by its exact induced-edge
cardinality and by the complete, small-side, and cyclic-interval cases. -/
theorem graphPower_isEdgeMaximizer_classification {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (U : Finset (Fin n)) :
    let e (W : Finset (Fin n)) :=
      Nat.card (((graphPower (cycleGraph n) s).induce (W : Set (Fin n))).edgeSet)
    ((∀ V : Finset (Fin n), V.card = U.card → e V ≤ e U) ↔
      e U = maxEdgeCount n s U.card) ∧
    ((∀ V : Finset (Fin n), V.card = U.card → e V ≤ e U) ↔
      if n ≤ 2 * s + 1 then True
      else if (smallerSide U).card ≤ s + 1 then
        smallerSide U = ∅ ∨ HasSignedOffsets s (smallerSide U)
      else IsCyclicInterval U) := by
  dsimp only
  simp only [← edgeCount_eq_card_graphPower_edgeSet hn]
  exact ⟨isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount hs U,
    isEdgeMaximizer_classification hs U⟩

end CyclePowerClassification
