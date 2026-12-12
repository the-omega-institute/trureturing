/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Gives the sharp induced-edge count and classifies every maximizing vertex set in a power of a cycle. -/

import D5.S3.Combinatorics.Graph.Walks.MatchingCliqueCycle
import D5.S3.Combinatorics.Graph.WellCoveredPowerCliqueProduct
import D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.MinMax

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

private theorem cyclicDistance_comm {n : ℕ} (i j : Fin n) :
    cycleMetric _ i j = cycleMetric _ j i := by
  unfold cycleMetric
  rw [Nat.dist_comm i.val j.val]

private theorem add_le_image_of_strictMono {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) (i : Fin m) (k : ℕ) :
    ∀ hk : i.val + k < m, (f i).val + k ≤ (f ⟨i.val + k, hk⟩).val := by
  induction k with
  | zero =>
      intro hk
      have hzero : (⟨i.val + 0, hk⟩ : Fin m) = i := Fin.ext rfl
      simpa only [hzero, Nat.add_zero] using (Nat.le_refl (f i).val)
  | succ k ih =>
      intro hk
      have hk' : i.val + k < m := by omega
      have hstep : (⟨i.val + k, hk'⟩ : Fin m) < ⟨i.val + (k + 1), hk⟩ := by
        change i.val + k < i.val + (k + 1)
        omega
      have himage : (f ⟨i.val + k, hk'⟩).val < (f ⟨i.val + (k + 1), hk⟩).val :=
        hf hstep
      have hprev := ih hk'
      omega

private theorem val_add_gap_le_of_strictMono {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) {i j : Fin m} (hij : i ≤ j) :
    (f i).val + (j.val - i.val) ≤ (f j).val := by
  have hval : i.val ≤ j.val := hij
  have hsum : i.val + (j.val - i.val) = j.val := by omega
  have hlt : i.val + (j.val - i.val) < m := by
    rw [hsum]
    exact j.isLt
  have hend : (⟨i.val + (j.val - i.val), hlt⟩ : Fin m) = j := Fin.ext hsum
  simpa only [hend] using add_le_image_of_strictMono hf i (j.val - i.val) hlt

private theorem cyclicDistance_le_of_strictMono_of_le {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) {i j : Fin m} (hij : i ≤ j) :
    cycleMetric _ i j ≤ cycleMetric _ (f i) (f j) := by
  have hj : j.val < m := j.isLt
  have hfj : (f j).val < n := (f j).isLt
  have hm : 0 < m := by omega
  have hlast : m - 1 < m := by omega
  let first : Fin m := ⟨0, hm⟩
  let last : Fin m := ⟨m - 1, hlast⟩
  have hfirst_le : first ≤ i := Nat.zero_le i.val
  have hlast_le : j ≤ last := by
    change j.val ≤ m - 1
    omega
  -- The wraparound arc uses the prefix before i and the suffix starting at j.
  have hprefix : i.val ≤ (f i).val := by
    have h := val_add_gap_le_of_strictMono hf hfirst_le
    change (f first).val + (i.val - 0) ≤ (f i).val at h
    omega
  have hsuffix : m - j.val ≤ n - (f j).val := by
    have h := val_add_gap_le_of_strictMono hf hlast_le
    change (f j).val + (m - 1 - j.val) ≤ (f last).val at h
    have hflast : (f last).val < n := (f last).isLt
    omega
  have hval : i.val ≤ j.val := hij
  have hfval : (f i).val ≤ (f j).val := hf.monotone hij
  have hgap := val_add_gap_le_of_strictMono hf hij
  unfold cycleMetric
  rw [Nat.dist_eq_sub_of_le hval, Nat.dist_eq_sub_of_le hfval]
  apply min_le_min
  · omega
  · omega

/-- Compressing the image of a strictly increasing enumeration contracts cyclic distance. -/
private theorem cyclicDistance_le_of_strictMono {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) (i j : Fin m) :
    cycleMetric _ i j ≤ cycleMetric _ (f i) (f j) := by
  rcases le_total i j with hij | hji
  · exact cyclicDistance_le_of_strictMono_of_le hf hij
  · simpa only [cyclicDistance_comm j i, cyclicDistance_comm (f j) (f i)] using
      cyclicDistance_le_of_strictMono_of_le hf hji

private theorem cyclicDistance_le_of_orderEmbedding {m n : ℕ} (e : Fin m ↪o Fin n) (i j : Fin m) :
    cycleMetric _ i j ≤ cycleMetric _ (e i) (e j) :=
  cyclicDistance_le_of_strictMono e.strictMono i j

/-- Enumerate the selected vertices in increasing order. -/
private def sortedEmbedding {m n : ℕ} (U : Finset (Fin n)) (hU : U.card = m) : Fin m ↪o Fin n :=
  U.orderEmbOfFin hU

/-- The position of a selected vertex in the increasing enumeration. -/
private def compressedIndex {m n : ℕ} (U : Finset (Fin n)) (hU : U.card = m)
    (v : Fin n) (hv : v ∈ U) : Fin m :=
  (U.orderIsoOfFin hU).symm ⟨v, hv⟩

private theorem sortedEmbedding_compressedIndex {m n : ℕ} (U : Finset (Fin n))
    (hU : U.card = m) (v : Fin n) (hv : v ∈ U) :
    sortedEmbedding U hU (compressedIndex U hU v hv) = v := by
  change U.orderEmbOfFin hU ((U.orderIsoOfFin hU).symm ⟨v, hv⟩) = v
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private theorem cyclicDistance_compressedIndex_le {m n : ℕ} (U : Finset (Fin n)) (hU : U.card = m)
    {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) :
    cycleMetric _ (compressedIndex U hU i hi) (compressedIndex U hU j hj) ≤
      cycleMetric _ i j := by
  simpa only [sortedEmbedding_compressedIndex] using
    cyclicDistance_le_of_orderEmbedding (sortedEmbedding U hU)
      (compressedIndex U hU i hi) (compressedIndex U hU j hj)

/-- Four vertices in increasing order with alternating colors, starting with either color. -/
private structure AlternatingQuadruple {n : ℕ} (color : Fin n → Prop) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  ab : a < b
  bc : b < c
  cd : c < d
  colors : (color a ∧ ¬ color b ∧ color c ∧ ¬ color d) ∨
    (¬ color a ∧ color b ∧ ¬ color c ∧ color d)

/-- The ranks of four retained alternating vertices still alternate under the pulled-back color. -/
private def AlternatingQuadruple.compress {m n : ℕ} {color : Fin n → Prop}
    (q : AlternatingQuadruple color) (U : Finset (Fin n)) (hU : U.card = m)
    (ha : q.a ∈ U) (hb : q.b ∈ U) (hc : q.c ∈ U) (hd : q.d ∈ U) :
    AlternatingQuadruple (fun i => color (sortedEmbedding U hU i)) where
  a := compressedIndex U hU q.a ha
  b := compressedIndex U hU q.b hb
  c := compressedIndex U hU q.c hc
  d := compressedIndex U hU q.d hd
  ab := (U.orderIsoOfFin hU).symm.strictMono
    (show (⟨q.a, ha⟩ : ↥U) < ⟨q.b, hb⟩ from q.ab)
  bc := (U.orderIsoOfFin hU).symm.strictMono
    (show (⟨q.b, hb⟩ : ↥U) < ⟨q.c, hc⟩ from q.bc)
  cd := (U.orderIsoOfFin hU).symm.strictMono
    (show (⟨q.c, hc⟩ : ↥U) < ⟨q.d, hd⟩ from q.cd)
  colors := by simpa only [sortedEmbedding_compressedIndex] using q.colors

/-- The interval of `k` backward offsets from `a`, including offset zero if `k > 0`. -/
private def oddBaseInterval {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).image (fun i => a - Fin.ofNat n i.val)

/-- Translation by `s + 1` on the cycle of length `2 * s + 3`. -/
private def oddBaseHalfStep (s : ℕ) : Fin (2 * s + 3) :=
  Fin.ofNat (2 * s + 3) (s + 1)

private theorem oddBaseHalfStep_val (s : ℕ) : (oddBaseHalfStep s).val = s + 1 := by
  rw [oddBaseHalfStep, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The translated vertex is at cycle distance `s + 1` from the original vertex. -/
private theorem oddBaseCycleDist_add_halfStep (s : ℕ) (x : Fin (2 * s + 3)) :
    cycleMetric _ x (x + oddBaseHalfStep s) = s + 1 := by
  have hx : x.val < 2 * s + 3 := x.isLt
  rw [cycleMetric, Fin.val_add, oddBaseHalfStep_val]
  by_cases hlt : x.val + (s + 1) < 2 * s + 3
  · rw [Nat.mod_eq_of_lt hlt]
    have hd : Nat.dist x.val (x.val + (s + 1)) = s + 1 := by
      unfold Nat.dist
      omega
    rw [hd]
    exact min_eq_left (by omega)
  · have hge : 2 * s + 3 ≤ x.val + (s + 1) := by omega
    have hrem : x.val + (s + 1) - (2 * s + 3) < 2 * s + 3 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hrem]
    have hd : Nat.dist x.val (x.val + (s + 1) - (2 * s + 3)) = s + 2 := by
      unfold Nat.dist
      omega
    have hcomplement : 2 * s + 3 - (s + 2) = s + 1 := by omega
    rw [hd, hcomplement]
    exact min_eq_right (by omega)

private theorem oddBase_halfStep_add_self (s : ℕ) :
    oddBaseHalfStep s + oddBaseHalfStep s = -(1 : Fin (2 * s + 3)) := by
  apply eq_neg_of_add_eq_zero_left
  apply Fin.ext
  have hlt : (s + 1) + (s + 1) < 2 * s + 3 := by omega
  have hsum : (s + 1) + (s + 1) + 1 = 2 * s + 3 := by omega
  rw [Fin.val_add, Fin.val_add, oddBaseHalfStep_val, Fin.val_one, Fin.val_zero,
    Nat.mod_eq_of_lt hlt, hsum, Nat.mod_self]

private theorem oddBase_orbit_succ (s : ℕ) (w : Fin (2 * s + 3)) (i : ℕ) :
    w + (2 * (i + 1) + 1) • oddBaseHalfStep s =
      ((w + (2 * i + 1) • oddBaseHalfStep s) + oddBaseHalfStep s) + oddBaseHalfStep s := by
  have hi : 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 := by omega
  calc
    w + (2 * (i + 1) + 1) • oddBaseHalfStep s =
        w + ((2 * i + 1 + 1) + 1) • oddBaseHalfStep s :=
      congrArg (fun j : ℕ => w + j • oddBaseHalfStep s) hi
    _ = _ := by simp only [add_nsmul, one_nsmul, add_assoc]

private theorem oddBase_orbit_eq_offset (s : ℕ) (w : Fin (2 * s + 3)) (i : ℕ) :
    w + (2 * i + 1) • oddBaseHalfStep s =
      w + oddBaseHalfStep s - Fin.ofNat (2 * s + 3) i := by
  induction i with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, one_nsmul, Fin.ofNat_zero, sub_zero]
  | succ i ih =>
      rw [oddBase_orbit_succ s w i, ih,
        add_assoc _ (oddBaseHalfStep s) (oddBaseHalfStep s), oddBase_halfStep_add_self,
        ← sub_eq_add_neg, sub_sub, Fin.ofNat_add, Fin.val_one]

private theorem oddBase_eq_interval_of_orbit_mem {s : ℕ} {U : Finset (Fin (2 * s + 3))}
    (w : Fin (2 * s + 3)) (hcard : U.card = s + 1)
    (orbit_mem : ∀ i : ℕ, i ≤ s → w + (2 * i + 1) • oddBaseHalfStep s ∈ U) :
    U = oddBaseInterval (w + oddBaseHalfStep s) (s + 1) := by
  rw [oddBaseInterval]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [← oddBase_orbit_eq_offset]
    exact orbit_mem i.val (Nat.le_of_lt_succ i.isLt)
  · have hinj : Function.Injective (fun i : Fin (s + 1) =>
        w + oddBaseHalfStep s - Fin.ofNat (2 * s + 3) i.val) := by
      intro i j hij
      have hoffset : Fin.ofNat (2 * s + 3) i.val = Fin.ofNat (2 * s + 3) j.val :=
        sub_right_inj.mp hij
      have heq := congrArg Fin.val hoffset
      have hi : i.val < 2 * s + 3 := by have := i.isLt; omega
      have hj : j.val < 2 * s + 3 := by have := j.isLt; omega
      apply Fin.ext
      simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using heq
    simp only [hcard, Finset.card_image_of_injective _ hinj, Finset.card_fin, le_refl]

/-- At the odd base size, the unique vertex outside `U` and its translate determines
both the alternating orbit and the interval occupied by `U`. -/
private theorem oddBase_structure {s : ℕ} (U : Finset (Fin (2 * s + 3)))
    (hcard : U.card = s + 1)
    (hshift : ∀ x ∈ U, x + oddBaseHalfStep s ∉ U) :
    ∃ w : Fin (2 * s + 3),
      Finset.univ \ (U ∪ U.image (fun x => x + oddBaseHalfStep s)) = {w} ∧
      (∀ i : ℕ, i ≤ s →
        w + (2 * i + 1) • oddBaseHalfStep s ∈ U ∧
        (w + (2 * i + 1) • oddBaseHalfStep s) + oddBaseHalfStep s ∉ U) ∧
      U = oddBaseInterval (w + oddBaseHalfStep s) (s + 1) := by
  let h := oddBaseHalfStep s
  let V := U.image (fun x => x + h)
  have hV : V.card = U.card := by
    change (U.image (fun x => x + h)).card = U.card
    apply Finset.card_image_of_injective
    intro x y hxy
    exact add_right_cancel hxy
  have hdisjoint : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro x hx hxV
    change x ∈ U.image (fun y => y + h) at hxV
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxV
    exact hshift y hy hx
  have hgap : (Finset.univ \ (U ∪ V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (U ∪ V)), Finset.card_fin,
      Finset.card_union_of_disjoint hdisjoint, hV, hcard]
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hgap
  have hw_out : w ∉ U := by
    have hw_mem : w ∈ Finset.univ \ (U ∪ V) := by
      rw [hw]
      exact Finset.mem_singleton.mpr rfl
    exact fun hwU => (Finset.mem_sdiff.mp hw_mem).2 (Finset.mem_union.mpr (Or.inl hwU))
  have shift_out (x : Fin (2 * s + 3)) (hx : x ∉ U) : x + h ∉ V := by
    intro hxV
    change x + h ∈ U.image (fun y => y + h) at hxV
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxV
    have heq : y = x := add_right_cancel hyx
    exact hx (heq ▸ hy)
  have mem_of_ne_gap (x : Fin (2 * s + 3)) (hne : x ≠ w) (hx : x ∉ V) : x ∈ U := by
    by_contra hnot
    have hout : x ∉ U ∪ V := fun hm => (Finset.mem_union.mp hm).elim hnot hx
    have hm : x ∈ Finset.univ \ (U ∪ V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hout⟩
    rw [hw] at hm
    exact hne (Finset.mem_singleton.mp hm)
  have orbit_ne_gap (i : ℕ) (hi : i ≤ s) : w + (2 * i + 1) • h ≠ w := by
    intro heq
    change w + (2 * i + 1) • oddBaseHalfStep s = w at heq
    rw [oddBase_orbit_eq_offset] at heq
    have hadd := sub_eq_iff_eq_add.mp heq
    have hoffset : oddBaseHalfStep s = Fin.ofNat (2 * s + 3) i := add_left_cancel hadd
    have hval := congrArg Fin.val hoffset
    rw [oddBaseHalfStep_val, Fin.val_ofNat, Nat.mod_eq_of_lt (show i < 2 * s + 3 by omega)] at hval
    omega
  have orbit_mem (i : ℕ) (hi : i ≤ s) : w + (2 * i + 1) • h ∈ U := by
    induction i with
    | zero =>
        have hne := orbit_ne_gap 0 hi
        simp only [Nat.mul_zero, Nat.zero_add, one_nsmul] at hne ⊢
        exact mem_of_ne_gap _ hne (shift_out w hw_out)
    | succ i ih =>
        apply mem_of_ne_gap _ (orbit_ne_gap (i + 1) hi)
        change w + (2 * (i + 1) + 1) • oddBaseHalfStep s ∉ V
        rw [oddBase_orbit_succ]
        exact shift_out _ (hshift _ (ih (by omega)))
  exact ⟨w, hw, fun i hi => ⟨orbit_mem i hi, hshift _ (orbit_mem i hi)⟩,
    oddBase_eq_interval_of_orbit_mem w hcard orbit_mem⟩

/-- The number of unordered edges with both endpoints in `U`. -/
noncomputable def edgeCount (n s : ℕ) (U : Finset (Fin n)) : ℕ :=
  ((metricPower n s).induce (U : Set (Fin n))).edgeFinset.card

private theorem metricPower_eq_cycleGraph_power {n s : ℕ} (hn : 3 ≤ n) :
    metricPower n s = power (cycleGraph n) s := by
  have hn' : n - 3 + 3 = n := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, hn'.symm⟩
  ext u v
  change (u ≠ v ∧ cycleMetric (m + 3) u v ≤ s) ↔
    (u ≠ v ∧ (cycleGraph (m + 3)).dist u v ≤ s)
  rw [MatchingCliqueCycle.cycle_distance]

private theorem edgeCount_le_of_copy {m n r s : ℕ} {U : Finset (Fin m)} {W : Finset (Fin n)}
    (f : Copy ((metricPower m r).induce (U : Set (Fin m)))
      ((metricPower n s).induce (W : Set (Fin n)))) :
    edgeCount m r U ≤ edgeCount n s W := by
  unfold edgeCount
  simp only [SimpleGraph.edgeFinset_card]
  exact Fintype.card_le_of_embedding f.mapEdgeSet

/-- Adjacency in terms of the forward offset from `x` to `y`. -/
private theorem adj_iff_offset {n s : ℕ} (x y : Fin n) :
    (metricPower n s).Adj x y ↔
      0 < (y - x).val ∧ ((y - x).val ≤ s ∨ n ≤ (y - x).val + s) := by
  change (x ≠ y ∧ min (Nat.dist x.val y.val) (n - Nat.dist x.val y.val) ≤ s) ↔ _
  rw [← Fin.val_ne_iff]
  have hx := x.isLt
  have hy := y.isLt
  by_cases hxy : x ≤ y
  · have hval : x.val ≤ y.val := hxy
    rw [Fin.coe_sub_iff_le.mpr hxy, Nat.dist_eq_sub_of_le hval]
    omega
  · have hyx : y < x := lt_of_not_ge hxy
    have hval : y.val ≤ x.val := le_of_lt hyx
    rw [Fin.coe_sub_iff_lt.mpr hyx, Nat.dist_eq_sub_of_le_right hval]
    omega

private noncomputable def neighborEquiv {n s : ℕ} (h : 2 * s < n) (x : Fin n) :
    Fin (2 * s) ≃ (metricPower n s).neighborSet x := by
  letI : NeZero n := ⟨by omega⟩
  -- The offsets are 1 through s and n - s through n - 1.
  let offset (k : Fin (2 * s)) : Fin n :=
    ⟨if k.val < s then k.val + 1 else n + k.val - 2 * s, by
      have hk := k.isLt
      split <;> omega⟩
  let toNeighbor (k : Fin (2 * s)) : (metricPower n s).neighborSet x :=
    ⟨offset k + x, by
      change (metricPower n s).Adj x (offset k + x)
      apply (adj_iff_offset x (offset k + x)).2
      rw [add_sub_cancel_right]
      have hk := k.isLt
      by_cases hks : k.val < s
      · simp only [offset, ite_eq_left hks]
        omega
      · simp only [offset, ite_eq_right hks]
        omega⟩
  refine Equiv.ofBijective toNeighbor ⟨?_, ?_⟩
  · intro k l hkl
    have hadd : offset k + x = offset l + x := congrArg Subtype.val hkl
    have hval : (offset k).val = (offset l).val := congrArg Fin.val (add_right_cancel hadd)
    apply Fin.ext
    have hk := k.isLt
    have hl := l.isLt
    by_cases hks : k.val < s <;> by_cases hls : l.val < s <;>
      simp only [offset, hks, hls, ite_true, ite_false] at hval <;> omega
  · intro y
    let d : Fin n := y.val - x
    have hd : 0 < d.val ∧ (d.val ≤ s ∨ n ≤ d.val + s) :=
      (adj_iff_offset x y.val).1 y.property
    have hdlt := d.isLt
    let k : Fin (2 * s) :=
      ⟨if d.val ≤ s then d.val - 1 else d.val + 2 * s - n, by split <;> omega⟩
    have hk : offset k = d := by
      apply Fin.ext
      change (if k.val < s then k.val + 1 else n + k.val - 2 * s) = d.val
      by_cases hds : d.val ≤ s
      · have hklt : k.val < s := by
          simp only [k, ite_eq_left hds]
          omega
        rw [ite_eq_left hklt]
        simp only [k, ite_eq_left hds]
        omega
      · have hkge : ¬ k.val < s := by
          simp only [k, ite_eq_right hds]
          omega
        rw [ite_eq_right hkge]
        simp only [k, ite_eq_right hds]
        omega
    refine ⟨k, Subtype.ext ?_⟩
    change offset k + x = y.val
    rw [hk]
    exact sub_add_cancel y.val x

private theorem degree_metricPower {n s : ℕ} (h : 2 * s < n) (x : Fin n) :
    (metricPower n s).degree x = 2 * s := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_fin (2 * s)]
  exact (Fintype.card_congr (neighborEquiv h x)).symm

/-- The number of edges with one endpoint in `U` and the other outside it. -/
private noncomputable def cutEdgeCount (n s : ℕ) (U : Finset (Fin n)) : ℕ :=
  ((metricPower n s).between (U : Set (Fin n)) (↑(Uᶜ) : Set (Fin n))).edgeFinset.card

private theorem cutEdgeCount_compl (n s : ℕ) (U : Finset (Fin n)) :
    cutEdgeCount n s Uᶜ = cutEdgeCount n s U := by
  unfold cutEdgeCount
  apply congrArg Finset.card
  apply SimpleGraph.edgeFinset_inj.mpr
  simpa only [compl_compl] using
    (SimpleGraph.between_comm (G := metricPower n s)
      (s := (↑(Uᶜ) : Set (Fin n))) (t := (U : Set (Fin n))))

private theorem degree_split (n s : ℕ) (U : Finset (Fin n)) (x : (U : Set (Fin n))) :
    (metricPower n s).degree x.val =
      ((metricPower n s).induce (U : Set (Fin n))).degree x +
        ((metricPower n s).between (U : Set (Fin n)) (↑(Uᶜ) : Set (Fin n))).degree x.val := by
  let G := metricPower n s
  let B := G.between (U : Set (Fin n)) (↑(Uᶜ) : Set (Fin n))
  have hInside : (G.induce (U : Set (Fin n))).degree x =
      ((G.neighborFinset x.val).filter (fun y => y ∈ U)).card := by
    have hCard := congrArg Finset.card
      (SimpleGraph.map_neighborFinset_induce (G := G) (s := (U : Set (Fin n))) x)
    simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
      Finset.toFinset_coe] at hCard
    rw [Finset.filter_mem_eq_inter]
    refine Eq.trans ?_ hCard
    simp only [← SimpleGraph.card_neighborSet_eq_degree]
    exact congrArg (@Fintype.card ((G.induce (U : Set (Fin n))).neighborSet x))
      (Subsingleton.elim _ _)
  have hOutside : B.neighborFinset x.val =
      (G.neighborFinset x.val).filter (fun y => y ∉ U) := by
    have hx : x.val ∈ U := x.property
    ext y
    simp only [B, SimpleGraph.mem_neighborFinset, SimpleGraph.between_adj, Finset.mem_filter,
      Finset.mem_coe, Finset.mem_compl, hx, not_true_eq_false, true_and, false_and, or_false]
  change G.degree x.val = (G.induce (U : Set (Fin n))).degree x + B.degree x.val
  rw [hInside, ← B.card_neighborFinset_eq_degree x.val, hOutside,
    Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree x.val]

private theorem card_finset_subtype {n : ℕ} (U : Finset (Fin n)) :
    Fintype.card (U : Set (Fin n)) = U.card :=
  Fintype.card_of_finset' (p := (U : Set (Fin n))) U (fun _ => Iff.rfl)

private theorem twice_mul_card_eq_edgeCount_add_cutEdgeCount {n s : ℕ} (h : 2 * s < n)
    (U : Finset (Fin n)) :
    2 * (s * U.card) = 2 * edgeCount n s U + cutEdgeCount n s U := by
  let G := metricPower n s
  let I := G.induce (U : Set (Fin n))
  let B := G.between (U : Set (Fin n)) (↑(Uᶜ) : Set (Fin n))
  have hDisjoint : Disjoint (U : Set (Fin n)) (↑(Uᶜ) : Set (Fin n)) := by
    rw [Finset.coe_compl]
    exact disjoint_compl_right
  have hB : B.IsBipartiteWith (U : Set (Fin n)) (↑(Uᶜ) : Set (Fin n)) :=
    SimpleGraph.between_isBipartiteWith hDisjoint
  have hCut : (∑ x : (U : Set (Fin n)), B.degree x.val) = cutEdgeCount n s U := by
    calc
      _ = ∑ x ∈ U, B.degree x :=
        (Finset.sum_subtype U (fun _ => Iff.rfl) (fun x => B.degree x)).symm
      _ = _ := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges (s := U) (t := Uᶜ) hB
  calc
    2 * (s * U.card) = (2 * s) * U.card := (Nat.mul_assoc 2 s U.card).symm
    _ = U.card * (2 * s) := Nat.mul_comm _ _
    _ = ∑ x : (U : Set (Fin n)), G.degree x.val := by
      symm
      simpa only [Finset.card_univ, card_finset_subtype] using
        (Finset.sum_const_nat (s := Finset.univ) (f := fun x : (U : Set (Fin n)) =>
          G.degree x.val) (fun x _ => degree_metricPower h x.val))
    _ = ∑ x : (U : Set (Fin n)), (I.degree x + B.degree x.val) :=
      Finset.sum_congr rfl fun x _ => degree_split n s U x
    _ = 2 * edgeCount n s U + cutEdgeCount n s U := by
      change _ = 2 * I.edgeFinset.card + cutEdgeCount n s U
      rw [Finset.sum_add_distrib, I.sum_degrees_eq_twice_card_edges, hCut]

private theorem edgeCount_le_mul_card {n s : ℕ} (h : 2 * s < n) (U : Finset (Fin n)) :
    edgeCount n s U ≤ s * U.card := by
  have hCount := twice_mul_card_eq_edgeCount_add_cutEdgeCount h U
  omega

private theorem twice_deficit_eq_cutEdgeCount {n s : ℕ} (h : 2 * s < n) (U : Finset (Fin n)) :
    2 * (s * U.card - edgeCount n s U) = cutEdgeCount n s U := by
  have hCount := twice_mul_card_eq_edgeCount_add_cutEdgeCount h U
  omega

theorem deficit_compl {n s : ℕ} (h : 2 * s < n) (U : Finset (Fin n)) :
    s * U.card - edgeCount n s U = s * Uᶜ.card - edgeCount n s Uᶜ := by
  have hU := twice_deficit_eq_cutEdgeCount h U
  have hCompl := twice_deficit_eq_cutEdgeCount h Uᶜ
  rw [cutEdgeCount_compl] at hCompl
  omega

theorem edgeCount_le_choose_two (n s : ℕ) (U : Finset (Fin n)) :
    edgeCount n s U ≤ U.card.choose 2 := by
  unfold edgeCount
  simpa only [card_finset_subtype] using
    (SimpleGraph.card_edgeFinset_le_card_choose_two
      (G := (metricPower n s).induce (U : Set (Fin n))))

theorem edgeCount_eq_choose_two_iff (n s : ℕ) (U : Finset (Fin n)) :
    edgeCount n s U = U.card.choose 2 ↔ (metricPower n s).IsClique (U : Set (Fin n)) := by
  have hTop : (⊤ : SimpleGraph (U : Set (Fin n))).edgeFinset.card = U.card.choose 2 := by
    simpa only [card_finset_subtype] using
      (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := (U : Set (Fin n))))
  rw [← hTop, ← SimpleGraph.induce_eq_top]
  unfold edgeCount
  constructor
  · intro h
    exact SimpleGraph.edgeFinset_inj.mp
      (Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) h.ge)
  · intro h
    exact congrArg Finset.card (SimpleGraph.edgeFinset_inj.mpr h)

/-- A cyclic interval is an initial segment in coordinates based at some vertex.
The empty set is included even on `Fin 0`. -/
def IsCyclicInterval {n : ℕ} (U : Finset (Fin n)) : Prop :=
  U = ∅ ∨ ∃ a : Fin n, ∀ x : Fin n, x ∈ U ↔ (x - a).val < U.card

/-- On a positive cycle this is the forward-translate definition of a cyclic interval. -/
private theorem isCyclicInterval_iff_exists_add {n : ℕ} [NeZero n] (U : Finset (Fin n)) :
    IsCyclicInterval U ↔ ∃ a : Fin n, ∀ i : Fin n, a + i ∈ U ↔ i.val < U.card := by
  constructor
  · rintro (rfl | ⟨a, ha⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨a, fun i => by rw [ha (a + i), add_sub_cancel_left]⟩
  · rintro ⟨a, ha⟩
    refine Or.inr ⟨a, fun x => ?_⟩
    simpa only [add_comm a (x - a), sub_add_cancel] using ha (x - a)

private theorem val_sub_eq_ite {n : ℕ} (x y : Fin n) :
    (x - y).val = if y.val ≤ x.val then x.val - y.val else n + x.val - y.val := by
  by_cases h : y.val ≤ x.val
  · rw [ite_eq_left h]
    exact Fin.sub_val_of_le (show y ≤ x from h)
  · rw [ite_eq_right h]
    exact Fin.coe_sub_iff_lt.mpr (show x < y from Nat.lt_of_not_ge h)

private theorem mem_oddBaseInterval {n : ℕ} [NeZero n] (a x : Fin n) (k : ℕ) :
    x ∈ oddBaseInterval a k ↔ (a - x).val < k := by
  unfold oddBaseInterval
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    have hoffset : a - x = Fin.ofNat n i.val := by rw [← hi, sub_sub_cancel]
    rw [hoffset, Fin.val_ofNat]
    exact (Nat.mod_le i.val n).trans_lt i.isLt
  · intro hx
    refine Finset.mem_image.mpr ⟨⟨(a - x).val, hx⟩, Finset.mem_univ _, ?_⟩
    change a - Fin.ofNat n (a - x).val = x
    rw [Fin.ofNat_val_eq_self, sub_sub_cancel]

/-- The forward starting point and the backward ending point describe the same intervals. -/
private theorem isCyclicInterval_iff_exists_oddBaseInterval {n : ℕ} [NeZero n] (U : Finset (Fin n)) :
    IsCyclicInterval U ↔ ∃ a : Fin n, U = oddBaseInterval a U.card := by
  by_cases hzero : U.card = 0
  · have hempty := Finset.card_eq_zero.mp hzero
    have hinterval : U = oddBaseInterval (0 : Fin n) U.card := by
      ext x
      simp [mem_oddBaseInterval, hempty]
    exact ⟨fun _ => ⟨0, hinterval⟩, fun _ => Or.inl hempty⟩
  have hcard := card_finset_fin_le U
  let endpoint : Fin n := ⟨U.card - 1, by omega⟩
  have hend : endpoint.val = U.card - 1 := rfl
  have hreflect (i : Fin n) : (endpoint - i).val < U.card ↔ i.val < U.card := by
    rw [val_sub_eq_ite, hend]
    have hi := i.isLt
    split <;> omega
  have htranslate (a i : Fin n) :
      a + i ∈ oddBaseInterval (a + endpoint) U.card ↔ i.val < U.card := by
    rw [mem_oddBaseInterval, add_sub_add_left_eq_sub]
    exact hreflect i
  rw [isCyclicInterval_iff_exists_add]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a + endpoint, Finset.ext fun x => ?_⟩
    simpa only [add_comm a (x - a), sub_add_cancel] using
      (ha (x - a)).trans (htranslate a (x - a)).symm
  · rintro ⟨b, hb⟩
    refine ⟨b - endpoint, fun i => ?_⟩
    have hi := htranslate (b - endpoint) i
    rw [sub_add_cancel] at hi
    simpa only [← hb] using hi

private def BetweenClosed {n : ℕ} (color : Fin n → Prop) : Prop :=
  ∀ ⦃x y z : Fin n⦄, x < y → y < z → color x → color z → color y

private theorem betweenClosed_or_compl_of_no_alternating {n : ℕ} (U : Finset (Fin n))
    (h : ¬ Nonempty (AlternatingQuadruple (fun x => x ∈ U))) :
    BetweenClosed (fun x => x ∈ U) ∨ BetweenClosed (fun x => x ∉ U) := by
  classical
  by_cases hU : U.Nonempty
  · let lo := U.min' hU
    let hi := U.max' hU
    have hlo : lo ∈ U := U.min'_mem hU
    have hhi : hi ∈ U := U.max'_mem hU
    by_cases hgap : ∃ y : Fin n, lo < y ∧ y < hi ∧ y ∉ U
    · obtain ⟨gap, hlo_gap, hgap_hi, hgapU⟩ := hgap
      -- A point outside `U` before `lo` would extend `lo, gap, hi` to an alternating quadruple.
      have hlo_lt (x : Fin n) (hx : x ∉ U) : lo < x := by
        rcases lt_or_ge lo x with hlt | hle
        · exact hlt
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact (h ⟨⟨x, lo, gap, hi, hlt, hlo_gap, hgap_hi,
            Or.inr ⟨hx, hlo, hgapU, hhi⟩⟩⟩).elim
        · exact (hx (heq.symm ▸ hlo)).elim
      right
      intro x y z hxy hyz hx hz hy
      exact h ⟨⟨lo, x, y, z, hlo_lt x hx, hxy, hyz, Or.inl ⟨hlo, hx, hy, hz⟩⟩⟩
    · left
      intro x y z hxy hyz hx hz
      by_contra hy
      exact hgap ⟨y, (U.min'_le x hx).trans_lt hxy, hyz.trans_le (U.le_max' z hz), hy⟩
  · left
    intro x y z hxy hyz hx hz
    exact (hU ⟨x, hx⟩).elim

private theorem isCyclicInterval_of_betweenClosed {n : ℕ} (U : Finset (Fin n))
    (h : BetweenClosed (fun x => x ∈ U)) : IsCyclicInterval U := by
  classical
  by_cases hU : U.Nonempty
  · let lo := U.min' hU
    let hi := U.max' hU
    have hlo : lo ∈ U := U.min'_mem hU
    have hhi : hi ∈ U := U.max'_mem hU
    have hspan (x : Fin n) : x ∈ U ↔ lo ≤ x ∧ x ≤ hi := by
      refine ⟨fun hx => ⟨U.min'_le x hx, U.le_max' x hx⟩, ?_⟩
      rintro ⟨hl, hr⟩
      rcases lt_or_eq_of_le hl with hl | hl
      · rcases lt_or_eq_of_le hr with hr | hr
        · exact h hl hr hlo hhi
        · exact hr.symm ▸ hhi
      · exact hl ▸ hlo
    have hset : U = Finset.Icc lo hi := Finset.ext fun x => (hspan x).trans Finset.mem_Icc.symm
    have hcard : U.card = hi.val + 1 - lo.val := by rw [hset, Fin.card_Icc]
    refine Or.inr ⟨lo, fun x => ?_⟩
    rw [hspan x, hcard, val_sub_eq_ite]
    change (lo.val ≤ x.val ∧ x.val ≤ hi.val) ↔ _
    have hx := x.isLt
    have hhi_lt := hi.isLt
    split <;> omega
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hU)

private theorem isCyclicInterval_of_compl {n : ℕ} (U : Finset (Fin n))
    (h : IsCyclicInterval Uᶜ) : IsCyclicInterval U := by
  classical
  have hsum : U.card + Uᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rcases h with hempty | ⟨a, ha⟩
  · by_cases hU : U.Nonempty
    · obtain ⟨a, _⟩ := hU
      have hfull (x : Fin n) : x ∈ U := by
        apply Finset.notMem_compl.mp
        simp [hempty]
      have hcard : U.card = n := by simpa only [hempty, Finset.card_empty, Nat.add_zero] using hsum
      refine Or.inr ⟨a, fun x => ⟨fun _ => ?_, fun _ => hfull x⟩⟩
      rw [hcard]
      exact (x - a).isLt
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hU)
  · by_cases hfull : Uᶜ.card = n
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
    have hlt : Uᶜ.card < n := by omega
    let : NeZero n := ⟨Nat.ne_of_gt a.pos⟩
    let shift : Fin n := ⟨Uᶜ.card, hlt⟩
    refine Or.inr ⟨a + shift, fun x => ?_⟩
    have hout : x ∈ U ↔ ¬ (x - a).val < Uᶜ.card :=
      Finset.notMem_compl.symm.trans (not_congr (ha x))
    rw [hout, sub_add_eq_sub_sub x a shift, val_sub_eq_ite (x - a) shift]
    change (¬ (x - a).val < Uᶜ.card) ↔
      (if Uᶜ.card ≤ (x - a).val then (x - a).val - Uᶜ.card
       else n + (x - a).val - Uᶜ.card) < U.card
    have hx := (x - a).isLt
    split <;> omega

private theorem betweenClosed_or_compl_of_isCyclicInterval {n : ℕ} (U : Finset (Fin n))
    (h : IsCyclicInterval U) :
    BetweenClosed (fun x => x ∈ U) ∨ BetweenClosed (fun x => x ∉ U) := by
  rcases h with rfl | ⟨a, ha⟩
  · left
    intro x y z hxy hyz hx hz
    simp at hx
  · by_cases hnowrap : a.val + U.card ≤ n
    · have hmem (x : Fin n) : x ∈ U ↔ a.val ≤ x.val ∧ x.val - a.val < U.card := by
        rw [ha x, val_sub_eq_ite]
        have hx := x.isLt
        split <;> omega
      left
      intro x y z hxy hyz hx hz
      rw [hmem] at hx hz ⊢
      have hxy' : x.val < y.val := hxy
      have hyz' : y.val < z.val := hyz
      omega
    · have hout (x : Fin n) : x ∉ U ↔ x.val < a.val ∧ U.card ≤ n + x.val - a.val := by
        rw [ha x, val_sub_eq_ite]
        have hx := x.isLt
        split <;> omega
      right
      intro x y z hxy hyz hx hz
      rw [hout] at hx hz ⊢
      have hxy' : x.val < y.val := hxy
      have hyz' : y.val < z.val := hyz
      omega

/-- A subset of the cycle is noninterval exactly when its membership admits an alternating
quadruple in the linear order on `Fin n`. -/
private theorem nonempty_alternatingQuadruple_iff_not_isCyclicInterval {n : ℕ} (U : Finset (Fin n)) :
    Nonempty (AlternatingQuadruple (fun x => x ∈ U)) ↔ ¬ IsCyclicInterval U := by
  classical
  constructor
  · rintro ⟨q⟩ hinterval
    rcases betweenClosed_or_compl_of_isCyclicInterval U hinterval with h | h
    · rcases q.colors with ⟨ha, hb, hc, _⟩ | ⟨_, hb, hc, hd⟩
      · exact hb (h q.ab q.bc ha hc)
      · exact hc (h q.bc q.cd hb hd)
    · rcases q.colors with ⟨_, hb, hc, hd⟩ | ⟨ha, hb, hc, _⟩
      · exact h q.bc q.cd hb hd hc
      · exact h q.ab q.bc ha hc hb
  · intro hinterval
    by_contra hquad
    apply hinterval
    rcases betweenClosed_or_compl_of_no_alternating U hquad with h | h
    · exact isCyclicInterval_of_betweenClosed U h
    · apply isCyclicInterval_of_compl U
      apply isCyclicInterval_of_betweenClosed Uᶜ
      intro x y z hxy hyz hx hz
      exact Finset.mem_compl.mpr
        (h hxy hyz (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hz))

private def alternatingCompl {n : ℕ} {U : Finset (Fin n)}
    (q : AlternatingQuadruple (fun x => x ∈ U)) :
    AlternatingQuadruple (fun x => x ∈ Uᶜ) where
  a := q.a
  b := q.b
  c := q.c
  d := q.d
  ab := q.ab
  bc := q.bc
  cd := q.cd
  colors := by
    classical
    simpa only [Finset.mem_compl, not_not] using q.colors.symm

private theorem exists_vertex_outside_alternating {n : ℕ} {U : Finset (Fin n)}
    (q : AlternatingQuadruple (fun x => x ∈ U)) (hU : 2 < U.card) :
    ∃ v ∈ U, v ≠ q.a ∧ v ≠ q.b ∧ v ≠ q.c ∧ v ≠ q.d := by
  rcases q.colors with ⟨_, hb, _, hd⟩ | ⟨ha, _, hc, _⟩
  · have hpair : ({q.a, q.c} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    obtain ⟨v, hv, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (hpair.trans_lt hU)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
    exact ⟨v, hv, hout.1, fun h => hb (h ▸ hv), hout.2, fun h => hd (h ▸ hv)⟩
  · have hpair : ({q.b, q.d} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    obtain ⟨v, hv, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (hpair.trans_lt hU)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
    exact ⟨v, hv, fun h => ha (h ▸ hv), hout.1, fun h => hc (h ▸ hv), hout.2⟩

private theorem card_of_compressed_color {m n : ℕ}
    {R U : Finset (Fin n)} (hR : R.card = m) {V : Finset (Fin m)}
    (hV : ∀ i, i ∈ V ↔ sortedEmbedding R hR i ∈ U) :
    V.card = (U ∩ R).card := by
  refine Finset.card_bij (fun i _ => sortedEmbedding R hR i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_inter.mpr ⟨(hV i).mp hi, R.orderEmbOfFin_mem hR i⟩
  · intro i _ j _ hij
    exact (sortedEmbedding R hR).injective hij
  · intro x hx
    obtain ⟨hxU, hxR⟩ := Finset.mem_inter.mp hx
    refine ⟨compressedIndex R hR x hxR, (hV _).mpr ?_, sortedEmbedding_compressedIndex R hR x hxR⟩
    simpa only [sortedEmbedding_compressedIndex] using hxU

private theorem edgeCount_le_of_compressed_color {m n s : ℕ}
    {R U : Finset (Fin n)} (hR : R.card = m) (hUR : U ⊆ R) {V : Finset (Fin m)}
    (hV : ∀ i, i ∈ V ↔ sortedEmbedding R hR i ∈ U) :
    edgeCount n s U ≤ edgeCount m s V := by
  let f : ↥(U : Set (Fin n)) → ↥(V : Set (Fin m)) := fun x =>
    ⟨compressedIndex R hR x.val (hUR x.property), (hV _).mpr (by
      rw [sortedEmbedding_compressedIndex]
      exact x.property)⟩
  have hround (x : (U : Set (Fin n))) : sortedEmbedding R hR (f x).val = x.val :=
    sortedEmbedding_compressedIndex R hR x.val (hUR x.property)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    simpa only [hround] using
      congrArg (fun z : (V : Set (Fin m)) => sortedEmbedding R hR z.val) hxy
  let copy : SimpleGraph.Copy ((metricPower n s).induce (U : Set (Fin n)))
      ((metricPower m s).induce (V : Set (Fin m))) :=
    { toHom :=
        { toFun := f
          map_rel' := by
            intro x y hxy
            change x.val ≠ y.val ∧ cycleMetric _ x.val y.val ≤ s at hxy
            change (f x).val ≠ (f y).val ∧ cycleMetric _ (f x).val (f y).val ≤ s
            refine ⟨fun h => hxy.1 (congrArg Subtype.val (hinj (Subtype.ext h))), ?_⟩
            exact (cyclicDistance_compressedIndex_le R hR
              (hUR x.property) (hUR y.property)).trans hxy.2 }
      injective' := hinj }
  exact edgeCount_le_of_copy copy

/-- Delete a surplus vertex while preserving the two size bounds and an alternating
quadruple. The deficit of the pulled-back coloring is at most the original deficit. -/
private theorem exists_delete_vertex {n s : ℕ} (hs : 0 < s) (hn : 2 * s + 3 < n)
    (U : Finset (Fin n)) (hU : s + 1 ≤ U.card) (hUc : s + 1 ≤ Uᶜ.card)
    (q : AlternatingQuadruple (fun x => x ∈ U)) :
    ∃ v : Fin n, ∃ e : Fin (n - 1) ↪o Fin n, ∃ V : Finset (Fin (n - 1)),
      Set.range e = {x | x ≠ v} ∧ (∀ i, i ∈ V ↔ e i ∈ U) ∧
      s + 1 ≤ V.card ∧ s + 1 ≤ Vᶜ.card ∧
      Nonempty (AlternatingQuadruple (fun i => i ∈ V)) ∧
      s * V.card - edgeCount (n - 1) s V ≤ s * U.card - edgeCount n s U := by
  classical
  have hsum : U.card + Uᶜ.card = n := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl U
  obtain ⟨v, ha, hb, hc, hd, hsurplus⟩ :
      ∃ v : Fin n, v ≠ q.a ∧ v ≠ q.b ∧ v ≠ q.c ∧ v ≠ q.d ∧
        ((v ∈ U ∧ s + 2 ≤ U.card) ∨ (v ∉ U ∧ s + 2 ≤ Uᶜ.card)) := by
    by_cases hlarge : s + 2 ≤ U.card
    · obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
        exists_vertex_outside_alternating q (by omega)
      exact ⟨v, ha, hb, hc, hd, Or.inl ⟨hv, hlarge⟩⟩
    · have hlargeC : s + 2 ≤ Uᶜ.card := by omega
      obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
        exists_vertex_outside_alternating (alternatingCompl q) (by omega)
      exact ⟨v, ha, hb, hc, hd, Or.inr ⟨Finset.mem_compl.mp hv, hlargeC⟩⟩
  let R : Finset (Fin n) := Finset.univ.erase v
  have hR : R.card = n - 1 := by
    simp only [R, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  have hretained {x : Fin n} : x ≠ v → x ∈ R :=
    fun hx => Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  let e : Fin (n - 1) ↪o Fin n := sortedEmbedding R hR
  have hrange : Set.range e = {x | x ≠ v} := by
    ext x
    change (∃ i, e i = x) ↔ x ≠ v
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.ne_of_mem_erase (R.orderEmbOfFin_mem hR i)
    · intro hx
      exact ⟨compressedIndex R hR x (hretained hx),
        sortedEmbedding_compressedIndex R hR x (hretained hx)⟩
  let V : Finset (Fin (n - 1)) := Finset.univ.filter (fun i => e i ∈ U)
  have hV (i : Fin (n - 1)) : i ∈ V ↔ e i ∈ U := by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
  have hVc (i : Fin (n - 1)) : i ∈ Vᶜ ↔ e i ∈ Uᶜ := by
    simp only [Finset.mem_compl, hV]
  have hcardV : V.card = (U.erase v).card := by
    simpa only [R, Finset.inter_erase, Finset.inter_univ] using
      card_of_compressed_color hR hV
  have hcardVc : Vᶜ.card = (Uᶜ.erase v).card := by
    simpa only [R, Finset.inter_erase, Finset.inter_univ] using
      card_of_compressed_color hR hVc
  have hquad : Nonempty (AlternatingQuadruple (fun i => i ∈ V)) := by
    have hcolor : (fun i : Fin (n - 1) => i ∈ V) = (fun i => e i ∈ U) :=
      funext (fun i => propext (hV i))
    rw [hcolor]
    exact ⟨q.compress R hR (hretained ha.symm) (hretained hb.symm)
      (hretained hc.symm) (hretained hd.symm)⟩
  have hkeep (W : Finset (Fin n)) (hv : v ∉ W) : W ⊆ R := by
    intro x hx
    exact hretained (fun h => hv (h ▸ hx))
  refine ⟨v, e, V, hrange, hV, ?_⟩
  rcases hsurplus with ⟨hv, hlarge⟩ | ⟨hv, hlarge⟩
  · have hvc : v ∉ Uᶜ := fun h => Finset.mem_compl.mp h hv
    have hedge : edgeCount n s Uᶜ ≤ edgeCount (n - 1) s Vᶜ :=
      edgeCount_le_of_compressed_color hR (hkeep Uᶜ hvc) hVc
    rw [Finset.card_erase_of_mem hv] at hcardV
    rw [Finset.erase_eq_of_notMem hvc] at hcardVc
    refine ⟨by omega, by omega, hquad, ?_⟩
    have hn' : 2 * s < n - 1 := by omega
    have hn'' : 2 * s < n := by omega
    rw [deficit_compl hn' V, deficit_compl hn'' U, hcardVc]
    exact Nat.sub_le_sub_left hedge _
  · have hvc : v ∈ Uᶜ := Finset.mem_compl.mpr hv
    have hedge : edgeCount n s U ≤ edgeCount (n - 1) s V :=
      edgeCount_le_of_compressed_color hR (hkeep U hv) hV
    rw [Finset.erase_eq_of_notMem hv] at hcardV
    rw [Finset.card_erase_of_mem hvc] at hcardVc
    refine ⟨by omega, by omega, hquad, ?_⟩
    rw [hcardV]
    exact Nat.sub_le_sub_left hedge _

private theorem oddBase_strict_deficit_of_card {s : ℕ}
    (U : Finset (Fin (2 * s + 3))) (hU : U.card = s + 1)
    (hAlt : Nonempty (AlternatingQuadruple (fun x => x ∈ U))) :
    (s + 1).choose 2 < s * U.card - edgeCount (2 * s + 3) s U := by
  have hnotClique : ¬ (metricPower (2 * s + 3) s).IsClique (U : Set (Fin (2 * s + 3))) := by
    intro hclique
    have hshift : ∀ x ∈ U, x + oddBaseHalfStep s ∉ U := by
      intro x hx hy
      have hne : x ≠ x + oddBaseHalfStep s := by
        intro heq
        have hd := oddBaseCycleDist_add_halfStep s x
        rw [← heq] at hd
        simp only [cycleMetric, Nat.dist_self, zero_min, Nat.zero_ne_add_one] at hd
      have hadj : (metricPower (2 * s + 3) s).Adj x (x + oddBaseHalfStep s) :=
        hclique (show x ∈ (U : Set (Fin (2 * s + 3))) from hx)
          (show x + oddBaseHalfStep s ∈ (U : Set (Fin (2 * s + 3))) from hy) hne
      change x ≠ x + oddBaseHalfStep s ∧ cycleMetric _ x (x + oddBaseHalfStep s) ≤ s at hadj
      have hd := hadj.2
      rw [oddBaseCycleDist_add_halfStep] at hd
      omega
    obtain ⟨w, _, _, hinterval⟩ := oddBase_structure U hU hshift
    apply (nonempty_alternatingQuadruple_iff_not_isCyclicInterval U).mp hAlt
    apply (isCyclicInterval_iff_exists_oddBaseInterval U).mpr
    exact ⟨w + oddBaseHalfStep s, by simpa only [hU] using hinterval⟩
  have hlt : edgeCount (2 * s + 3) s U < (s + 1).choose 2 := by
    have hle := edgeCount_le_choose_two (2 * s + 3) s U
    rw [hU] at hle
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hnotClique
    apply (edgeCount_eq_choose_two_iff (2 * s + 3) s U).mp
    rwa [hU]
  have htwice : s * (s + 1) = 2 * (s + 1).choose 2 :=
    calc
      s * (s + 1) = (s + 1) * s := Nat.mul_comm _ _
      _ = (s + 1) * s.choose 1 := by rw [Nat.choose_one_right]
      _ = (s + 1).choose 2 * 2 := Nat.add_one_mul_choose_eq s 1
      _ = 2 * (s + 1).choose 2 := Nat.mul_comm _ _
  rw [hU, htwice]
  omega

/-- A noninterval coloring with both colors at least \(s+1\) has strictly larger deficit
than the interval value. -/
private theorem strict_deficit_of_alternating {s n : ℕ} (hs : 0 < s) (hn : 2 * s + 3 ≤ n)
    (U : Finset (Fin n)) (hU : s + 1 ≤ U.card) (hUc : s + 1 ≤ Uᶜ.card)
    (hAlt : Nonempty (AlternatingQuadruple (fun x => x ∈ U))) :
    (s + 1).choose 2 < s * U.card - edgeCount n s U := by
  revert hn U hU hUc hAlt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn U hU hUc hAlt
    obtain ⟨q⟩ := hAlt
    by_cases heq : n = 2 * s + 3
    · subst n
      by_cases hsmall : U.card = s + 1
      · exact oddBase_strict_deficit_of_card U hsmall ⟨q⟩
      · have hsum : U.card + Uᶜ.card = 2 * s + 3 := by
          simpa only [Fintype.card_fin] using Finset.card_add_card_compl U
        have hsmallC : Uᶜ.card = s + 1 := by omega
        rw [deficit_compl (show 2 * s < 2 * s + 3 by omega) U]
        exact oddBase_strict_deficit_of_card Uᶜ hsmallC ⟨alternatingCompl q⟩
    · have hn' : 2 * s + 3 < n := lt_of_le_of_ne hn (Ne.symm heq)
      obtain ⟨_, _, V, _, _, hV, hVc, hAltV, hdeficit⟩ :=
        exists_delete_vertex hs hn' U hU hUc q
      exact (ih (n - 1) (by omega) (by omega) V hV hVc hAltV).trans_le hdeficit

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

/-- Every allowable size has a cyclic interval, including size zero on the empty cycle. -/
private theorem exists_isCyclicInterval_card {n k : ℕ} (hk : k ≤ n) :
    ∃ U : Finset (Fin n), U.card = k ∧ IsCyclicInterval U := by
  by_cases hzero : k = 0
  · subst k
    exact ⟨∅, rfl, Or.inl rfl⟩
  let : NeZero n := ⟨by omega⟩
  let U := oddBaseInterval (0 : Fin n) k
  have hcard : U.card = k := by
    unfold U oddBaseInterval
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    have hval := congrArg Fin.val (sub_right_injective h)
    rw [Fin.val_ofNat, Fin.val_ofNat,
      Nat.mod_eq_of_lt (i.isLt.trans_le hk), Nat.mod_eq_of_lt (j.isLt.trans_le hk)] at hval
    exact Fin.ext hval
  exact ⟨U, hcard, (isCyclicInterval_iff_exists_oddBaseInterval U).2
    ⟨0, by rw [hcard]⟩⟩

/-- A noninterval in the interior range loses at least one edge from the interval count. -/
theorem edgeCount_le_interval_bound_sub_one {n s : ℕ} (hs : 0 < s) (hn : 2 * s + 3 ≤ n)
    (U : Finset (Fin n)) (hU : s + 1 ≤ U.card) (hUc : s + 1 ≤ Uᶜ.card)
    (hinterval : ¬ IsCyclicInterval U) :
    edgeCount n s U ≤ s * U.card - (s + 1).choose 2 - 1 := by
  have hAlt := (nonempty_alternatingQuadruple_iff_not_isCyclicInterval U).2 hinterval
  have hstrict := strict_deficit_of_alternating hs hn U hU hUc hAlt
  omega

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
  · have hAlt := (nonempty_alternatingQuadruple_iff_not_isCyclicInterval U).2 hinterval
    have hdeficit := strict_deficit_of_alternating hs hn U hk hUc hAlt
    have hlt : edgeCount n s U < s * U.card - (s + 1).choose 2 := by omega
    exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim, fun h => (hinterval h).elim⟩⟩

-- The registered law retains `hs` and `hn` in its signature.
set_option linter.unusedVariables false in
theorem exists_interior_edgeCount_eq {n s k : ℕ} (hs : 0 < s) (hn : 2 * s + 3 ≤ n)
    (hk : s + 1 ≤ k) (hkc : s + 1 ≤ n - k) :
    ∃ U : Finset (Fin n), U.card = k ∧ edgeCount n s U = s * k - (s + 1).choose 2 := by
  clear hs hn
  obtain ⟨U, hU, hinterval⟩ := exists_isCyclicInterval_card (show k ≤ n by omega)
  subst k
  exact ⟨U, rfl, edgeCount_of_isCyclicInterval hinterval hk (by omega)⟩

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
    obtain ⟨V, hV, heq⟩ := exists_interior_edgeCount_eq hs hn hU hkc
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
      exists_interior_edgeCount_eq hs hni (by omega) (by omega)⟩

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

-- Vasilev's six-vertex example is a noninterval antipodal transversal.
example : IsEdgeMaximizer 2 ({1, 3, 5} : Finset (Fin 6)) ∧
    ¬ IsCyclicInterval ({1, 3, 5} : Finset (Fin 6)) := by
  constructor
  · apply (isEdgeMaximizer_iff_antipodal_transversal (s := 2) _ (by decide)).2
    decide
  · unfold IsCyclicInterval
    decide

-- At the first interior order, the noninterval pair has exactly the one-edge loss.
example : edgeCount 5 1 ({0, 2} : Finset (Fin 5)) = 0 := by
  let U : Finset (Fin 5) := {0, 2}
  have hUc : 2 ≤ Uᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    decide
  have hinterval : ¬ IsCyclicInterval U := by
    unfold IsCyclicInterval
    decide
  have h := edgeCount_le_interval_bound_sub_one (n := 5) (s := 1)
    (by decide) (by decide) U (by decide) hUc hinterval
  change edgeCount 5 1 U ≤ 0 at h
  exact Nat.eq_zero_of_le_zero h

-- The fifth power crosses from the antipodal order to the two odd-base sizes.
example : maxEdgeCount 12 5 6 = 15 ∧ maxEdgeCount 13 5 6 = 15 ∧
    maxEdgeCount 13 5 7 = 20 := by
  decide

end CyclePowerClassification
