/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CyclePowerReduction
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Bipartite, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique]
   utility: none
   digest: Proves the strict edge gap for nonintervals by compressing to the odd base cycle. -/

import D5.S3.Combinatorics.Graph.WellCoveredPowerCliqueProduct
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.MinMax

/-!
# Compression and the strict edge gap in cycle powers

Deleting a surplus vertex preserves an alternating quadruple and cannot increase
the deficit. At order `2 * s + 3` the smaller color of size `s + 1` would have to
be a cyclic interval to attain the clique bound. This gives the strict bound
for nonintervals in Vasilev's cycle-power maximizer problem.
-/

set_option autoImplicit false

namespace CyclePowerClassification

open SimpleGraph
open WellCoveredPowerCliqueProduct (cycleMetric metricPower)
open scoped BigOperators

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

private theorem edgeCount_lt_interval_bound {n s : ℕ} (hs : 0 < s) (hn : 2 * s + 3 ≤ n)
    (U : Finset (Fin n)) (hU : s + 1 ≤ U.card) (hUc : s + 1 ≤ Uᶜ.card)
    (hinterval : ¬ IsCyclicInterval U) :
    edgeCount n s U < s * U.card - (s + 1).choose 2 := by
  have hAlt := (nonempty_alternatingQuadruple_iff_not_isCyclicInterval U).2 hinterval
  have hstrict := strict_deficit_of_alternating hs hn U hU hUc hAlt
  omega

/-- A noninterval in the interior range loses at least one edge from the interval count. -/
theorem edgeCount_le_interval_bound_sub_one {n s : ℕ} (hs : 0 < s) (hn : 2 * s + 3 ≤ n)
    (U : Finset (Fin n)) (hU : s + 1 ≤ U.card) (hUc : s + 1 ≤ Uᶜ.card)
    (hinterval : ¬ IsCyclicInterval U) :
    edgeCount n s U ≤ s * U.card - (s + 1).choose 2 - 1 := by
  have hstrict := edgeCount_lt_interval_bound hs hn U hU hUc hinterval
  omega

end CyclePowerClassification
