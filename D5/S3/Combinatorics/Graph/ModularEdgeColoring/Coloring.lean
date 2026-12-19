/- GID: D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Degree counting bounds modular edge-coloring palettes for bipartite partitions. -/

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.Order.Floor.Div

/-! The bipartite specialization of Guo–Wu, arXiv:2608.10687v1, Lemma 3.1. -/

set_option autoImplicit false

open scoped BigOperators Sym2

namespace GuoWu

/-- The contribution of a color to the count of colors present at a vertex. -/
private def present (d : ℕ) : ℕ := if d = 0 then 0 else 1

private theorem present_le_one (d : ℕ) : present d ≤ 1 := by
  unfold present
  split <;> omega

private theorem count_le_palette {q : ℕ} (d : Fin q → ℕ) :
    (∑ c, present (d c)) ≤ q :=
  (Finset.sum_le_sum fun c _ => present_le_one (d c)).trans_eq (by simp)

private theorem degree_decomposition {k d : ℕ} (hk : 2 ≤ k)
    (hd : d = 0 ∨ d % k = 1 % k) : d = present d + k * (d / k) := by
  have hmod : d % k = present d := by
    rcases hd with rfl | hd
    · simp [present]
    · have hne : d ≠ 0 := by
        intro h
        simp [h, Nat.mod_eq_of_lt (show 1 < k by omega)] at hd
      simpa [present, hne, Nat.mod_eq_of_lt (show 1 < k by omega)] using hd
  rw [← hmod]
  exact (Nat.mod_add_div d k).symm

/-- At a vertex of degree `k * m` with fewer than `2*k` available colors,
exactly `k` colors appear, with a total of `m-1` extra blocks of size `k`. -/
private theorem row_counts {k q m : ℕ} (d : Fin q → ℕ)
    (hk : 2 ≤ k) (hq : q < 2 * k) (hm : 0 < m)
    (hdeg : ∑ c, d c = k * m)
    (hmod : ∀ c, d c = 0 ∨ d c % k = 1 % k) :
    (∑ c, present (d c)) = k ∧ (∑ c, d c / k) = m - 1 := by
  let r := ∑ c, present (d c)
  let b := ∑ c, d c / k
  have hb : r + k * b = k * m := by
    calc
      r + k * b = ∑ c, (present (d c) + k * (d c / k)) := by
        simp only [r, b, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ c, d c := Finset.sum_congr rfl fun c _ =>
        (degree_decomposition hk (hmod c)).symm
      _ = k * m := hdeg
  have hrle : r ≤ q := count_le_palette d
  have hrpos : 0 < r := by
    by_contra! hr
    have hd0 : ∀ c, d c = 0 := by
      intro c
      have hc : present (d c) ≤ r :=
        Finset.single_le_sum (fun (i : Fin q) _ => Nat.zero_le (present (d i)))
          (Finset.mem_univ c)
      by_contra h
      simp [present, h] at hc
      omega
    simp only [hd0, Finset.sum_const_zero] at hdeg
    exact (Nat.ne_of_gt (Nat.mul_pos (by omega) hm)) hdeg.symm
  have hb_lt : b < m := by
    by_contra! h
    have := Nat.mul_le_mul_left k h
    omega
  have hfact : r = k * (m - b) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hgap : m - b = 1 := by
    by_contra h
    have htwo : 2 ≤ m - b := by omega
    have hle := Nat.mul_le_mul_left k htwo
    rw [← hfact, Nat.mul_comm k 2] at hle
    omega
  exact ⟨by simpa [hgap] using hfact, by omega⟩

private theorem row_counts_of_double_or_single {k q : ℕ} (d : Fin q → ℕ)
    (heavy : Prop) [Decidable heavy] (hk : 2 ≤ k) (hq : q < 2 * k)
    (hdeg : ∑ c, d c = if heavy then 2 * k else k)
    (hmod : ∀ c, d c = 0 ∨ d c % k = 1 % k) :
    (∑ c, present (d c)) = k ∧ (∑ c, d c / k) = if heavy then 1 else 0 := by
  by_cases h : heavy
  · have hrow : ∑ c, d c = k * 2 := by simpa [h, Nat.mul_comm] using hdeg
    simpa [h] using row_counts d hk hq (m := 2) (by decide) hrow hmod
  · have hrow : ∑ c, d c = k * 1 := by simpa [h] using hdeg
    simpa [h] using row_counts d hk hq (m := 1) (by decide) hrow hmod

/-- The row sums and a column capacity of `2*k` suffice for the lower bound.
This form applies directly to the matrix of local color degrees on `X`. -/
private theorem palette_lower_bound_of_column_capacity {V : Type*} [DecidableEq V] {k t q : ℕ}
    (d : V → Fin q → ℕ) (X A : Finset V)
    (hk : 2 ≤ k) (ht : t < k) (hX : X.card = 2 * k - t)
    (hA : A.card = t) (hAX : A ⊆ X)
    (hdeg : ∀ v ∈ X, ∑ c, d v c = if v ∈ A then 2 * k else k)
    (hmod : ∀ v ∈ X, ∀ c, d v c = 0 ∨ d v c % k = 1 % k)
    (hcap : ∀ c, ∑ v ∈ X, d v c ≤ 2 * k) :
    k ≤ q ∧ t * (k - t) ≤ (2 * k - t) * (q - k) := by
  by_cases hq : q < 2 * k
  · have hrowsX (v : V) (hv : v ∈ X) :=
      row_counts_of_double_or_single (d v) (v ∈ A) hk hq (hdeg v hv) (hmod v hv)
    have hqk : k ≤ q := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
      simpa [(hrowsX v hv).1] using count_le_palette (d v)
    refine ⟨hqk, ?_⟩
    let n (c : Fin q) := ∑ v ∈ X, present (d v c)
    let b (c : Fin q) := ∑ v ∈ X, d v c / k
    have hcol (c : Fin q) : n c + (k - t) * b c ≤ X.card := by
      by_cases hb : b c = 0
      · simpa [hb, n] using
          (Finset.sum_le_sum (s := X) (fun v _ => present_le_one (d v c))).trans_eq
            (by simp)
      · have hcolCap : n c + k * b c ≤ 2 * k := by
          calc
            n c + k * b c = ∑ v ∈ X, (present (d v c) + k * (d v c / k)) := by
              simp only [n, b, Finset.sum_add_distrib, Finset.mul_sum]
            _ = ∑ v ∈ X, d v c := Finset.sum_congr rfl fun v hv =>
              (degree_decomposition hk (hmod v hv c)).symm
            _ ≤ 2 * k := hcap c
        have htb : t ≤ t * b c := by
          simpa using Nat.mul_le_mul_left t (show 1 ≤ b c by omega)
        have hsplit : k * b c = (k - t) * b c + t * b c := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ht)]
        omega
    have hn : ∑ c, n c = X.card * k := by
      unfold n
      rw [Finset.sum_comm]
      simp [Finset.sum_congr rfl fun v hv => (hrowsX v hv).1]
    have hb : ∑ c, b c = t := by
      unfold b
      rw [Finset.sum_comm]
      calc
        _ = ∑ v ∈ X, (if v ∈ A then 1 else 0) :=
          Finset.sum_congr rfl fun v hv => (hrowsX v hv).2
        _ = A.card := by
          rw [← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAX]
        _ = t := hA
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ => hcol c
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hn, hb] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hsum
    rw [Nat.mul_comm q X.card] at hsum
    rw [Nat.mul_comm t (k - t), ← hX, Nat.mul_sub_left_distrib]
    omega
  · refine ⟨by omega, Nat.mul_le_mul (by omega) (by omega)⟩

/-- The degree-count form of the bipartite lower bound. Each column has equal
degree sums across the parts. The rows of `X` have sums `2*k` on `A` and `k`
elsewhere, while the rows of `Y` have sum `k`. -/
private theorem bipartite_degree_count {V : Type*} [DecidableEq V] {k t q : ℕ}
    (d : V → Fin q → ℕ) (X Y A : Finset V)
    (hk : 2 ≤ k) (ht : t < k)
    (hX : X.card = 2 * k - t) (hY : Y.card = 2 * k)
    (hA : A.card = t) (hAX : A ⊆ X)
    (hdegX : ∀ v ∈ X, ∑ c, d v c = if v ∈ A then 2 * k else k)
    (hdegY : ∀ v ∈ Y, ∑ c, d v c = k)
    (hmod : ∀ v c, d v c = 0 ∨ d v c % k = 1 % k)
    (hbalance : ∀ c, ∑ v ∈ X, d v c = ∑ v ∈ Y, d v c) :
    k ≤ q ∧ t * (k - t) ≤ (2 * k - t) * (q - k) := by
  by_cases hq : q < 2 * k
  · apply palette_lower_bound_of_column_capacity d X A hk ht hX hA hAX hdegX
      (fun v _ => hmod v)
    intro c
    rw [hbalance c, ← hY]
    calc
      ∑ v ∈ Y, d v c ≤ ∑ _ ∈ Y, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro v hv
        have hrow : ∑ i, d v i = k * 1 := by simpa using hdegY v hv
        have hsum := (row_counts (d v) hk hq (m := 1) (by decide) hrow (hmod v)).2
        have hc : d v c / k ≤ ∑ i, d v i / k :=
          Finset.single_le_sum (fun (i : Fin q) _ => Nat.zero_le (d v i / k))
            (Finset.mem_univ c)
        have hzero : d v c / k = 0 := by
          rw [hsum, Nat.sub_self] at hc
          exact Nat.eq_zero_of_le_zero hc
        calc
          d v c = present (d v c) + k * (d v c / k) :=
            degree_decomposition hk (hmod v c)
          _ ≤ 1 := by simpa [hzero] using present_le_one (d v c)
      _ = Y.card := by simp
  · exact ⟨by omega, Nat.mul_le_mul (by omega) (by omega)⟩

noncomputable section

open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

/-- The spanning simple graph formed by the edges of color `c`. -/
def colorClass (φ : G.edgeSet → Fin q) (c : Fin q) : SimpleGraph V where
  Adj v w := ∃ h : G.Adj v w, φ ⟨s(v, w), h⟩ = c
  symm := by
    constructor
    intro v w
    rintro ⟨h, hc⟩
    refine ⟨h.symm, ?_⟩
    rw [show (⟨s(w, v), h.symm⟩ : G.edgeSet) = ⟨s(v, w), h⟩ from
      Subtype.ext Sym2.eq_swap]
    exact hc
  loopless := ⟨fun v ⟨h, _⟩ => G.loopless.irrefl v h⟩

theorem colorClass_le (φ : G.edgeSet → Fin q) (c : Fin q) :
    colorClass φ c ≤ G := fun _ _ h => h.choose

variable [Fintype V]

/-- A modular edge coloring assigns a color to each unordered edge and has
color degree zero or congruent to one modulo `k` at each vertex. -/
def IsModularEdgeColoring (k : ℕ) (φ : G.edgeSet → Fin q) : Prop :=
  ∀ v c, (colorClass φ c).degree v = 0 ∨ (colorClass φ c).degree v % k = 1 % k

variable [DecidableRel G.Adj]

/-- The color degrees at a vertex sum to its degree in the underlying graph. -/
theorem sum_color_degrees (φ : G.edgeSet → Fin q) (v : V) :
    ∑ c, (colorClass φ c).degree v = G.degree v := by
  let color (w : G.neighborSet v) : Fin q := φ ⟨s(v, w.1), w.2⟩
  have hfiber (c : Fin q) :
      (colorClass φ c).degree v = (Finset.univ.filter fun w => color w = c).card := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    let fiber := Finset.univ.filter fun w => color w = c
    change Fintype.card ((colorClass φ c).neighborSet v) = fiber.card
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun w => ⟨⟨w.1, w.2.choose⟩, by
          simpa [fiber, color] using w.2.choose_spec⟩
        invFun := fun w => ⟨w.1.1, w.1.2, by
          exact (Finset.mem_filter.mp w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp_rw [hfiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ]
  exact G.card_neighborSet_eq_degree v

variable [DecidableEq V]

/-- The palette bound from Guo–Wu Lemma 3.1 for a bipartite partition, for every
natural `t`. When `k ≤ t`, the ceiling term vanishes. The palette may contain
unused colors. Taking a minimum over palettes gives the same bound on the index. -/
theorem bipartite_lower_bound {k t : ℕ} (φ : G.edgeSet → Fin q)
    (X Y A : Finset V) (hk : 2 ≤ k)
    (hX : X.card = 2 * k - t) (hY : Y.card = 2 * k)
    (hA : A.card = t) (hAX : A ⊆ X)
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hdegX : ∀ v ∈ X, G.degree v = if v ∈ A then 2 * k else k)
    (hdegY : ∀ v ∈ Y, G.degree v = k)
    (hφ : IsModularEdgeColoring k φ) :
    k + (t * (k - t) ⌈/⌉ (2 * k - t)) ≤ q := by
  by_cases ht : t < k
  · obtain ⟨hqk, hcount⟩ := bipartite_degree_count
      (fun v c => (colorClass φ c).degree v) X Y A hk ht hX hY hA hAX
      (fun v hv => (sum_color_degrees φ v).trans (hdegX v hv))
      (fun v hv => (sum_color_degrees φ v).trans (hdegY v hv))
      hφ (fun c => (colorClass φ c).isBipartiteWith_sum_degrees_eq
        ⟨hbip.disjoint, fun _ _ hadj => hbip.mem_of_adj (colorClass_le φ c hadj)⟩)
    have hceil :=
      (ceilDiv_le_iff_le_mul (show 0 < 2 * k - t by omega)).mpr hcount
    omega
  · have hz : k - t = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt ht)
    simp only [hz, Nat.mul_zero, zero_ceilDiv, add_zero]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    rw [← hdegY y hy, ← sum_color_degrees φ y]
    calc
      _ ≤ ∑ c : Fin q, 1 := by
        apply Finset.sum_le_sum
        intro c _
        have hle := (colorClass φ c).degree_le_of_le (v := y) (colorClass_le φ c)
        rw [hdegY y hy] at hle
        rcases hφ y c with hzero | hmod
        · omega
        · rw [Nat.mod_eq_of_lt (show 1 < k by omega)] at hmod
          have hne : (colorClass φ c).degree y ≠ k := by
            intro he
            rw [he, Nat.mod_self] at hmod
            omega
          rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hle hne)] at hmod
          exact hmod.le
      _ = q := by simp

end

end GuoWu
