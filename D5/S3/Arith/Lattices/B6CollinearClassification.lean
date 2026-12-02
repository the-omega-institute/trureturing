/- GID: D5/S3/Arith/Lattices/B6CollinearClassification
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/B6CollinearClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Collinearity and interior counts for lattice triangles with six boundary points. -/

import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice point counts for a nondegenerate triangle

We use the determinant coordinates in the basis formed by two integer edge vectors.
The half-open parallelogram is counted by a unimodular Bézout transformation
and a ceiling shift in each horizontal row. Reflection about the centre pairs
the two open triangles. The Euclidean convex hull and its frontier identify
the counted sets, and three disjoint half-open edges give the boundary count.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LatticeTriangle

abbrev Point := ℤ × ℤ

/-- The inclusion of the integer lattice in the real plane. -/
def embed (p : Point) : ℝ × ℝ := (p.1, p.2)

/-- The determinant of the two column vectors. -/
private def det {R : Type*} [CommRing R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

private theorem det_embed (u v : Point) : det (embed u) (embed v) = ((det u v : ℤ) : ℝ) := by
  simp [det, embed]

/-- Coordinates with respect to the edge vectors. -/
private noncomputable def coords (u v : Point) (p : ℝ × ℝ) : ℝ × ℝ :=
  (det p (embed v) / ((det u v : ℤ) : ℝ), det (embed u) p / ((det u v : ℤ) : ℝ))

/-- Lattice points of the parallelogram with basis coordinates in [0,1)². -/
private def parallelogram (u v : Point) : Set Point :=
  {p | let q := coords u v (embed p); 0 ≤ q.1 ∧ q.1 < 1 ∧ 0 ≤ q.2 ∧ q.2 < 1}

/-- Strictly interior lattice points of the triangle with vertices a, b, c. -/
private def interiorPoints (a b c : Point) : Set Point :=
  {p | let q := coords (b - a) (c - a) (embed (p - a)); 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}

/-- Lattice points of the closed triangle with vertices a, b, c. -/
private def closedPoints (a b c : Point) : Set Point :=
  {p | let q := coords (b - a) (c - a) (embed (p - a)); 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- Boundary lattice points of the triangle with vertices a, b, c. -/
private def boundaryPoints (a b c : Point) : Set Point :=
  closedPoints a b c \ interiorPoints a b c

private theorem det_swap (u v : Point) : det v u = -det u v := by
  unfold det
  ring

private theorem parallelogram_swap (u v : Point) :
    parallelogram v u = parallelogram u v := by
  ext p
  have huv : ((det v u : ℤ) : ℝ) = -((det u v : ℤ) : ℝ) := by rw [det_swap, Int.cast_neg]
  have hv : det (embed v) (embed p) = -det (embed p) (embed v) := by unfold det; ring
  have hu : det (embed p) (embed u) = -det (embed u) (embed p) := by unfold det; ring
  simp only [parallelogram, Set.mem_ofPred_eq, coords, huv, hv, hu, neg_div_neg_eq]
  tauto

/-- An integer matrix with determinant one gives a bijection of lattice points. -/
private def unimodular (a b c d : ℤ) (h : a * d - b * c = 1) : Point ≃ Point where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  invFun p := (d * p.1 - b * p.2, a * p.2 - c * p.1)
  left_inv p := by
    apply Prod.ext
    · change d * (a * p.1 + b * p.2) - b * (c * p.1 + d * p.2) = p.1
      linear_combination p.1 * h
    · change a * (c * p.1 + d * p.2) - c * (a * p.1 + b * p.2) = p.2
      linear_combination p.2 * h
  right_inv p := by
    apply Prod.ext
    · change a * (d * p.1 - b * p.2) + b * (a * p.2 - c * p.1) = p.1
      linear_combination p.1 * h
    · change c * (d * p.1 - b * p.2) + d * (a * p.2 - c * p.1) = p.2
      linear_combination p.2 * h

private theorem det_unimodular (a b c d : ℤ) (h : a * d - b * c = 1) (u v : Point) :
    det (unimodular a b c d h u) (unimodular a b c d h v) = det u v := by
  change (a * u.1 + b * u.2) * (c * v.1 + d * v.2) -
    (c * u.1 + d * u.2) * (a * v.1 + b * v.2) = det u v
  unfold det
  linear_combination (u.1 * v.2 - u.2 * v.1) * h

private theorem coords_unimodular (a b c d : ℤ) (h : a * d - b * c = 1) (u v p : Point) :
    coords (unimodular a b c d h u) (unimodular a b c d h v)
      (embed (unimodular a b c d h p)) = coords u v (embed p) := by
  simp only [coords, det_embed, det_unimodular]

/-- The gcd of the two components of an integer edge vector. -/
private def edgeContent (u : Point) : ℕ := Int.gcd u.1 u.2

/-- Every nonzero integer edge vector has positive content. -/
private theorem edgeContent_pos {u : Point} (hu : u ≠ 0) : 0 < edgeContent u := by
  apply Nat.pos_of_ne_zero
  intro hz
  obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp hz
  exact hu (Prod.ext hx hy)

private theorem normalize_edge (u v : Point) (h : 0 < det u v) :
    ∃ (a b c d g k height : ℤ) (hd : a * d - b * c = 1),
      0 < g ∧ 0 < height ∧ unimodular a b c d hd u = (g, 0) ∧
        unimodular a b c d hd v = (k, height) := by
  have hu₀ : u ≠ 0 := by
    rintro rfl
    simp [det] at h
  let g : ℤ := edgeContent u
  have hg : 0 < g := Int.natCast_pos.mpr (edgeContent_pos hu₀)
  obtain ⟨x, hx⟩ := Int.gcd_dvd_left u.1 u.2
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right u.1 u.2
  let a := Int.gcdA u.1 u.2
  let b := Int.gcdB u.1 u.2
  have hbez : u.1 * a + u.2 * b = g := (Int.gcd_eq_gcd_ab _ _).symm
  change u.1 = g * x at hx
  change u.2 = g * y at hy
  have hd : a * x - b * (-y) = 1 := by
    rw [hx, hy] at hbez
    have hgprod : g * (a * x - b * (-y)) = g * 1 := by linear_combination hbez
    exact mul_left_cancel₀ hg.ne' hgprod
  let e := unimodular a b (-y) x hd
  have hu : e u = (g, 0) := by
    apply Prod.ext
    · change a * u.1 + b * u.2 = g
      simpa only [mul_comm a, mul_comm b] using hbez
    · change (-y) * u.1 + x * u.2 = 0
      rw [hx, hy]
      ring
  have hv := det_unimodular a b (-y) x hd u v
  change det (e u) (e v) = det u v at hv
  rw [hu] at hv
  simp only [det, zero_mul, sub_zero] at hv
  have hh : 0 < (e v).2 := pos_of_mul_pos_right (hv.trans_gt h) hg.le
  exact ⟨a, b, -y, x, g, (e v).1, (e v).2, hd, hg, hh, hu, rfl⟩

private noncomputable def rowStart (k height y : ℤ) : ℤ :=
  ⌈(y : ℝ) * k / height⌉

private theorem mem_parallelogram_horizontal {g k height : ℤ} (hg : 0 < g)
    (hh : 0 < height) (p : Point) :
    p ∈ parallelogram (g, 0) (k, height) ↔
      0 ≤ p.1 - rowStart k height p.2 ∧ p.1 - rowStart k height p.2 < g ∧
        0 ≤ p.2 ∧ p.2 < height := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hhR : (0 : ℝ) < height := by exact_mod_cast hh
  have hden : (0 : ℝ) < g * height := mul_pos hgR hhR
  let shift : ℝ := (p.2 : ℝ) * k / height
  have hlower : rowStart k height p.2 ≤ p.1 ↔ shift ≤ (p.1 : ℝ) := Int.ceil_le
  have hupper : p.1 < rowStart k height p.2 + g ↔ (p.1 : ℝ) < shift + g := by
    change p.1 < ⌈shift⌉ + g ↔ _
    rw [← Int.ceil_add_intCast shift g, Int.lt_ceil]
  simp only [parallelogram, Set.mem_ofPred_eq, coords, embed, det, Int.cast_mul,
    Int.cast_zero, sub_zero, le_div_iff₀ hden, div_lt_iff₀ hden, zero_mul, one_mul]
  have hx₀ : (0 : ℝ) ≤ p.1 * height - p.2 * k ↔ shift ≤ (p.1 : ℝ) := by
    dsimp [shift]
    rw [div_le_iff₀ hhR]
    exact sub_nonneg
  have hx₁ : (p.1 : ℝ) * height - p.2 * k < g * height ↔ (p.1 : ℝ) < shift + g := by
    dsimp [shift]
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hhR]
    rw [sub_mul]
    constructor <;> intro hp <;> linarith
  rw [hx₀, hx₁, ← hlower, ← hupper, mul_nonneg_iff_of_pos_left hgR, mul_lt_mul_iff_right₀ hgR,
    Int.cast_nonneg_iff, Int.cast_lt]
  omega

private noncomputable def horizontalEquiv {g k height : ℤ} (hg : 0 < g) (hh : 0 < height) :
    parallelogram (g, 0) (k, height) ≃
      (Set.Ico (0 : ℤ) g ×ˢ Set.Ico (0 : ℤ) height : Set Point) where
  toFun p := by
    have hp := (mem_parallelogram_horizontal hg hh p.val).1 p.property
    exact ⟨(p.val.1 - rowStart k height p.val.2, p.val.2), ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩⟩
  invFun p := by
    refine ⟨(p.val.1 + rowStart k height p.val.2, p.val.2),
      (mem_parallelogram_horizontal hg hh _).2 ?_⟩
    refine ⟨?_, ?_, p.property.2.1, p.property.2.2⟩
    · simpa only [add_sub_cancel_right] using p.property.1.1
    · simpa only [add_sub_cancel_right] using p.property.1.2
  left_inv p := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
  right_inv p := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)

private theorem ncard_Ico_zero (g : ℤ) :
    (Set.Ico 0 g).ncard = g.toNat := by
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico, sub_zero]

private theorem count_horizontal {g k height : ℤ} (hg : 0 < g) (hh : 0 < height) :
    (parallelogram (g, 0) (k, height)).Finite ∧
      (parallelogram (g, 0) (k, height)).ncard = (det (g, 0) (k, height)).natAbs := by
  let e := horizontalEquiv (k := k) hg hh
  have hf : (Set.Ico (0 : ℤ) g ×ˢ Set.Ico (0 : ℤ) height : Set Point).Finite :=
    (Set.finite_Ico 0 g).prod (Set.finite_Ico 0 height)
  have := hf.to_subtype
  refine ⟨Finite.of_injective e e.injective, ?_⟩
  rw [Set.ncard_congr' e, Set.ncard_prod, ncard_Ico_zero, ncard_Ico_zero]
  have abs_eq_toNat (z : ℤ) (hz : 0 ≤ z) : z.natAbs = z.toNat :=
    Int.ofNat_inj.mp ((Int.natAbs_of_nonneg hz).trans (Int.toNat_of_nonneg hz).symm)
  simp [det, Int.natAbs_mul, abs_eq_toNat g hg.le, abs_eq_toNat height hh.le]

private theorem count_parallelogram_pos {u v : Point} (h : 0 < det u v) :
    (parallelogram u v).Finite ∧ (parallelogram u v).ncard = (det u v).natAbs := by
  obtain ⟨a, b, c, d, g, k, height, hd, hg, hh, hu, hv⟩ := normalize_edge u v h
  let e := unimodular a b c d hd
  change e u = (g, 0) at hu
  change e v = (k, height) at hv
  have he (p : Point) : e p ∈ parallelogram (g, 0) (k, height) ↔ p ∈ parallelogram u v := by
    rw [← hu, ← hv]
    simp only [parallelogram, Set.mem_ofPred_eq, e, coords_unimodular]
  let ep : parallelogram u v ≃ parallelogram (g, 0) (k, height) :=
    e.subtypeEquiv (fun p => (he p).symm)
  have hd' : det (g, 0) (k, height) = det u v := by
    rw [← hu, ← hv]
    exact det_unimodular a b c d hd u v
  obtain ⟨hf, hc⟩ := count_horizontal (k := k) hg hh
  have := hf.to_subtype
  refine ⟨Finite.of_injective ep ep.injective, ?_⟩
  rw [Set.ncard_congr' ep, hc, hd']

/-- A half-open integer parallelogram contains exactly the absolute determinant many points. -/
private theorem count_parallelogram {u v : Point} (h : det u v ≠ 0) :
    (parallelogram u v).Finite ∧ (parallelogram u v).ncard = (det u v).natAbs := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hpos' : 0 < det v u := by rw [det_swap]; omega
    simpa only [parallelogram_swap u v, det_swap u v, Int.natAbs_neg] using
      count_parallelogram_pos hpos'
  · exact count_parallelogram_pos hpos


private theorem embed_injective : Function.Injective embed := by
  intro p q hpq
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst hpq))
    (Int.cast_injective (congrArg Prod.snd hpq))

private theorem embed_sub (p q : Point) : embed (p - q) = embed p - embed q := by
  ext <;> simp [embed]

private theorem embed_add (p q : Point) : embed (p + q) = embed p + embed q := by
  ext <;> simp [embed]

private theorem det_cast_ne {u v : Point} (h : det u v ≠ 0) : ((det u v : ℤ) : ℝ) ≠ 0 := by
  exact_mod_cast h

/-- Cramer's rule reconstructs the original point from its two basis coordinates. -/
private theorem coords_reconstruct {u v : Point} (h : det u v ≠ 0) (p : ℝ × ℝ) :
    (coords u v p).1 • embed u + (coords u v p).2 • embed v = p := by
  have hd := det_cast_ne h
  apply Prod.ext
  · change (det p (embed v) / _) * (embed u).1 +
      (det (embed u) p / _) * (embed v).1 = p.1
    field_simp [hd]
    rw [← det_embed]
    unfold det
    ring
  · change (det p (embed v) / _) * (embed u).2 +
      (det (embed u) p / _) * (embed v).2 = p.2
    field_simp [hd]
    rw [← det_embed]
    unfold det
    ring

private theorem coords_left {u v : Point} (h : det u v ≠ 0) :
    coords u v (embed u) = (1, 0) := by
  have hu : det (embed u) (embed u) = 0 := by unfold det; ring
  simp [coords, hu, det_embed, det_cast_ne h]

private theorem coords_right {u v : Point} (h : det u v ≠ 0) :
    coords u v (embed v) = (0, 1) := by
  have hv : det (embed v) (embed v) = 0 := by unfold det; ring
  simp [coords, hv, det_embed, det_cast_ne h]

private theorem eq_left_of_coords {u v p : Point} (h : det u v ≠ 0)
    (h₁ : (coords u v (embed p)).1 = 1) (h₂ : (coords u v (embed p)).2 = 0) :
    p = u := by
  apply embed_injective
  simpa [h₁, h₂] using (coords_reconstruct h (embed p)).symm

private theorem eq_right_of_coords {u v p : Point} (h : det u v ≠ 0)
    (h₁ : (coords u v (embed p)).1 = 0) (h₂ : (coords u v (embed p)).2 = 1) :
    p = v := by
  apply embed_injective
  simpa [h₁, h₂] using (coords_reconstruct h (embed p)).symm

private theorem coords_antipode {u v : Point} (h : det u v ≠ 0) (p : Point) :
    coords u v (embed (u + v - p)) =
      (1 - (coords u v (embed p)).1, 1 - (coords u v (embed p)).2) := by
  have hd := det_cast_ne h
  rw [embed_sub, embed_add]
  apply Prod.ext <;> dsimp only [coords] <;> field_simp [hd] <;>
    rw [← det_embed] <;> simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
    ring

private def upperPoints (u v : Point) : Set Point :=
  {p | let q := coords u v (embed p); q.1 < 1 ∧ q.2 < 1 ∧ 1 < q.1 + q.2}

private def antipodeEquiv (u v : Point) : Point ≃ Point where
  toFun p := u + v - p
  invFun p := u + v - p
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

private theorem mem_interior_origin (u v p : Point) :
    p ∈ interiorPoints 0 u v ↔
      0 < (coords u v (embed p)).1 ∧ 0 < (coords u v (embed p)).2 ∧
        (coords u v (embed p)).1 + (coords u v (embed p)).2 < 1 := by
  simp [interiorPoints]

private theorem mem_closed_origin (u v p : Point) :
    p ∈ closedPoints 0 u v ↔
      0 ≤ (coords u v (embed p)).1 ∧ 0 ≤ (coords u v (embed p)).2 ∧
        (coords u v (embed p)).1 + (coords u v (embed p)).2 ≤ 1 := by
  simp [closedPoints]

/-- Reflection through the centre of the parallelogram pairs its two open triangles. -/
private def interiorUpperEquiv {u v : Point} (h : det u v ≠ 0) :
    interiorPoints 0 u v ≃ upperPoints u v :=
  (antipodeEquiv u v).subtypeEquiv fun p => by
    rw [mem_interior_origin]
    change _ ↔ u + v - p ∈ upperPoints u v
    simp only [upperPoints, Set.mem_ofPred_eq, coords_antipode h]
    constructor
    · rintro ⟨h₁, h₂, h₁₂⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₁₂⟩
      exact ⟨by linarith, by linarith, by linarith⟩

private theorem interior_subset_parallelogram (u v : Point) :
    interiorPoints 0 u v ⊆ parallelogram u v := by
  intro p hp
  obtain ⟨h₁, h₂, h₁₂⟩ := (mem_interior_origin u v p).1 hp
  exact ⟨h₁.le, by linarith, h₂.le, by linarith⟩

private theorem upper_subset_parallelogram (u v : Point) :
    upperPoints u v ⊆ parallelogram u v := by
  intro p hp
  obtain ⟨h₁, h₂, h₁₂⟩ := hp
  exact ⟨by linarith, h₁, by linarith, h₂⟩

private theorem interior_disjoint_upper (u v : Point) :
    Disjoint (interiorPoints 0 u v) (upperPoints u v) := by
  rw [Set.disjoint_left]
  intro p hp hq
  exact (not_lt_of_gt ((mem_interior_origin u v p).1 hp).2.2) hq.2.2

private theorem vertices_subset_boundary {u v : Point} (h : det u v ≠ 0) :
    ({u, v} : Set Point) ⊆ boundaryPoints 0 u v := by
  intro p hp
  rw [boundaryPoints, Set.mem_sdiff, mem_closed_origin, mem_interior_origin]
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · simp [coords_left h]
  · obtain rfl := Set.mem_singleton_iff.mp hp
    simp [coords_right h]

private theorem parallelogram_sdiff_open_triangles {u v : Point} (h : det u v ≠ 0) :
    parallelogram u v \ (interiorPoints 0 u v ∪ upperPoints u v) =
      boundaryPoints 0 u v \ ({u, v} : Set Point) := by
  ext p
  simp only [Set.mem_sdiff, Set.mem_union, not_or, boundaryPoints, mem_closed_origin,
    parallelogram, upperPoints, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h₁, h₁', h₂, h₂'⟩, hi, ht⟩
    have hs := not_lt.mp (fun hl => ht ⟨h₁', h₂', hl⟩)
    refine ⟨⟨⟨h₁, h₂, hs⟩, hi⟩, ?_⟩
    intro hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · rw [coords_left h] at h₁'
      exact (lt_irrefl _) h₁'
    · obtain rfl := Set.mem_singleton_iff.mp hp
      rw [coords_right h] at h₂'
      exact (lt_irrefl _) h₂'
  · rintro ⟨⟨⟨h₁, h₂, hs⟩, hi⟩, hv⟩
    refine ⟨⟨h₁, ?_, h₂, ?_⟩, hi, fun hu => (not_lt_of_ge hs) hu.2.2⟩
    · by_contra! hl
      have he := eq_left_of_coords h (by linarith) (by linarith)
      exact hv (Set.mem_insert_iff.mpr (.inl he))
    · by_contra! hl
      have he := eq_right_of_coords h (by linarith) (by linarith)
      exact hv (Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr he)))

private theorem count_triangle_origin {u v : Point} (h : det u v ≠ 0) :
    (interiorPoints 0 u v).Finite ∧ (boundaryPoints 0 u v).Finite ∧
      (det u v).natAbs + 2 = 2 * (interiorPoints 0 u v).ncard + (boundaryPoints 0 u v).ncard := by
  obtain ⟨hp, hpc⟩ := count_parallelogram h
  have hi := hp.subset (interior_subset_parallelogram u v)
  have ht := hp.subset (upper_subset_parallelogram u v)
  have he := Set.ncard_congr' (interiorUpperEquiv h)
  have hsum := Set.ncard_sdiff_add_ncard_of_subset
    (Set.union_subset (interior_subset_parallelogram u v) (upper_subset_parallelogram u v)) hp
  rw [parallelogram_sdiff_open_triangles h,
    Set.ncard_union_eq (interior_disjoint_upper u v) hi ht, ← he, hpc] at hsum
  have htrim : (boundaryPoints 0 u v \ ({u, v} : Set Point)).Finite := by
    rw [← parallelogram_sdiff_open_triangles h]
    exact hp.sdiff
  have hvertices := Set.finite_singleton v |>.insert u
  have hb : (boundaryPoints 0 u v).Finite := by
    have hUnion := htrim.union hvertices
    rwa [Set.sdiff_union_of_subset (vertices_subset_boundary h)] at hUnion
  have huv : u ≠ v := by
    rintro rfl
    apply h
    unfold det
    ring
  have hbcount := Set.ncard_sdiff_add_ncard_of_subset (vertices_subset_boundary h) hb
  rw [Set.ncard_pair huv] at hbcount
  exact ⟨hi, hb, by omega⟩

private def translateToOrigin (a : Point) : Point ≃ Point where
  toFun p := p - a
  invFun p := p + a
  left_inv p := sub_add_cancel p a
  right_inv p := add_sub_cancel_right p a

private def boundaryToOrigin (a b c : Point) :
    boundaryPoints a b c ≃ boundaryPoints 0 (b - a) (c - a) :=
  (translateToOrigin a).subtypeEquiv fun p => by
    simp [boundaryPoints, closedPoints, interiorPoints, translateToOrigin]

/-- Pick's formula for the actual integer points of any nondegenerate lattice triangle.
The determinant is twice the unsigned area after taking its natural absolute value. -/
private theorem count_triangle {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    (interiorPoints a b c).Finite ∧ (boundaryPoints a b c).Finite ∧
      (det (b - a) (c - a)).natAbs + 2 =
        2 * (interiorPoints a b c).ncard + (boundaryPoints a b c).ncard := by
  let e := translateToOrigin a
  let ei : interiorPoints a b c ≃ interiorPoints 0 (b - a) (c - a) :=
    e.subtypeEquiv fun p => by simp [interiorPoints, e, translateToOrigin]
  let eb := boundaryToOrigin a b c
  obtain ⟨hi, hb, hc⟩ := count_triangle_origin h
  have := hi.to_subtype
  have := hb.to_subtype
  exact ⟨Finite.of_injective ei ei.injective, Finite.of_injective eb eb.injective,
    by rw [Set.ncard_congr' ei, Set.ncard_congr' eb, hc]⟩

private theorem fst_real_smul (t : ℝ) (p : ℝ × ℝ) : (t • p).1 = t * p.1 := rfl

private theorem snd_real_smul (t : ℝ) (p : ℝ × ℝ) : (t • p).2 = t * p.2 := rfl

/-- The basis-coordinate map sends a real linear combination to its coefficients. -/
private theorem coords_combination {u v : Point} (h : det u v ≠ 0) (s t : ℝ) :
    coords u v (s • embed u + t • embed v) = (s, t) := by
  have hd := det_cast_ne h
  apply Prod.ext <;> dsimp only [coords] <;> field_simp [hd] <;> rw [← det_embed] <;>
    simp only [det, Prod.fst_add, Prod.snd_add, fst_real_smul, snd_real_smul] <;> ring

private noncomputable def baryCoords (a b c : Point) (p : ℝ × ℝ) : ℝ × ℝ :=
  coords (b - a) (c - a) (p - embed a)

private noncomputable def pointAt (a b c : Point) (q : ℝ × ℝ) : ℝ × ℝ :=
  embed a + q.1 • embed (b - a) + q.2 • embed (c - a)

private theorem pointAt_baryCoords {a b c : Point} (h : det (b - a) (c - a) ≠ 0)
    (p : ℝ × ℝ) : pointAt a b c (baryCoords a b c p) = p := by
  rw [pointAt, add_assoc, baryCoords, coords_reconstruct h, add_sub_cancel]

private theorem baryCoords_pointAt {a b c : Point} (h : det (b - a) (c - a) ≠ 0)
    (q : ℝ × ℝ) : baryCoords a b c (pointAt a b c q) = q := by
  rw [baryCoords, pointAt, add_assoc, add_sub_cancel_left, coords_combination h]

private theorem continuous_baryCoords (a b c : Point) : Continuous (baryCoords a b c) := by
  unfold baryCoords coords det
  fun_prop

private theorem continuous_pointAt (a b c : Point) : Continuous (pointAt a b c) := by
  have h₁ : Continuous fun q : ℝ × ℝ => (embed a).1 + q.1 * (embed (b - a)).1 +
      q.2 * (embed (c - a)).1 := by fun_prop
  have h₂ : Continuous fun q : ℝ × ℝ => (embed a).2 + q.1 * (embed (b - a)).2 +
      q.2 * (embed (c - a)).2 := by fun_prop
  exact h₁.prodMk h₂

private noncomputable def baryHomeomorph {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := baryCoords a b c
  invFun := pointAt a b c
  left_inv := pointAt_baryCoords h
  right_inv := baryCoords_pointAt h
  continuous_toFun := continuous_baryCoords a b c
  continuous_invFun := continuous_pointAt a b c

private def simplexRegion : Set (ℝ × ℝ) :=
  (Prod.fst ⁻¹' Set.Ici 0 ∩ Prod.snd ⁻¹' Set.Ici 0) ∩
    (fun q : ℝ × ℝ => q.1 + q.2) ⁻¹' Set.Iic 1

private theorem mem_simplexRegion (q : ℝ × ℝ) :
    q ∈ simplexRegion ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 := by
  simp only [simplexRegion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic,
    and_assoc]

private theorem simplexRegion_isClosed : IsClosed simplexRegion :=
  ((isClosed_Ici.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)).inter
    (isClosed_Iic.preimage (continuous_fst.add continuous_snd))

private theorem sumCoordinates_isOpenMap : IsOpenMap (fun q : ℝ × ℝ => q.1 + q.2) := by
  let shear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun q => (q.1 + q.2, q.2)
      invFun := fun q => (q.1 - q.2, q.2)
      left_inv := fun q => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun q => Prod.ext (sub_add_cancel _ _) rfl
      continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd }
  exact isOpenMap_fst.comp shear.isOpenMap

private theorem mem_interior_simplexRegion (q : ℝ × ℝ) :
    q ∈ interior simplexRegion ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 := by
  rw [simplexRegion, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← sumCoordinates_isOpenMap.preimage_interior_eq_interior_preimage
      (continuous_fst.add continuous_snd), interior_Ici, interior_Iic]
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, and_assoc]

private theorem pointAt_combo (a b c : Point) (q r : ℝ × ℝ) (s t : ℝ) (hst : s + t = 1) :
    pointAt a b c (s • q + t • r) = s • pointAt a b c q + t • pointAt a b c r := by
  apply Prod.ext
  · simp only [pointAt, Prod.fst_add, Prod.snd_add, fst_real_smul, snd_real_smul]
    linear_combination -(embed a).1 * hst
  · simp only [pointAt, Prod.fst_add, Prod.snd_add, fst_real_smul, snd_real_smul]
    linear_combination -(embed a).2 * hst

/-- The Euclidean triangle with integer vertices included into the real plane. -/
private def triangle (a b c : Point) : Set (ℝ × ℝ) := convexHull ℝ {embed a, embed b, embed c}

private theorem triangle_eq_preimage {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    triangle a b c = baryCoords a b c ⁻¹' simplexRegion := by
  have ha : pointAt a b c (0, 0) = embed a := by simp [pointAt]
  have hb : pointAt a b c (1, 0) = embed b := by simp [pointAt, embed_sub]
  have hc : pointAt a b c (0, 1) = embed c := by simp [pointAt, embed_sub]
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · intro p hp
    have hp' : p = embed a ∨ p = embed b ∨ p = embed c := by simpa using hp
    rcases hp' with rfl | rfl | rfl
    · rw [Set.mem_preimage, ← ha, baryCoords_pointAt h, mem_simplexRegion]
      norm_num
    · rw [Set.mem_preimage, ← hb, baryCoords_pointAt h, mem_simplexRegion]
      norm_num
    · rw [Set.mem_preimage, ← hc, baryCoords_pointAt h, mem_simplexRegion]
      norm_num
  · intro p hp r hr s t hs ht hst
    let q := baryCoords a b c p
    let w := baryCoords a b c r
    have hp' := (mem_simplexRegion q).1 hp
    have hr' := (mem_simplexRegion w).1 hr
    change baryCoords a b c (s • p + t • r) ∈ simplexRegion
    rw [← pointAt_baryCoords h p, ← pointAt_baryCoords h r,
      ← pointAt_combo a b c _ _ _ _ hst, baryCoords_pointAt h, mem_simplexRegion]
    simp only [Prod.fst_add, Prod.snd_add, fst_real_smul, snd_real_smul]
    rcases hp' with ⟨hp₁, hp₂, hp₁₂⟩
    rcases hr' with ⟨hr₁, hr₂, hr₁₂⟩
    refine ⟨add_nonneg (mul_nonneg hs hp₁) (mul_nonneg ht hr₁),
      add_nonneg (mul_nonneg hs hp₂) (mul_nonneg ht hr₂), ?_⟩
    have hp'' := mul_le_mul_of_nonneg_left hp₁₂ hs
    have hr'' := mul_le_mul_of_nonneg_left hr₁₂ ht
    linarith only [hp'', hr'', hst]
  · intro p hp
    let q := baryCoords a b c p
    have hq := (mem_simplexRegion q).1 hp
    refine mem_convexHull_of_exists_fintype ![1 - q.1 - q.2, q.1, q.2]
      ![embed a, embed b, embed c] ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · change 0 ≤ 1 - q.1 - q.2
        linarith only [hq.2.2]
      · exact hq.1
      · exact hq.2.1
    · simp [Fin.sum_univ_three]
      ring
    · intro i
      fin_cases i <;> simp
    · rw [Fin.sum_univ_three, ← pointAt_baryCoords h p]
      change (1 - q.1 - q.2) • embed a + q.1 • embed b + q.2 • embed c = pointAt a b c q
      simp only [pointAt, embed_sub]
      module

/-- Closed lattice points are the lattice preimage of the Euclidean convex hull. -/
private theorem closedPoints_eq {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    closedPoints a b c = embed ⁻¹' triangle a b c := by
  ext p
  rw [triangle_eq_preimage h, Set.mem_preimage, Set.mem_preimage, mem_simplexRegion]
  simp only [closedPoints, Set.mem_ofPred_eq, baryCoords, embed_sub]

/-- Strict barycentric inequalities detect the Euclidean interior. -/
private theorem interiorPoints_eq {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    interiorPoints a b c = embed ⁻¹' interior (triangle a b c) := by
  have he : triangle a b c = baryHomeomorph h ⁻¹' simplexRegion :=
    triangle_eq_preimage h
  rw [he, ← (baryHomeomorph h).preimage_interior]
  ext p
  rw [Set.mem_preimage, Set.mem_preimage, mem_interior_simplexRegion]
  change _ ↔
    0 < (baryCoords a b c (embed p)).1 ∧ 0 < (baryCoords a b c (embed p)).2 ∧
      (baryCoords a b c (embed p)).1 + (baryCoords a b c (embed p)).2 < 1
  simp only [interiorPoints, Set.mem_ofPred_eq, baryCoords, embed_sub]

/-- Boundary points are the lattice preimage of the Euclidean frontier. -/
private theorem boundaryPoints_eq {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    boundaryPoints a b c = embed ⁻¹' frontier (triangle a b c) := by
  have hclosed : IsClosed (triangle a b c) := by
    rw [triangle_eq_preimage h]
    exact simplexRegion_isClosed.preimage (continuous_baryCoords a b c)
  rw [hclosed.frontier_eq, Set.preimage_sdiff, ← closedPoints_eq h, ← interiorPoints_eq h]
  rfl


/-- Lattice points on the segment from a to b, including a and excluding b
when the endpoints are distinct. -/
private def halfOpenEdge (a b : Point) : Set Point :=
  {p | ∃ t : ℝ, t ∈ Set.Ico 0 1 ∧ embed (p - a) = t • embed (b - a)}

private theorem mem_halfOpenEdge_combo (a b p : Point) :
    p ∈ halfOpenEdge a b ↔
      ∃ t : ℝ, t ∈ Set.Ico 0 1 ∧ embed p = (1 - t) • embed a + t • embed b := by
  change (∃ t : ℝ, t ∈ Set.Ico 0 1 ∧ embed (p - a) = t • embed (b - a)) ↔ _
  simp only [embed_sub]
  constructor
  · rintro ⟨t, ht, hp⟩
    refine ⟨t, ht, ?_⟩
    rw [sub_eq_iff_eq_add] at hp
    rw [hp]
    module
  · rintro ⟨t, ht, hp⟩
    refine ⟨t, ht, ?_⟩
    rw [hp]
    module

/-- A half-open lattice segment contains its edge content many integer points. -/
private theorem count_halfOpenEdge {a b : Point} (h : a ≠ b) :
    (halfOpenEdge a b).Finite ∧ (halfOpenEdge a b).ncard = edgeContent (b - a) := by
  let u := b - a
  let g : ℤ := edgeContent u
  have hu : u ≠ 0 := fun hz => h (sub_eq_zero.mp hz).symm
  have hg : 0 < g := Int.natCast_pos.mpr (edgeContent_pos hu)
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨x, hx⟩ := Int.gcd_dvd_left u.1 u.2
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right u.1 u.2
  change u.1 = g * x at hx
  change u.2 = g * y at hy
  let r := Int.gcdA u.1 u.2
  let s := Int.gcdB u.1 u.2
  have hbez : u.1 * r + u.2 * s = g := (Int.gcd_eq_gcd_ab _ _).symm
  let point (n : ℤ) : Point := a + (n * x, n * y)
  let weight (p : Point) : ℤ := (p - a).1 * r + (p - a).2 * s
  have hweight (p : Point) (t : ℝ) (hp : embed (p - a) = t • embed u) :
      (weight p : ℝ) = t * g := by
    have hp₁ := congrArg Prod.fst hp
    have hp₂ := congrArg Prod.snd hp
    change ((p - a).1 : ℝ) = t * (u.1 : ℝ) at hp₁
    change ((p - a).2 : ℝ) = t * (u.2 : ℝ) at hp₂
    have hbezR : (u.1 : ℝ) * r + (u.2 : ℝ) * s = g := by exact_mod_cast hbez
    push_cast [weight]
    linear_combination (r : ℝ) * hp₁ + (s : ℝ) * hp₂ + t * hbezR
  have hpoint (n : ℤ) :
      embed (point n - a) = ((n : ℝ) / g) • embed u := by
    have hxR : (u.1 : ℝ) = (g : ℝ) * x := by exact_mod_cast hx
    have hyR : (u.2 : ℝ) = (g : ℝ) * y := by exact_mod_cast hy
    change embed (a + (n * x, n * y) - a) = _
    rw [add_sub_cancel_left]
    apply Prod.ext
    · change ((n * x : ℤ) : ℝ) = (n : ℝ) / g * (u.1 : ℝ)
      rw [Int.cast_mul, hxR]
      field_simp [hgR.ne']
    · change ((n * y : ℤ) : ℝ) = (n : ℝ) / g * (u.2 : ℝ)
      rw [Int.cast_mul, hyR]
      field_simp [hgR.ne']
  have hleft (n : ℤ) : weight (point n) = n := by
    apply Int.cast_injective (α := ℝ)
    rw [hweight _ _ (hpoint n), div_mul_cancel₀ _ hgR.ne']
  have hBij : Set.BijOn point (Set.Ico 0 g) (halfOpenEdge a b) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      have hn₀ : (0 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hng : (n : ℝ) < g := by exact_mod_cast hn.2
      refine ⟨(n : ℝ) / g, ⟨div_nonneg hn₀ hgR.le, ?_⟩, hpoint n⟩
      exact (div_lt_one hgR).2 hng
    · intro m _ n _ hmn
      rw [← hleft m, ← hleft n, hmn]
    · rintro p ⟨t, ht, hp⟩
      have hw := hweight p t hp
      have hw₀ : (0 : ℝ) ≤ weight p := hw ▸ mul_nonneg ht.1 hgR.le
      have hwg : (weight p : ℝ) < g := by
        rw [hw]
        exact (mul_lt_iff_lt_one_left hgR).2 ht.2
      refine ⟨weight p, ⟨by exact_mod_cast hw₀, by exact_mod_cast hwg⟩, ?_⟩
      have ht' : (weight p : ℝ) / g = t := (div_eq_iff hgR.ne').2 hw
      have hp' := hpoint (weight p)
      rw [ht', ← hp] at hp'
      exact sub_left_injective (embed_injective hp')
  have hf := (Set.finite_Ico 0 g).image point
  rw [hBij.image_eq] at hf
  refine ⟨hf, ?_⟩
  rw [← hBij.ncard_eq, ncard_Ico_zero]
  rfl

private theorem coords_zero (u v : Point) : coords u v 0 = 0 := by
  simp [coords, det]

private theorem mem_halfOpenEdge_coords {u v : Point} (h : det u v ≠ 0) (a b p : Point) :
    p ∈ halfOpenEdge a b ↔
      ∃ t : ℝ, t ∈ Set.Ico 0 1 ∧
        coords u v (embed p) =
          ((1 - t) • coords u v (embed a) + t • coords u v (embed b)) := by
  rw [mem_halfOpenEdge_combo]
  have hcombo (t : ℝ) :
      coords u v ((1 - t) • embed a + t • embed b) =
        (1 - t) • coords u v (embed a) + t • coords u v (embed b) := by
    let q := coords u v (embed a)
    let r := coords u v (embed b)
    have ha := coords_reconstruct h (embed a)
    have hb := coords_reconstruct h (embed b)
    change q.1 • embed u + q.2 • embed v = embed a at ha
    change r.1 • embed u + r.2 • embed v = embed b at hb
    change coords u v ((1 - t) • embed a + t • embed b) = (1 - t) • q + t • r
    rw [← ha, ← hb]
    have he :
        (1 - t) • (q.1 • embed u + q.2 • embed v) + t • (r.1 • embed u + r.2 • embed v) =
          ((1 - t) * q.1 + t * r.1) • embed u + ((1 - t) * q.2 + t * r.2) • embed v := by
      module
    rw [he, coords_combination h]
    rfl
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, ht, (congrArg (coords u v) hp).trans (hcombo t)⟩
  · rintro ⟨t, ht, hp⟩
    refine ⟨t, ht, ?_⟩
    rw [← coords_reconstruct h (embed p),
      ← coords_reconstruct h ((1 - t) • embed a + t • embed b), hcombo, hp]

private theorem mem_edge_zero_left {u v : Point} (h : det u v ≠ 0) (p : Point) :
    p ∈ halfOpenEdge 0 u ↔
      (coords u v (embed p)).1 ∈ Set.Ico 0 1 ∧ (coords u v (embed p)).2 = 0 := by
  rw [mem_halfOpenEdge_coords h]
  have he (t : ℝ) : (1 - t) • coords u v (embed 0) + t • coords u v (embed u) = (t, 0) := by
    rw [show embed 0 = 0 by simp [embed], coords_zero, coords_left h]
    apply Prod.ext <;>
      simp only [smul_zero, zero_add, fst_real_smul, snd_real_smul, mul_one, mul_zero]
  simp only [he, Prod.eq_iff_fst_eq_snd_eq]
  constructor
  · rintro ⟨t, ht, rfl, ht'⟩
    exact ⟨ht, ht'⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₁, rfl, h₂⟩

private theorem mem_edge_left_right {u v : Point} (h : det u v ≠ 0) (p : Point) :
    p ∈ halfOpenEdge u v ↔
      0 < (coords u v (embed p)).1 ∧ 0 ≤ (coords u v (embed p)).2 ∧
        (coords u v (embed p)).1 + (coords u v (embed p)).2 = 1 := by
  rw [mem_halfOpenEdge_coords h]
  have he (t : ℝ) : (1 - t) • coords u v (embed u) + t • coords u v (embed v) = (1 - t, t) := by
    rw [coords_left h, coords_right h]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, fst_real_smul, snd_real_smul, mul_one, mul_zero,
        zero_add, add_zero]
  simp only [he, Prod.eq_iff_fst_eq_snd_eq]
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, h₁, h₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, hs⟩
    exact ⟨_, ⟨h₂, by linarith⟩, by linarith, rfl⟩

private theorem mem_edge_right_zero {u v : Point} (h : det u v ≠ 0) (p : Point) :
    p ∈ halfOpenEdge v 0 ↔
      (coords u v (embed p)).1 = 0 ∧ (coords u v (embed p)).2 ∈ Set.Ioc 0 1 := by
  rw [mem_halfOpenEdge_coords h]
  have he (t : ℝ) : (1 - t) • coords u v (embed v) + t • coords u v (embed 0) = (0, 1 - t) := by
    rw [show embed 0 = 0 by simp [embed], coords_zero, coords_right h]
    apply Prod.ext <;>
      simp only [smul_zero, add_zero, fst_real_smul, snd_real_smul, mul_one, mul_zero]
  simp only [he, Prod.eq_iff_fst_eq_snd_eq]
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, h₁, h₂⟩
    exact ⟨h₁, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h₁, ⟨h₂, h₃⟩⟩
    exact ⟨1 - (coords u v (embed p)).2, ⟨by linarith, by linarith⟩, h₁, by linarith⟩

private theorem boundary_origin_eq {u v : Point} (h : det u v ≠ 0) :
    boundaryPoints 0 u v = halfOpenEdge 0 u ∪ (halfOpenEdge u v ∪ halfOpenEdge v 0) := by
  ext p
  simp only [boundaryPoints, Set.mem_sdiff, mem_closed_origin, mem_interior_origin,
    Set.mem_union, mem_edge_zero_left h, mem_edge_left_right h, mem_edge_right_zero h,
    Set.mem_Ico, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h₁, h₂, hs⟩, hnot⟩
    rcases eq_or_lt_of_le h₁ with h₁₀ | h₁'
    · rcases eq_or_lt_of_le h₂ with h₂₀ | h₂'
      · exact .inl ⟨⟨h₁, by linarith⟩, h₂₀.symm⟩
      · exact .inr (.inr ⟨h₁₀.symm, ⟨h₂', by linarith⟩⟩)
    · by_cases he : (coords u v (embed p)).1 + (coords u v (embed p)).2 = 1
      · exact .inr (.inl ⟨h₁', h₂, he⟩)
      · have hs' := lt_of_le_of_ne hs he
        have h₂₀ : (coords u v (embed p)).2 = 0 := by
          by_contra! hn
          exact hnot ⟨h₁', lt_of_le_of_ne h₂ (Ne.symm hn), hs'⟩
        exact .inl ⟨⟨h₁, by linarith⟩, h₂₀⟩
  · rintro (⟨⟨h₁, h₁'⟩, h₂⟩ | ⟨h₁, h₂, hs⟩ | ⟨h₁, ⟨h₂, h₂'⟩⟩)
    · exact ⟨⟨h₁, by linarith, by linarith⟩, fun hi => (ne_of_gt hi.2.1) h₂⟩
    · exact ⟨⟨h₁.le, h₂, hs.le⟩, fun hi => (ne_of_lt hi.2.2) hs⟩
    · exact ⟨⟨by linarith, h₂.le, by linarith⟩, fun hi => (ne_of_gt hi.1) h₁⟩

private theorem count_boundary_origin {u v : Point} (h : det u v ≠ 0) :
    (boundaryPoints 0 u v).ncard = edgeContent u + edgeContent (v - u) + edgeContent (-v) := by
  have hu : 0 ≠ u := by rintro rfl; simp [det] at h
  have huv : u ≠ v := by
    rintro rfl
    apply h
    unfold det
    ring
  have hv : v ≠ 0 := by rintro rfl; simp [det] at h
  obtain ⟨h₁, hc₁⟩ := count_halfOpenEdge hu
  obtain ⟨h₂, hc₂⟩ := count_halfOpenEdge huv
  obtain ⟨h₃, hc₃⟩ := count_halfOpenEdge hv
  have hd₁₂ : Disjoint (halfOpenEdge 0 u) (halfOpenEdge u v) := by
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨h₁p, h₂p⟩ := (mem_edge_zero_left h p).1 hp
    have hs := ((mem_edge_left_right h p).1 hq).2.2
    exact (ne_of_lt h₁p.2) (by linarith)
  have hd₁₃ : Disjoint (halfOpenEdge 0 u) (halfOpenEdge v 0) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact (ne_of_gt ((mem_edge_right_zero h p).1 hq).2.1) ((mem_edge_zero_left h p).1 hp).2
  have hd₂₃ : Disjoint (halfOpenEdge u v) (halfOpenEdge v 0) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact (ne_of_gt ((mem_edge_left_right h p).1 hp).1) ((mem_edge_right_zero h p).1 hq).1
  rw [boundary_origin_eq h, Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨hd₁₂, hd₁₃⟩)
    h₁ (h₂.union h₃), Set.ncard_union_eq hd₂₃ h₂ h₃, hc₁, hc₂, hc₃, sub_zero, zero_sub,
    Nat.add_assoc]

/-- The three edge contents sum to the count of actual boundary lattice points. -/
private theorem count_boundary {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    (boundaryPoints a b c).ncard =
      edgeContent (b - a) + edgeContent (c - b) + edgeContent (a - c) := by
  rw [Set.ncard_congr' (boundaryToOrigin a b c), count_boundary_origin h,
    sub_sub_sub_cancel_right, neg_sub]

end LatticeTriangle

namespace D5.S3.Arith.Lattices.B6CollinearClassification

/-! ## Signed side determinants and explicit small witnesses -/

private abbrev Point := ℤ × ℤ

structure Triangle where
  a : Point
  b : Point
  c : Point
  nondegenerate :
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0

private abbrev Δ (T : Triangle) : ℤ :=
  (T.b.1 - T.a.1) * (T.c.2 - T.a.2) - (T.b.2 - T.a.2) * (T.c.1 - T.a.1)

private def sideDet (p q r : Point) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def interior (T : Triangle) : Set Point := {p |
  (0 < Δ T ∧ 0 < sideDet T.a T.b p ∧ 0 < sideDet T.b T.c p ∧
      0 < sideDet T.c T.a p) ∨
  (Δ T < 0 ∧ sideDet T.a T.b p < 0 ∧ sideDet T.b T.c p < 0 ∧
      sideDet T.c T.a p < 0)}

private def boundary (T : Triangle) : Set Point := {p |
  (0 < Δ T ∧ 0 ≤ sideDet T.a T.b p ∧ 0 ≤ sideDet T.b T.c p ∧
      0 ≤ sideDet T.c T.a p ∧
      (sideDet T.a T.b p = 0 ∨ sideDet T.b T.c p = 0 ∨ sideDet T.c T.a p = 0)) ∨
  (Δ T < 0 ∧ sideDet T.a T.b p ≤ 0 ∧ sideDet T.b T.c p ≤ 0 ∧
      sideDet T.c T.a p ≤ 0 ∧
      (sideDet T.a T.b p = 0 ∨ sideDet T.b T.c p = 0 ∨ sideDet T.c T.a p = 0))}

private noncomputable def I (T : Triangle) : ℕ := (interior T).ncard
private noncomputable def B (T : Triangle) : ℕ := (boundary T).ncard

private def CollinearSet (s : Set Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1) = 0

private def SideB6Collinear (k : ℕ) : Prop :=
  ∃ T : Triangle, B T = 6 ∧ I T = k ∧
    ∀ U : Triangle, B U = 6 → I U = k → CollinearSet (interior U)

private abbrev T₁ : Triangle :=
  { a := (0, 0), b := (3, 0), c := (2, 2), nondegenerate := by norm_num [Δ] }

private abbrev T₂ : Triangle :=
  { a := (0, 0), b := (4, 0), c := (3, 2), nondegenerate := by norm_num [Δ] }

private lemma T₁_interior_set : interior T₁ = ({(2, 1)} : Set Point) := by
  ext ⟨x, y⟩
  simp [interior, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₁_boundary_set : boundary T₁ =
    ({(0, 0), (1, 0), (2, 0), (3, 0), (1, 1), (2, 2)} : Set Point) := by
  ext ⟨x, y⟩
  simp [boundary, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₂_interior_set : interior T₂ = ({(2, 1), (3, 1)} : Set Point) := by
  ext ⟨x, y⟩
  simp [interior, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₂_boundary_set : boundary T₂ =
    ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 2)} : Set Point) := by
  ext ⟨x, y⟩
  simp [boundary, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₁_counts : B T₁ = 6 ∧ I T₁ = 1 := by
  norm_num [B, I, T₁_boundary_set, T₁_interior_set, Set.ncard_insert_of_notMem,
    Prod.mk.injEq]

private lemma T₂_counts : B T₂ = 6 ∧ I T₂ = 2 := by
  norm_num [B, I, T₂_boundary_set, T₂_interior_set, Set.ncard_insert_of_notMem,
    Prod.mk.injEq]

private lemma collinear_of_ncard_le_two {s : Set Point} (hs : s.Finite) (hc : s.ncard ≤ 2) :
    CollinearSet s := by
  intro x hx y hy z hz
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hxz : x = z
  · subst z
    simp
  by_cases hyz : y = z
  · subst z
    ring
  have h := (Set.two_lt_ncard hs).2 ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
  omega

private lemma one_b6_collinear : SideB6Collinear 1 := by
  refine ⟨T₁, T₁_counts.1, T₁_counts.2, ?_⟩
  intro U _ hI
  apply collinear_of_ncard_le_two
  · apply Set.finite_of_ncard_ne_zero
    change I U ≠ 0
    omega
  · change I U ≤ 2
    omega

private lemma two_b6_collinear : SideB6Collinear 2 := by
  refine ⟨T₂, T₂_counts.1, T₂_counts.2, ?_⟩
  intro U _ hI
  apply collinear_of_ncard_le_two
  · apply Set.finite_of_ncard_ne_zero
    change I U ≠ 0
    omega
  · change I U ≤ 2
    omega

/-! ## Noncollinear witness families -/

private def horizontalTriangle (b a h : ℤ) (hb : 0 < b) (hh : 0 < h) : Triangle where
  a := (0, 0)
  b := (b, 0)
  c := (a, h)
  nondegenerate := by
    simp only [sub_zero, zero_mul]
    exact ne_of_gt (mul_pos hb hh)

private lemma horizontalTriangle_det (b a h : ℤ) (hb : 0 < b) (hh : 0 < h) :
    Δ (horizontalTriangle b a h hb hh) = b * h := by
  simp [horizontalTriangle, Δ]

private lemma horizontalTriangle_mem_interior (b a h : ℤ) (hb : 0 < b) (hh : 0 < h)
    (x y : ℤ) :
    (x, y) ∈ interior (horizontalTriangle b a h hb hh) ↔
      0 < y ∧ a * y < h * x ∧ h * x < a * y + b * (h - y) := by
  have hd := mul_pos hb hh
  simp only [interior, horizontalTriangle, Δ, sideDet, Set.mem_ofPred_eq, sub_zero,
    zero_sub, zero_mul, sub_zero, hd, not_lt_of_gt hd, true_and, false_and, or_false,
    mul_pos_iff_of_pos_left hb]
  constructor
  · rintro ⟨hy, hbc, hca⟩
    refine ⟨hy, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hy, hca, hbc⟩
    refine ⟨hy, ?_, ?_⟩ <;> nlinarith

private def edgeContent (p q : Point) : ℕ :=
  Int.gcd (q.1 - p.1) (q.2 - p.2)

private lemma even_family_witness (a h : ℤ) (hh : 3 ≤ h) :
    let T := horizontalTriangle 4 a h (by decide) (by omega)
    let P : Point := (a / h + 1, 1)
    let Q : Point := (a / h + 2, 1)
    let R : Point := ((2 * a) / h + 1, 2)
    P ∈ interior T ∧ Q ∈ interior T ∧ R ∈ interior T ∧ sideDet P Q R = 1 := by
  dsimp only
  have hh' : 0 < h := by omega
  have a_nonneg := Int.emod_nonneg a (ne_of_gt hh')
  have a_lt := Int.emod_lt_of_pos a hh'
  have a_eq := Int.emod_add_mul_ediv a h
  have two_nonneg := Int.emod_nonneg (2 * a) (ne_of_gt hh')
  have two_lt := Int.emod_lt_of_pos (2 * a) hh'
  have two_eq := Int.emod_add_mul_ediv (2 * a) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [horizontalTriangle_mem_interior]
    refine ⟨by decide, ?_, ?_⟩ <;> nlinarith
  · rw [horizontalTriangle_mem_interior]
    refine ⟨by decide, ?_, ?_⟩ <;> nlinarith
  · rw [horizontalTriangle_mem_interior]
    refine ⟨by decide, ?_, ?_⟩ <;> nlinarith
  · unfold sideDet
    ring

private lemma residue_family_witness (h : ℤ) (hh : 2 ≤ h) :
    let T := horizontalTriangle 3 2 (2 * h) (by decide) (by omega)
    (1, 1) ∈ interior T ∧ (2, 1) ∈ interior T ∧ (2, 2) ∈ interior T ∧
      sideDet (1, 1) (2, 1) (2, 2) = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide⟩
  all_goals
    rw [horizontalTriangle_mem_interior]
    norm_num
    omega

private lemma not_collinear_of_det_one {T : Triangle} {p q r : Point}
    (hp : p ∈ interior T) (hq : q ∈ interior T) (hr : r ∈ interior T)
    (hd : sideDet p q r = 1) : ¬ CollinearSet (interior T) := by
  intro hc
  have hz : sideDet p q r = 0 := hc p hp q hq r hr
  omega

private lemma even_family_not_collinear (a h : ℤ) (hh : 3 ≤ h) :
    ¬ CollinearSet (interior (horizontalTriangle 4 a h (by decide) (by omega))) := by
  obtain ⟨hp, hq, hr, hd⟩ := even_family_witness a h hh
  exact not_collinear_of_det_one hp hq hr hd

private lemma residue_family_not_collinear (h : ℤ) (hh : 2 ≤ h) :
    ¬ CollinearSet (interior (horizontalTriangle 3 2 (2 * h) (by decide) (by omega))) := by
  obtain ⟨hp, hq, hr, hd⟩ := residue_family_witness h hh
  exact not_collinear_of_det_one hp hq hr hd

private lemma residue_family_contents (h : ℤ) (hh : 2 ≤ h) :
    let T := horizontalTriangle 3 2 (2 * h) (by decide) (by omega)
    edgeContent T.a T.b = 3 ∧ edgeContent T.b T.c = 1 ∧ edgeContent T.c T.a = 2 := by
  dsimp [horizontalTriangle, edgeContent]
  norm_num

private lemma gcd_eq_one_of_linear_combination (a b u v : ℤ) (h : 1 = a * u + b * v) :
    Int.gcd a b = 1 := by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  exact ⟨u, v, h⟩

private lemma odd_part_primitive (m s : ℕ) (hm : Odd m) :
    Int.gcd ((m : ℤ) + 2) ((2 ^ s * m : ℕ) : ℤ) = 1 ∧
    Int.gcd ((m : ℤ) - 2) ((2 ^ s * m : ℕ) : ℤ) = 1 := by
  obtain ⟨t, ht⟩ := hm
  have ht' : (m : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  have hp2 : Int.gcd ((m : ℤ) + 2) 2 = 1 :=
    gcd_eq_one_of_linear_combination _ _ 1 (-(t : ℤ) - 1) (by linarith)
  have hm2 : Int.gcd ((m : ℤ) - 2) 2 = 1 :=
    gcd_eq_one_of_linear_combination _ _ 1 (1 - (t : ℤ)) (by linarith)
  have hpm : Int.gcd ((m : ℤ) + 2) m = 1 :=
    gcd_eq_one_of_linear_combination _ _ (-(t : ℤ)) ((t : ℤ) + 1) (by nlinarith)
  have hmm : Int.gcd ((m : ℤ) - 2) m = 1 :=
    gcd_eq_one_of_linear_combination _ _ (t : ℤ) (1 - (t : ℤ)) (by nlinarith)
  simp only [Int.gcd_def, Int.natAbs_natCast] at hpm hmm ⊢
  change Nat.Coprime ((m : ℤ) + 2).natAbs 2 at hp2
  change Nat.Coprime ((m : ℤ) - 2).natAbs 2 at hm2
  exact ⟨(hp2.pow_right s).mul_right hpm, (hm2.pow_right s).mul_right hmm⟩

private lemma even_family_contents (m s : ℕ) (hm : Odd m) (hh : 3 ≤ 2 ^ s * m) :
    let T := horizontalTriangle 4 ((m : ℤ) + 2) ((2 ^ s * m : ℕ) : ℤ)
      (by decide) (by exact_mod_cast (show 0 < 2 ^ s * m by omega))
    edgeContent T.a T.b = 4 ∧ edgeContent T.b T.c = 1 ∧ edgeContent T.c T.a = 1 := by
  have hp := odd_part_primitive m s hm
  dsimp only [horizontalTriangle, edgeContent]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (m : ℤ) + 2 - 4 = (m : ℤ) - 2 by ring, sub_zero]
    exact hp.2
  · simp only [zero_sub, Int.gcd_def, Int.natAbs_neg]
    exact hp.1

/-! ## Realization of the two arithmetic classes -/

/-- The boundary count premise for the actual signed-side boundary set. -/
private def BoundaryCount : Prop :=
  ∀ T : Triangle, B T = edgeContent T.a T.b + edgeContent T.b T.c + edgeContent T.c T.a

/-- The triangular Pick identity for the actual interior and boundary sets. -/
private def TrianglePick : Prop :=
  ∀ T : Triangle, (Δ T).natAbs + 2 = 2 * I T + B T

private lemma even_count_witness (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 4 ≤ k) (he : k % 2 = 0) :
    ∃ T : Triangle, B T = 6 ∧ I T = k ∧ ¬ CollinearSet (interior T) := by
  let h := (k + 2) / 2
  have hh : 3 ≤ h := by dsimp [h]; omega
  have heq : 2 * h = k + 2 := by dsimp [h]; omega
  obtain ⟨s, m, hm, hms⟩ := Nat.exists_eq_two_pow_mul_odd (show h ≠ 0 by omega)
  have hmsh : 3 ≤ 2 ^ s * m := hms ▸ hh
  let T := horizontalTriangle 4 ((m : ℤ) + 2) ((2 ^ s * m : ℕ) : ℤ)
    (by decide) (by exact_mod_cast (show 0 < 2 ^ s * m by omega))
  have hc : edgeContent T.a T.b = 4 ∧ edgeContent T.b T.c = 1 ∧
      edgeContent T.c T.a = 1 := even_family_contents m s hm hmsh
  have hb : B T = 6 := by
    rw [boundaryCount T, hc.1, hc.2.1, hc.2.2]
  have hd : (Δ T).natAbs = 4 * h := by
    dsimp only [T]
    rw [horizontalTriangle_det]
    simp [Int.natAbs_mul, ← hms]
  have hi := pick T
  refine ⟨T, hb, by omega, ?_⟩
  apply even_family_not_collinear
  exact_mod_cast hmsh

private lemma residue_count_witness (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 4 ≤ k) (he : k % 3 = 1) :
    ∃ T : Triangle, B T = 6 ∧ I T = k ∧ ¬ CollinearSet (interior T) := by
  let h := (k + 2) / 3
  have hh : 2 ≤ h := by dsimp [h]; omega
  have heq : 3 * h = k + 2 := by dsimp [h]; omega
  have hpos : 0 < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
  let T := horizontalTriangle 3 2 (2 * (h : ℤ)) (by decide)
    (by omega)
  have hh' : 2 ≤ (h : ℤ) := by exact_mod_cast hh
  have hc : edgeContent T.a T.b = 3 ∧ edgeContent T.b T.c = 1 ∧
      edgeContent T.c T.a = 2 := residue_family_contents (h : ℤ) hh'
  have hb : B T = 6 := by
    rw [boundaryCount T, hc.1, hc.2.1, hc.2.2]
  have hd : (Δ T).natAbs = 6 * h := by
    dsimp only [T]
    rw [horizontalTriangle_det]
    simp [Int.natAbs_mul]
    omega
  have hi := pick T
  exact ⟨T, hb, by omega, residue_family_not_collinear (h : ℤ) hh'⟩

/-! ## Necessity and signed-side classification -/

private lemma sideDet_cycle (a b c : Point) : sideDet b c a = sideDet a b c := by
  unfold sideDet
  ring

private lemma edgeContent_pos_of_det_ne_zero (a b c : Point) (hd : sideDet a b c ≠ 0) :
    0 < edgeContent a b := by
  by_contra! h
  have hz : edgeContent a b = 0 := Nat.eq_zero_of_le_zero h
  have ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp hz
  apply hd
  unfold sideDet
  rw [hx, hy]
  ring

private lemma consecutive_contents_dvd_det (a b c : Point) :
    edgeContent a b * edgeContent b c ∣ (sideDet a b c).natAbs := by
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left (b.1 - a.1) (b.2 - a.2)
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right (b.1 - a.1) (b.2 - a.2)
  obtain ⟨w, hw⟩ := Int.gcd_dvd_left (c.1 - b.1) (c.2 - b.2)
  obtain ⟨z, hz⟩ := Int.gcd_dvd_right (c.1 - b.1) (c.2 - b.2)
  have h : (↑(edgeContent a b * edgeContent b c) : ℤ) ∣ sideDet a b c := by
    refine ⟨u * z - v * w, ?_⟩
    rw [Int.natCast_mul]
    calc
      sideDet a b c = (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) := by
        unfold sideDet
        ring
      _ = ((edgeContent a b : ℤ) * u) * ((edgeContent b c : ℤ) * z) -
          ((edgeContent a b : ℤ) * v) * ((edgeContent b c : ℤ) * w) :=
        congrArg₂ (· - ·) (congrArg₂ (· * ·) hu hz) (congrArg₂ (· * ·) hv hw)
      _ = _ := by ring
  have hh := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at hh
  exact hh

private lemma six_edge_divisibility (x y z D : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z = 6)
    (hxy : x * y ∣ D) (hyz : y * z ∣ D) (hzx : z * x ∣ D) :
    4 ∣ D ∨ 6 ∣ D := by
  have hx' : x ≤ 4 := by omega
  have hy' : y ≤ 4 := by omega
  have hz' : z ≤ 4 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *
  all_goals
    first
    | exact Or.inl hxy
    | exact Or.inl hyz
    | exact Or.inr hxy
    | exact Or.inr hyz
    | exact Or.inr hzx

private lemma feasible_residue (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (T : Triangle) (hb : B T = 6) :
    I T % 2 = 0 ∨ I T % 3 = 1 := by
  let x := edgeContent T.a T.b
  let y := edgeContent T.b T.c
  let z := edgeContent T.c T.a
  have hD : sideDet T.a T.b T.c ≠ 0 := T.nondegenerate
  have hx : 0 < x := edgeContent_pos_of_det_ne_zero _ _ _ hD
  have hcy : sideDet T.b T.c T.a = sideDet T.a T.b T.c := sideDet_cycle _ _ _
  have hcz : sideDet T.c T.a T.b = sideDet T.a T.b T.c :=
    (sideDet_cycle _ _ _).trans hcy
  have hy : 0 < y := edgeContent_pos_of_det_ne_zero _ _ _ (hcy ▸ hD)
  have hz : 0 < z := edgeContent_pos_of_det_ne_zero _ _ _ (hcz ▸ hD)
  have hs : x + y + z = 6 := (boundaryCount T).symm.trans hb
  have hxy : x * y ∣ (Δ T).natAbs := consecutive_contents_dvd_det _ _ _
  have hyz : y * z ∣ (Δ T).natAbs := by
    change y * z ∣ (sideDet T.a T.b T.c).natAbs
    rw [← hcy]
    exact consecutive_contents_dvd_det _ _ _
  have hzx : z * x ∣ (Δ T).natAbs := by
    change z * x ∣ (sideDet T.a T.b T.c).natAbs
    rw [← hcz]
    exact consecutive_contents_dvd_det _ _ _
  have hp := pick T
  have hd4 : 4 ∣ (Δ T).natAbs → I T % 2 = 0 := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hd6 : 6 ∣ (Δ T).natAbs → I T % 3 = 1 := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  rcases six_edge_divisibility x y z (Δ T).natAbs hx hy hz hs hxy hyz hzx with h | h
  · exact Or.inl (hd4 h)
  · exact Or.inr (hd6 h)

private theorem feasible_b6_iff (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 0 < k) :
    (∃ T : Triangle, B T = 6 ∧ I T = k) ↔ k % 2 = 0 ∨ k % 3 = 1 := by
  constructor
  · rintro ⟨T, hb, hi⟩
    rw [← hi]
    exact feasible_residue boundaryCount pick T hb
  · intro he
    by_cases h1 : k = 1
    · subst k
      exact ⟨T₁, T₁_counts⟩
    by_cases h2 : k = 2
    · subst k
      exact ⟨T₂, T₂_counts⟩
    have h4 : 4 ≤ k := by omega
    rcases he with h | h
    · obtain ⟨T, hb, hi, _⟩ := even_count_witness boundaryCount pick k h4 h
      exact ⟨T, hb, hi⟩
    · obtain ⟨T, hb, hi, _⟩ := residue_count_witness boundaryCount pick k h4 h
      exact ⟨T, hb, hi⟩

private theorem b6_collinear_iff (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 0 < k) :
    SideB6Collinear k ↔ k = 1 ∨ k = 2 := by
  constructor
  · rintro ⟨T, hb, hi, hc⟩
    have he := (feasible_b6_iff boundaryCount pick k hk).mp ⟨T, hb, hi⟩
    by_contra! hn
    have h4 : 4 ≤ k := by omega
    rcases he with h | h
    · obtain ⟨U, hB, hI, hnc⟩ := even_count_witness boundaryCount pick k h4 h
      exact hnc (hc U hB hI)
    · obtain ⟨U, hB, hI, hnc⟩ := residue_count_witness boundaryCount pick k h4 h
      exact hnc (hc U hB hI)
  · rintro (rfl | rfl)
    · exact one_b6_collinear
    · exact two_b6_collinear

/-! ## Euclidean interpretation -/

open LatticeTriangle (coords det embed)

private theorem triangle_det (T : Triangle) : det (T.b - T.a) (T.c - T.a) = Δ T :=
  rfl

private theorem triangle_det_ne_zero (T : Triangle) : det (T.b - T.a) (T.c - T.a) ≠ 0 :=
  T.nondegenerate

private theorem lattice_edgeContent (p q : Point) :
    LatticeTriangle.edgeContent (q - p) = edgeContent p q :=
  rfl

private theorem det_embed_int (u v : Point) : det (embed u) (embed v) = ((det u v : ℤ) : ℝ) := by
  simp only [det, embed, Int.cast_sub, Int.cast_mul]

private theorem barycentric_side_ratios (T : Triangle) (p : Point) :
    let q := coords (T.b - T.a) (T.c - T.a) (embed (p - T.a))
    q.1 = (sideDet T.c T.a p : ℝ) / (Δ T : ℝ) ∧
      q.2 = (sideDet T.a T.b p : ℝ) / (Δ T : ℝ) ∧
      1 - (q.1 + q.2) = (sideDet T.b T.c p : ℝ) / (Δ T : ℝ) := by
  dsimp only [coords]
  simp only [det_embed_int, triangle_det]
  have hca : det (p - T.a) (T.c - T.a) = sideDet T.c T.a p := by
    simp only [det, sideDet, Prod.fst_sub, Prod.snd_sub]
    ring
  have hsum : Δ T - (sideDet T.c T.a p + sideDet T.a T.b p) = sideDet T.b T.c p := by
    unfold Δ sideDet
    ring
  have hd : (Δ T : ℝ) ≠ 0 := Int.cast_ne_zero.mpr T.nondegenerate
  rw [hca]
  change (sideDet T.c T.a p : ℝ) / (Δ T : ℝ) = _ ∧
    (sideDet T.a T.b p : ℝ) / (Δ T : ℝ) = _ ∧ _
  refine ⟨rfl, rfl, ?_⟩
  rw [← add_div, ← div_self hd, ← sub_div]
  exact congrArg (fun x : ℝ => x / (Δ T : ℝ)) (by exact_mod_cast hsum)

private theorem side_interior_eq (T : Triangle) :
    interior T = LatticeTriangle.interiorPoints T.a T.b T.c := by
  ext p
  let q := coords (T.b - T.a) (T.c - T.a) (embed (p - T.a))
  obtain ⟨h₁, h₂, h₀⟩ := barycentric_side_ratios T p
  have hsum : q.1 + q.2 < 1 ↔ 0 < 1 - (q.1 + q.2) := sub_pos.symm
  change (_ ∨ _) ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1
  rw [hsum, h₀, h₁, h₂]
  simp only [div_pos_iff, Int.cast_pos, Int.cast_lt_zero]
  rcases lt_or_gt_of_ne T.nondegenerate with hd | hd
  · simp only [hd, not_lt_of_ge hd.le, false_and, and_false, false_or]
    tauto
  · simp only [hd, not_lt_of_ge hd.le, false_and, and_false, or_false]
    tauto

private theorem side_boundary_eq (T : Triangle) :
    boundary T = LatticeTriangle.boundaryPoints T.a T.b T.c := by
  ext p
  let q := coords (T.b - T.a) (T.c - T.a) (embed (p - T.a))
  obtain ⟨h₁, h₂, h₀⟩ := barycentric_side_ratios T p
  have hweak : q.1 + q.2 ≤ 1 ↔ 0 ≤ 1 - (q.1 + q.2) := sub_nonneg.symm
  have hstrict : q.1 + q.2 < 1 ↔ 0 < 1 - (q.1 + q.2) := sub_pos.symm
  change (_ ∨ _) ↔ (0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1) ∧
    ¬(0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1)
  rw [hweak, hstrict, h₀, h₁, h₂]
  simp only [div_nonneg_iff, div_pos_iff, Int.cast_nonneg_iff, Int.cast_nonpos, Int.cast_pos,
    Int.cast_lt_zero]
  rcases lt_or_gt_of_ne T.nondegenerate with hd | hd
  · simp only [hd, hd.le, not_le_of_gt hd, not_lt_of_ge hd.le, false_and, and_false,
      false_or, and_true]
    simp only [true_and, not_and_or, not_lt]
    omega
  · simp only [hd, hd.le, not_le_of_gt hd, not_lt_of_ge hd.le, false_and, and_false,
      or_false, and_true]
    simp only [true_and, not_and_or, not_lt]
    omega

private theorem side_interior_eq_preimage (T : Triangle) :
    interior T = embed ⁻¹' _root_.interior (LatticeTriangle.triangle T.a T.b T.c) :=
  (side_interior_eq T).trans (LatticeTriangle.interiorPoints_eq (triangle_det_ne_zero T))

private theorem side_boundary_eq_preimage (T : Triangle) :
    boundary T = embed ⁻¹' frontier (LatticeTriangle.triangle T.a T.b T.c) :=
  (side_boundary_eq T).trans (LatticeTriangle.boundaryPoints_eq (triangle_det_ne_zero T))

private theorem actual_boundary_count : BoundaryCount := by
  intro T
  simpa only [B, side_boundary_eq T, lattice_edgeContent] using
    LatticeTriangle.count_boundary (triangle_det_ne_zero T)

private theorem actual_triangle_pick : TrianglePick := by
  intro T
  simpa only [I, B, side_interior_eq T, side_boundary_eq T, triangle_det] using
    (LatticeTriangle.count_triangle (triangle_det_ne_zero T)).2.2

/-- The convex hull in the real plane of the three lattice vertices. -/
def Triangle.region (T : Triangle) : Set (ℝ × ℝ) :=
  LatticeTriangle.triangle T.a T.b T.c

/-- The number of integer points in the Euclidean frontier. -/
noncomputable def Triangle.boundaryCount (T : Triangle) : ℕ :=
  (embed ⁻¹' frontier T.region).ncard

/-- The number of integer points in the Euclidean interior. -/
noncomputable def Triangle.interiorCount (T : Triangle) : ℕ :=
  (embed ⁻¹' _root_.interior T.region).ncard

/-- The realizing triangle exists, and all realizing triangles have collinear interior
lattice points. Positivity of the count is supplied by the classification theorem. -/
def B6Collinear (k : ℕ) : Prop :=
  ∃ T : Triangle, T.boundaryCount = 6 ∧ T.interiorCount = k ∧
    ∀ U : Triangle, U.boundaryCount = 6 → U.interiorCount = k →
      Collinear ℝ (embed '' (embed ⁻¹' _root_.interior U.region))

private theorem boundaryCount_eq (T : Triangle) : T.boundaryCount = B T :=
  congrArg Set.ncard (side_boundary_eq_preimage T).symm

private theorem interiorCount_eq (T : Triangle) : T.interiorCount = I T :=
  congrArg Set.ncard (side_interior_eq_preimage T).symm

private theorem real_collinear_iff (s : Set Point) :
    Collinear ℝ (embed '' s) ↔ CollinearSet s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  have det_zero_iff (x y z : Point) :
      det (embed y - embed x) (embed z - embed x) = 0 ↔
      (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1) = 0 := by
    rw [← LatticeTriangle.embed_sub, ← LatticeTriangle.embed_sub, det_embed_int]
    exact Int.cast_eq_zero
  constructor
  · rintro ⟨p, v, h⟩ x hx y hy z hz
    obtain ⟨a, ha⟩ := h (embed x) ⟨x, hx, rfl⟩
    obtain ⟨b, hb⟩ := h (embed y) ⟨y, hy, rfl⟩
    obtain ⟨c, hc⟩ := h (embed z) ⟨z, hz, rfl⟩
    apply (det_zero_iff x y z).mp
    rw [ha, hb, hc]
    simp only [vadd_eq_add, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro h
    by_cases pair : ∃ x ∈ s, ∃ y ∈ s, x ≠ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := pair
      refine ⟨embed x, embed y - embed x, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hd := (det_zero_iff x y z).mpr (h x hx y hy z hz)
      let u := embed y - embed x
      let w := embed z - embed x
      have hu : u ≠ 0 := sub_ne_zero.mpr (fun e => hxy (LatticeTriangle.embed_injective e.symm))
      change u.1 * w.2 - u.2 * w.1 = 0 at hd
      have proportional : ∃ r : ℝ, w = r • u := by
        by_cases h₁ : u.1 = 0
        · have h₂ : u.2 ≠ 0 := fun h₂ => hu (Prod.ext h₁ h₂)
          have hw : w.1 = 0 := by
            rw [h₁, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
            exact hd.resolve_left h₂
          refine ⟨w.2 / u.2, Prod.ext ?_ ?_⟩
          · simp [hw, h₁]
          · exact (div_mul_cancel₀ _ h₂).symm
        · refine ⟨w.1 / u.1, Prod.ext ?_ ?_⟩
          · exact (div_mul_cancel₀ _ h₁).symm
          · change w.2 = w.1 / u.1 * u.2
            rw [div_mul_eq_mul_div, eq_div_iff h₁, mul_comm w.2, mul_comm w.1]
            exact sub_eq_zero.mp hd
      obtain ⟨r, hr⟩ := proportional
      exact ⟨r, by simpa only [w, vadd_eq_add] using (sub_eq_iff_eq_add.mp hr)⟩
    · by_cases empty : s = ∅
      · simp [empty]
      · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
        refine ⟨embed x, 0, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hxy : x = y := by
          by_contra hxy
          exact pair ⟨x, hx, y, hy, hxy⟩
        exact ⟨0, by simp [hxy]⟩

private theorem b6_collinear_eq_signed (k : ℕ) : B6Collinear k ↔ SideB6Collinear k := by
  simp only [B6Collinear, SideB6Collinear, boundaryCount_eq, interiorCount_eq, Triangle.region,
    ← side_interior_eq_preimage, real_collinear_iff]

/-- A positive integer is B6-collinear exactly when it is one or two. -/
theorem b6_collinear_iff_unconditional (k : ℕ) (hk : 0 < k) :
    B6Collinear k ↔ k = 1 ∨ k = 2 :=
  (b6_collinear_eq_signed k).trans
    (b6_collinear_iff actual_boundary_count actual_triangle_pick k hk)

/-- A positive interior count is realized with six boundary points exactly in the
even class or the class one modulo three. -/
theorem b6_interior_count_exists_iff_unconditional (k : ℕ) (hk : 0 < k) :
    (∃ T : Triangle, T.boundaryCount = 6 ∧ T.interiorCount = k) ↔ k % 2 = 0 ∨ k % 3 = 1 := by
  simpa only [boundaryCount_eq, interiorCount_eq] using
    feasible_b6_iff actual_boundary_count actual_triangle_pick k hk

end D5.S3.Arith.Lattices.B6CollinearClassification
