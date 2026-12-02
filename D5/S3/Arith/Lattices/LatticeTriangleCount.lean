/- GID: D5/S3/Arith/Lattices/LatticeTriangleCount
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/LatticeTriangleCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Euclidean geometry and integer point counts of lattice triangles. -/

import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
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

namespace D5.S3.Arith.Lattices.LatticeTriangle

abbrev Point := ℤ × ℤ

/-- The inclusion of the integer lattice in the real plane. -/
def embed (p : Point) : ℝ × ℝ := (p.1, p.2)

/-- The determinant of the two column vectors. -/
def det {R : Type*} [CommRing R] (u v : R × R) : R :=
  u.1 * v.2 - u.2 * v.1

private theorem det_embed (u v : Point) : det (embed u) (embed v) = ((det u v : ℤ) : ℝ) := by
  simp [det, embed]

/-- Coordinates with respect to the edge vectors. -/
noncomputable def coords (u v : Point) (p : ℝ × ℝ) : ℝ × ℝ :=
  (det p (embed v) / ((det u v : ℤ) : ℝ), det (embed u) p / ((det u v : ℤ) : ℝ))

/-- Lattice points of the parallelogram with basis coordinates in [0,1)². -/
private def parallelogram (u v : Point) : Set Point :=
  {p | let q := coords u v (embed p); 0 ≤ q.1 ∧ q.1 < 1 ∧ 0 ≤ q.2 ∧ q.2 < 1}

/-- Strictly interior lattice points of the triangle with vertices a, b, c. -/
def interiorPoints (a b c : Point) : Set Point :=
  {p | let q := coords (b - a) (c - a) (embed (p - a)); 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}

/-- Lattice points of the closed triangle with vertices a, b, c. -/
private def closedPoints (a b c : Point) : Set Point :=
  {p | let q := coords (b - a) (c - a) (embed (p - a)); 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- Boundary lattice points of the triangle with vertices a, b, c. -/
def boundaryPoints (a b c : Point) : Set Point :=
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
def edgeContent (u : Point) : ℕ := Int.gcd u.1 u.2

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
def triangle (a b c : Point) : Set (ℝ × ℝ) := convexHull ℝ {embed a, embed b, embed c}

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

/-- A nondegenerate lattice triangle has the indicated Euclidean lattice sets,
finiteness, Pick identity, and gcd boundary count. -/
theorem count_and_geometry {a b c : Point} (h : det (b - a) (c - a) ≠ 0) :
    interiorPoints a b c = embed ⁻¹' interior (triangle a b c) ∧
    boundaryPoints a b c = embed ⁻¹' frontier (triangle a b c) ∧
    ((interiorPoints a b c).Finite ∧ (boundaryPoints a b c).Finite ∧
      (det (b - a) (c - a)).natAbs + 2 =
        2 * (interiorPoints a b c).ncard + (boundaryPoints a b c).ncard) ∧
    (boundaryPoints a b c).ncard =
      edgeContent (b - a) + edgeContent (c - b) + edgeContent (a - c) :=
  ⟨interiorPoints_eq h, boundaryPoints_eq h, count_triangle h, count_boundary h⟩

end D5.S3.Arith.Lattices.LatticeTriangle
