/- GID: D5/S0/Certificates/Geometry/WhiddenQuestion11Refutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Geometry/WhiddenQuestion11Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Combination, mathlib/module/Mathlib.Topology.MetricSpace.Pseudo.Pi]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Geometry/WhiddenQuestion11Refutation.claim; result=D5/S0/Certificates/Geometry/WhiddenQuestion11Refutation.result; claim=D5/S0/Certificates/Geometry/WhiddenQuestion11Refutation.claim
   digest: A hollow integral midpoint in dimension six refutes Whidden Question 1.1. -/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped BigOperators

namespace WhiddenQuestion11Refutation
noncomputable section

private abbrev Space (d : ℕ) := Fin d → ℝ

private def lattice {d : ℕ} (v : Fin d → ℤ) : Space d := fun i => (v i : ℝ)

private def IntegralPolytope {d : ℕ} (P : Set (Space d)) : Prop :=
  ∃ V : Set (Fin d → ℤ), V.Finite ∧ V.Nonempty ∧ P = convexHull ℝ (lattice '' V)

private def InteriorLattice {d : ℕ} (P : Set (Space d)) : Prop :=
  ∃ v : Fin d → ℤ, lattice v ∈ interior P

private def mix {s d : ℕ} (w : Fin s → ℝ) (P : Fin s → Set (Space d)) : Set (Space d) :=
  {p | ∃ x : Fin s → Space d, (∀ i, x i ∈ P i) ∧ ∑ i, w i • x i = p}

/-- The universal assertion in Whidden, arXiv:2612.21284v1, Question 1.1. -/
def claim : Prop :=
  ∀ (d s : ℕ), 0 < s → ∀ (w : Fin s → ℝ) (P : Fin s → Set (Space d)),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (∑ i, w i = 1) →
    (∀ i, IntegralPolytope (P i) ∧ InteriorLattice (P i)) →
    IntegralPolytope (mix w P) → InteriorLattice (mix w P)

/-- Coordinates are ordered as `(t,z,x₁,x₂,y₁,y₂)`. -/
private def Q (a : ℝ) : Set (Space 6) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ p 0 ≤ 2 * p 1 ∧ 2 * p 1 ≤ p 0 + 2 ∧
    0 ≤ p 2 ∧ 0 ≤ p 3 ∧ 0 ≤ p 4 ∧ 0 ≤ p 5 ∧
    p 2 + p 3 ≤ p 0 + a ∧ p 4 + p 5 ≤ 6 - p 0 - a}

private abbrev p0 := Q 0
private abbrev p1 := Q 1
private abbrev p2 := Q 2

private theorem convex_Q (a : ℝ) : Convex ℝ (Q a) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨hx0, hx4, hxzl, hxzu, hxx1, hxx2, hxy1, hxy2, hxx, hxy⟩ := hx
  obtain ⟨hy0, hy4, hyzl, hyzu, hyx1, hyx2, hyy1, hyy2, hyx, hyy⟩ := hy
  simp only [Q, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals nlinarith only [
    mul_nonneg hu hx0, mul_nonneg hv hy0,
    mul_nonneg hu (sub_nonneg.mpr hx4), mul_nonneg hv (sub_nonneg.mpr hy4),
    mul_nonneg hu (sub_nonneg.mpr hxzl), mul_nonneg hv (sub_nonneg.mpr hyzl),
    mul_nonneg hu (sub_nonneg.mpr hxzu), mul_nonneg hv (sub_nonneg.mpr hyzu),
    mul_nonneg hu hxx1, mul_nonneg hv hyx1, mul_nonneg hu hxx2, mul_nonneg hv hyx2,
    mul_nonneg hu hxy1, mul_nonneg hv hyy1, mul_nonneg hu hxy2, mul_nonneg hv hyy2,
    mul_nonneg hu (sub_nonneg.mpr hxx), mul_nonneg hv (sub_nonneg.mpr hyx),
    mul_nonneg hu (sub_nonneg.mpr hxy), mul_nonneg hv (sub_nonneg.mpr hyy),
    congrArg (fun k : ℝ => k * (4 : ℝ)) huv,
    congrArg (fun k : ℝ => k * (2 : ℝ)) huv,
    congrArg (fun k : ℝ => k * a) huv,
    congrArg (fun k : ℝ => k * (6 - a)) huv]

private abbrev Parameters := (Fin 2 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

private def basis (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

private def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}

private theorem basis_mem {n : ℕ} (i : Fin n) : basis n i ∈ simplex n := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [basis, h]
  · change ∑ j, basis n i j = 1
    simp [basis, Pi.single_apply]

private theorem simplex_hull (n : ℕ) :
    convexHull ℝ (range (basis n)) = simplex n := by
  apply Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      exact basis_mem i
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      change ∑ i, (a * x i + b * y i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
      simpa using hab
  · intro u hu
    refine mem_convexHull_of_exists_fintype u (basis n) hu.1 hu.2 (fun i => mem_range_self i) ?_
    ext i
    simp [Finset.sum_apply, basis, Pi.single_apply]

private def simplexProduct : Set Parameters :=
  simplex 2 ×ˢ (simplex 3 ×ˢ simplex 3)

/-- At height `t`, the section is parametrized by three simplices on 2, 3, and 3 vertices. -/
private def sectionLinear (a t : ℝ) : Parameters →ₗ[ℝ] Space 6 where
  toFun u := ![0, u.1 1, (t+a) * u.2.1 1, (t+a) * u.2.1 2,
               (6-t-a) * u.2.2 1, (6-t-a) * u.2.2 2]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private def sectionPoint (a t : ℝ) : Parameters →ᵃ[ℝ] Space 6 where
  toFun u := ![t, t/2 + u.1 1, (t+a) * u.2.1 1, (t+a) * u.2.1 2,
               (6-t-a) * u.2.2 1, (6-t-a) * u.2.2 2]
  linear := sectionLinear a t
  map_vadd' u v := by
    ext i
    fin_cases i <;> simp [sectionLinear, vadd_eq_add, Pi.add_apply,
      Prod.fst_add, Prod.snd_add] <;> ring

private theorem section_apply (a t : ℝ) (u : Parameters) :
    sectionPoint a t u =
      ![t, t/2 + u.1 1, (t+a) * u.2.1 1, (t+a) * u.2.1 2,
               (6-t-a) * u.2.2 1, (6-t-a) * u.2.2 2] := rfl

private theorem normalized {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ r) :
    ∃ u ∈ simplex 3, r * u 1 = x ∧ r * u 2 = y := by
  rcases hr.eq_or_lt with rfl | hr
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    exact ⟨basis 3 0, basis_mem 0, by simp [hx', hy']⟩
  · refine ⟨![(r-x-y)/r, x/r, y/r], ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> apply div_nonneg _ hr.le <;> linarith
    · simp [Fin.sum_univ_three]
      field_simp
      ring
    · simp
      field_simp
    · simp
      field_simp

private theorem section_mem {a t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4)
    (hr : 0 ≤ t+a) (hs : 0 ≤ 6-t-a) {u : Parameters} (hu : u ∈ simplexProduct) :
    sectionPoint a t u ∈ Q a := by
  rcases hu with ⟨⟨hw, hws⟩, ⟨hx, hxs⟩, ⟨hy, hys⟩⟩
  simp only [Fin.sum_univ_two] at hws
  simp only [Fin.sum_univ_three] at hxs hys
  simp [section_apply, Q]
  refine ⟨ht0, ht4, ?_, ?_, mul_nonneg hr (hx 1), mul_nonneg hr (hx 2),
    mul_nonneg hs (hy 1), mul_nonneg hs (hy 2), ?_, ?_⟩
  · linarith [hw 1]
  · linarith [hw 0]
  · nlinarith only [mul_nonneg hr (hx 0), congrArg (fun k : ℝ => (t+a)*k) hxs]
  · nlinarith only [mul_nonneg hs (hy 0), congrArg (fun k : ℝ => (6-t-a)*k) hys]

private theorem section_rep {a : ℝ} {p : Space 6} (hp : p ∈ Q a) :
    ∃ u ∈ simplexProduct, sectionPoint a (p 0) u = p := by
  obtain ⟨_, _, hzl, hzu, hx1, hx2, hy1, hy2, hx, hy⟩ := hp
  obtain ⟨x, hxS, hxe1, hxe2⟩ := normalized (by linarith) hx1 hx2 hx
  obtain ⟨y, hyS, hye1, hye2⟩ := normalized (by linarith) hy1 hy2 hy
  let z := p 1 - p 0 / 2
  have hz : ![1-z, z] ∈ simplex 2 := by
    constructor
    · intro i
      fin_cases i <;> simp [z] <;> linarith
    · simp [Fin.sum_univ_two]
  refine ⟨(![1-z,z], x, y), ⟨hz, hxS, hyS⟩, ?_⟩
  ext i
  fin_cases i <;> simp [section_apply, z, hxe1, hxe2, hye1, hye2]

private theorem section_interpolate (a t : ℝ) (u : Parameters) :
    (1-t/4) • sectionPoint a 0 u + (t/4) • sectionPoint a 4 u = sectionPoint a t u := by
  ext i
  fin_cases i <;> simp [section_apply, Pi.add_apply, smul_eq_mul] <;> ring

private abbrev VertexIndex := Fin 2 × Fin 2 × Fin 3 × Fin 3

private def vertex (a : ℤ) (k : VertexIndex) : Fin 6 → ℤ :=
  let t : ℤ := 4 * (k.1.val : ℤ)
  let z : ℤ := 2 * (k.1.val : ℤ) + (if k.2.1 = 1 then 1 else 0)
  ![t, z, (t+a) * (if k.2.2.1 = 1 then 1 else 0),
    (t+a) * (if k.2.2.1 = 2 then 1 else 0),
    (6-t-a) * (if k.2.2.2 = 1 then 1 else 0),
    (6-t-a) * (if k.2.2.2 = 2 then 1 else 0)]

private theorem vertex_cast (a : ℤ) (k : VertexIndex) :
    lattice (vertex a k) =
      sectionPoint a (4 * (k.1.val : ℝ))
        (basis 2 k.2.1, basis 3 k.2.2.1, basis 3 k.2.2.2) := by
  ext i
  fin_cases i <;>
    simp [lattice, vertex, section_apply, basis, Pi.single_apply, eq_comm]
  all_goals ring

private theorem end_section_hull (a : ℤ) (e : Fin 2) {u : Parameters}
    (hu : u ∈ simplexProduct) :
    sectionPoint a (4 * (e.val : ℝ)) u ∈ convexHull ℝ (lattice '' range (vertex a)) := by
  let B := range (basis 2) ×ˢ (range (basis 3) ×ˢ range (basis 3))
  have hB : convexHull ℝ B = simplexProduct := by
    simp only [B, simplexProduct, convexHull_prod, simplex_hull]
  have hImage : sectionPoint a (4 * (e.val : ℝ)) '' B ⊆ lattice '' range (vertex a) := by
    rintro _ ⟨⟨z, x, y⟩, ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩, rfl⟩
    exact ⟨vertex a (e, i, j, k), ⟨(e, i, j, k), rfl⟩, vertex_cast a (e, i, j, k)⟩
  apply convexHull_mono hImage
  rw [← AffineMap.image_convexHull, hB]
  exact ⟨u, hu, rfl⟩

/-- The integer generators lie on the two end sections. Their hull contains every
intermediate section by interpolation with the same simplex parameters. -/
private theorem integral_Q (a : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 2) : IntegralPolytope (Q a) := by
  let V := range (vertex a)
  refine ⟨V, finite_range _, ⟨vertex a (0, 0, 0, 0), ⟨(0, 0, 0, 0), rfl⟩⟩, ?_⟩
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haR' : (a : ℝ) ≤ 2 := by exact_mod_cast ha'
  apply Subset.antisymm
  · intro p hp
    obtain ⟨u, hu, hpu⟩ := section_rep hp
    have h0 : 0 ≤ p 0 := hp.1
    have h4 : p 0 ≤ 4 := hp.2.1
    have hleft : sectionPoint a 0 u ∈ convexHull ℝ (lattice '' V) := by
      simpa [V] using end_section_hull a 0 hu
    have hright : sectionPoint a 4 u ∈ convexHull ℝ (lattice '' V) := by
      simpa [V] using end_section_hull a 1 hu
    rw [← hpu, ← section_interpolate]
    exact convex_convexHull ℝ _ hleft hright (by linarith) (by linarith) (by ring)
  · apply convexHull_min _ (convex_Q _)
    rintro _ ⟨v, ⟨k, rfl⟩, rfl⟩
    rw [vertex_cast]
    have ht0 : 0 ≤ 4 * (k.1.val : ℝ) := by positivity
    have hv : (k.1.val : ℝ) ≤ 1 := by
      exact_mod_cast (show k.1.val ≤ 1 by omega)
    apply section_mem ht0 (by linarith) (by linarith) (by linarith)
    exact ⟨basis_mem _, basis_mem _, basis_mem _⟩

private theorem section_midpoint (t : ℝ) (u : Parameters) :
    (1/2 : ℝ) • sectionPoint 0 t u + (1/2 : ℝ) • sectionPoint 2 t u =
      sectionPoint 1 t u := by
  ext i
  fin_cases i <;> simp [section_apply, Pi.add_apply, smul_eq_mul] <;> ring

private def twoWeights : Fin 2 → ℝ := fun _ => 1/2

private def twoPolytopes : Fin 2 → Set (Space 6) := ![p0, p2]

private theorem mem_midpoint {p : Space 6} :
    p ∈ mix twoWeights twoPolytopes ↔
      ∃ x ∈ p0, ∃ y ∈ p2, (1/2 : ℝ) • x + (1/2 : ℝ) • y = p := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x 0, hx 0, x 1, hx 1, by simpa [Fin.sum_univ_two, twoWeights] using he⟩
  · rintro ⟨x, hx, y, hy, he⟩
    refine ⟨![x,y], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · simpa [Fin.sum_univ_two, twoWeights] using he

private theorem midpoint_eq : mix twoWeights twoPolytopes = p1 := by
  ext p
  rw [mem_midpoint]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hx0, hx4, hxzl, hxzu, hxx1, hxx2, hxy1, hxy2, hxx, hxy⟩ := hx
    obtain ⟨hy0, hy4, hyzl, hyzu, hyx1, hyx2, hyy1, hyy2, hyx, hyy⟩ := hy
    simp only [p1, Q, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · intro hp
    obtain ⟨u, hu, hpu⟩ := section_rep hp
    have h0 : 0 ≤ p 0 := hp.1
    have h4 : p 0 ≤ 4 := hp.2.1
    refine ⟨sectionPoint 0 (p 0) u, section_mem h0 h4 (by linarith) (by linarith) hu,
      sectionPoint 2 (p 0) u, section_mem h0 h4 (by linarith) (by linarith) hu, ?_⟩
    exact (section_midpoint (p 0) u).trans hpu

private def center (a : ℝ) : Space 6 := ![3-a, (4-a)/2, 1, 1, 1, 1]

/-- A uniform positive-radius ball in the ambient product metric lies in the polytope. -/
private theorem ball_center_subset {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    Metric.ball (center a) (1/4) ⊆ Q a := by
  intro p hp
  have hdist := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1/4)).mp (Metric.mem_ball.mp hp)
  have near (i : Fin 6) := abs_lt.mp (by rw [← Real.dist_eq]; exact hdist i)
  have h0 := near 0
  have h1 := near 1
  have h2 := near 2
  have h3 := near 3
  have h4 := near 4
  have h5 := near 5
  simp [center] at h0 h1 h2 h3 h4 h5
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rcases h0 with ⟨h0l, h0u⟩
  rcases h1 with ⟨h1l, h1u⟩
  rcases h2 with ⟨h2l, h2u⟩
  rcases h3 with ⟨h3l, h3u⟩
  rcases h4 with ⟨h4l, h4u⟩
  rcases h5 with ⟨h5l, h5u⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private theorem center_interior {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    center a ∈ interior (Q a) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  exact ⟨1/4, by norm_num, ball_center_subset ha ha'⟩

private theorem perturb {a : ℝ} {p : Space 6} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball p ε ⊆ Q a) (i : Fin 6) {δ : ℝ} (hδ : |δ| < ε) :
    p + Pi.single i δ ∈ Q a := by
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  rw [Real.dist_eq, Pi.add_apply, add_sub_cancel_left]
  by_cases hij : j = i
  · subst j
    simpa only [Pi.single_eq_same] using hδ
  · simpa only [Pi.single_eq_of_ne hij, abs_zero] using hε

private theorem interior_inequalities {a : ℝ} {p : Space 6} (hp : p ∈ interior (Q a)) :
    p 0 < 2 * p 1 ∧ 2 * p 1 < p 0 + 2 ∧
    0 < p 2 ∧ 0 < p 3 ∧ 0 < p 4 ∧ 0 < p 5 ∧
    p 2 + p 3 < p 0 + a ∧ p 4 + p 5 < 6 - p 0 - a := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hplus : |ε/2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have hminus : |-(ε/2)| < ε := by simpa using hplus
  have zlo := (perturb hε hball 1 hminus).2.2.1
  have zhi := (perturb hε hball 1 hplus).2.2.2.1
  have x1 := (perturb hε hball 2 hminus).2.2.2.2.1
  have x2 := (perturb hε hball 3 hminus).2.2.2.2.2.1
  have y1 := (perturb hε hball 4 hminus).2.2.2.2.2.2.1
  have y2 := (perturb hε hball 5 hminus).2.2.2.2.2.2.2.1
  have sx := (perturb hε hball 2 hplus).2.2.2.2.2.2.2.2.1
  have sy := (perturb hε hball 4 hplus).2.2.2.2.2.2.2.2.2
  norm_num [Pi.add_apply, Pi.single_apply] at zlo zhi x1 x2 y1 y2 sx sy
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

private theorem lattice_interior_arithmetic {a : ℤ} {v : Fin 6 → ℤ}
    (hv : lattice v ∈ interior (Q (a : ℝ))) :
    v 0 + a = 3 ∧ 2 * v 1 = v 0 + 1 ∧ v 2 = 1 ∧ v 3 = 1 ∧ v 4 = 1 ∧ v 5 = 1 := by
  obtain ⟨hzl, hzu, hx1, hx2, hy1, hy2, hx, hy⟩ := interior_inequalities hv
  simp only [lattice] at hzl hzu hx1 hx2 hy1 hy2 hx hy
  have zlo : v 0 < 2 * v 1 := by exact_mod_cast hzl
  have zhi : 2 * v 1 < v 0 + 2 := by exact_mod_cast hzu
  have x1 : 0 < v 2 := by exact_mod_cast hx1
  have x2 : 0 < v 3 := by exact_mod_cast hx2
  have y1 : 0 < v 4 := by exact_mod_cast hy1
  have y2 : 0 < v 5 := by exact_mod_cast hy2
  have sx : v 2 + v 3 < v 0 + a := by exact_mod_cast hx
  have sy : v 4 + v 5 < 6 - v 0 - a := by exact_mod_cast hy
  omega

private theorem p1_hollow : ¬ InteriorLattice p1 := by
  rintro ⟨v, hv⟩
  obtain ⟨ht, hz, _⟩ := lattice_interior_arithmetic (a := 1) (by simpa using hv)
  omega

private theorem p0_witness : lattice ![3,2,1,1,1,1] ∈ interior p0 := by
  have h := center_interior (a := 0) (by norm_num) (by norm_num)
  convert h using 1
  ext i
  fin_cases i <;> norm_num [lattice, center]

private theorem p2_witness : lattice ![1,1,1,1,1,1] ∈ interior p2 := by
  have h := center_interior (a := 2) (by norm_num) (by norm_num)
  convert h using 1
  ext i
  fin_cases i <;> norm_num [lattice, center]

private theorem p0_interior_lattice : InteriorLattice p0 := ⟨_, p0_witness⟩

private theorem p2_interior_lattice : InteriorLattice p2 := ⟨_, p2_witness⟩

/-- An integral Minkowski midpoint of two integral polytopes can be hollow. -/
theorem result : Not claim := by
  intro h
  have hi : ∀ i, IntegralPolytope (twoPolytopes i) ∧ InteriorLattice (twoPolytopes i) := by
    intro i
    fin_cases i
    · change IntegralPolytope p0 ∧ InteriorLattice p0
      exact ⟨by simpa using integral_Q 0 (by omega) (by omega), p0_interior_lattice⟩
    · change IntegralPolytope p2 ∧ InteriorLattice p2
      exact ⟨by simpa using integral_Q 2 (by omega) (by omega), p2_interior_lattice⟩
  have hm : IntegralPolytope (mix twoWeights twoPolytopes) := by
    rw [midpoint_eq]
    simpa using integral_Q 1 (by omega) (by omega)
  have hc := h 6 2 (by omega) twoWeights twoPolytopes
    (by intro i; norm_num [twoWeights]) (by norm_num [Fin.sum_univ_two, twoWeights]) hi hm
  exact p1_hollow (midpoint_eq ▸ hc)


end
end WhiddenQuestion11Refutation
