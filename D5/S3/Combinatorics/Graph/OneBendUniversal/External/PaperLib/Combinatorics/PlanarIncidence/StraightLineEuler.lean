/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/PlanarIncidence/StraightLineEuler.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.PlanarIncidence.StraightLineRotation
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.PlanarIncidence.PolygonalWinding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Euler's Formula for Straight-Line Planar Rotation Schemes

This module proves under standard Lean axioms that the canonical counterclockwise angular
`RotationScheme` (`SimpleGraph.geomCCWRotationScheme`) induced by any straight-line planar
drawing of a finite simple graph in `ℂ` is a genus-0 planar map (`SimpleGraph.IsPlanarMap`).

The proof proceeds by strong induction on the number of edges: deleting a bridge preserves
planarity algebraically, while deleting a chord uses a simple cycle in the edge-deleted graph,
edge-midpoint polygonal winding separation (`Complex.exists_pos_polygonalWinding_ne_across_edge`),
and compactly separated ε-offset facial paths to prove that the two darts of the deleted chord
belong to distinct facial cycles.

## Main results

* `SimpleGraph.isPlanarMap_geomCCWRotationScheme`: every straight-line planar drawing of a finite
  graph induces a genus-0 planar map.
-/

universe u

namespace SimpleGraph

public section

private lemma finite_dart {V : Type u} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd)
    (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)

private lemma pos_sub_ne_zero {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {u v : V} (huv : G.Adj u v) :
    pos v - pos u ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ huv.ne (((isStraightLinePlanarDrawing_iff G pos).mp hP).1 h).symm)

private noncomputable def dartArg {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℝ :=
  Complex.arg (pos d.snd - pos d.fst)

/-! ### Offset facial paths and Euler's formula -/

private noncomputable def unitVec {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℂ :=
  (pos d.snd - pos d.fst) / (‖pos d.snd - pos d.fst‖ : ℂ)

private lemma norm_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ‖unitVec pos d‖ = 1 := by
  have hne : pos d.snd - pos d.fst ≠ 0 := pos_sub_ne_zero hP d.adj
  have hpos : 0 < ‖pos d.snd - pos d.fst‖ := norm_pos_iff.mpr hne
  simp only [unitVec, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact div_self hpos.ne'

private lemma unitVec_symm {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) :
    unitVec pos d.symm = -unitVec pos d := by
  change (pos d.fst - pos d.snd) / (‖pos d.fst - pos d.snd‖ : ℂ) = -unitVec pos d
  simp only [unitVec]
  rw [show pos d.fst - pos d.snd = -(pos d.snd - pos d.fst) by ring, norm_neg, neg_div]

private lemma arg_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    Complex.arg (unitVec pos d) = dartArg pos d := by
  have hpos : 0 < ‖pos d.snd - pos d.fst‖ := norm_pos_iff.mpr (pos_sub_ne_zero hP d.adj)
  have hrew : unitVec pos d = ((‖pos d.snd - pos d.fst‖⁻¹ : ℝ) : ℂ) * (pos d.snd - pos d.fst) := by
    simp only [unitVec, Complex.ofReal_inv, div_eq_inv_mul]
  rw [hrew, Complex.arg_real_mul _ (inv_pos.mpr hpos)]
  rfl

private lemma exp_arg_unitVec {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    Complex.exp ((dartArg pos d : ℂ) * Complex.I) = unitVec pos d := by
  have h := Complex.norm_mul_exp_arg_mul_I (unitVec pos d)
  rw [norm_unitVec hP d, arg_unitVec hP d] at h
  simpa using h

private noncomputable def graphLocus {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) : Set ℂ :=
  Set.range pos ∪ ⋃ (d : G.Dart), segment ℝ (pos d.fst) (pos d.snd)

private noncomputable def rightMid {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (ε : ℝ) (d : G.Dart) : ℂ :=
  (pos d.fst + pos d.snd) / 2 - (ε : ℂ) * Complex.I * unitVec pos d

private lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private lemma mem_segment_iff_openSegment_or_endpt {a b z : ℂ} :
    z ∈ segment ℝ a b ↔ z ∈ openSegment ℝ a b ∨ z = a ∨ z = b := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    rcases eq_or_lt_of_le hs with rfl | hs'
    · right; right; simp [show t = 1 by linarith]
    · rcases eq_or_lt_of_le ht with rfl | ht'
      · right; left; simp [show s = 1 by linarith]
      · exact Or.inl ⟨s, t, hs', ht', hst, rfl⟩
  · rintro (h | h | h)
    · exact openSegment_subset_segment ℝ a b h
    · rw [h]; exact left_mem_segment ℝ a b
    · rw [h]; exact right_mem_segment ℝ a b

private lemma exists_pos_forall_of_finite {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i {a b : ℝ}, 0 < a → a ≤ b → P i b → P i a)
    (hex : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · set δ : ℝ := Finset.univ.inf' hne (fun i ↦ (hex i).choose)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun i _ ↦ (hex i).choose_spec.1)
    refine ⟨δ, hδ_pos, fun i ↦ hmono i hδ_pos (Finset.inf'_le _ (Finset.mem_univ i))
      (hex i).choose_spec.2⟩
  · refine ⟨1, one_pos, fun i ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩

private lemma notMem_segment_of_not_endpt {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {v : V} {e : G.Dart}
    (hv1 : v ≠ e.fst) (hv2 : v ≠ e.snd) :
    pos v ∉ segment ℝ (pos e.fst) (pos e.snd) := by
  intro hmem
  rcases mem_segment_iff_openSegment_or_endpt.mp hmem with hopen | (h1 | h2)
  · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 e.adj v hopen
  · exact hv1 (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h1)
  · exact hv2 (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h2)

private lemma segment_eq_of_dart_edge_eq {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    {d e : G.Dart} (h : e.edge = d.edge) :
    segment ℝ (pos e.fst) (pos e.snd) = segment ℝ (pos d.fst) (pos d.snd) := by
  rcases (dart_edge_eq_iff e d).mp h with rfl | rfl
  · rfl
  · exact (segment_symm ℝ (pos d.fst) (pos d.snd)).symm

private lemma trimmed_subset_openSegment {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    {r : ℝ} (hr : 0 < r) {d : G.Dart} (hrL : 4 * r < ‖pos d.snd - pos d.fst‖) :
    segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d) (pos d.snd - (r : ℂ) * unitVec pos d) ⊆
      openSegment ℝ (pos d.fst) (pos d.snd) := by
  set L : ℝ := ‖pos d.snd - pos d.fst‖
  have hL : 0 < L := by linarith
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  set α : ℝ := r / L
  have hα0 : 0 < α := div_pos hr hL
  have hα1 : α < 1 / 4 := by rw [div_lt_iff₀ hL]; linarith
  intro z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  set τ : ℝ := s * α + t * (1 - α)
  have hτ0 : 0 < τ := by nlinarith
  have hτ1 : τ < 1 := by nlinarith
  refine ⟨1 - τ, τ, sub_pos.mpr hτ1, hτ0, by ring, ?_⟩
  have hru : (r : ℂ) * unitVec pos d = (α : ℂ) * (pos d.snd - pos d.fst) := by
    change (r : ℂ) * ((pos d.snd - pos d.fst) / (L : ℂ)) =
      ((r / L : ℝ) : ℂ) * (pos d.snd - pos d.fst)
    rw [Complex.ofReal_div]
    field_simp [hLc]
  simp only [Complex.real_smul, hru, τ]
  push_cast
  have hsc : (s : ℂ) = 1 - (t : ℂ) := by
    have hstc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination hstc
  rw [hsc]
  ring

private lemma im_sub_mul_conj_unitVec_of_mem_segment {a b z : ℂ}
    (hz : z ∈ segment ℝ a b) :
    ((z - a) * starRingEnd ℂ ((b - a) / (‖b - a‖ : ℂ))).im = 0 := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  have hza : s • a + t • b - a = (t : ℂ) * (b - a) := by
    simp only [Complex.real_smul]
    have hstc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination a * hstc
  rw [hza, map_div₀, Complex.conj_ofReal, mul_div_assoc', mul_assoc, Complex.mul_conj]
  have hprod : (t : ℂ) * (Complex.normSq (b - a) : ℂ) / (‖b - a‖ : ℂ) =
      ((t * Complex.normSq (b - a) / ‖b - a‖ : ℝ) : ℂ) := by push_cast; ring
  rw [hprod, Complex.ofReal_im]

private lemma norm_mul_exp_arctan_mul_I {r ε : ℝ} (hr : 0 < r) :
    ((Real.sqrt (r ^ 2 + ε ^ 2) : ℝ) : ℂ) *
        Complex.exp ((Real.arctan (ε / r) : ℂ) * Complex.I) =
      (r : ℂ) + (ε : ℂ) * Complex.I := by
  have hsq_pos : 0 < 1 + (ε / r) ^ 2 := by positivity
  have hsqrt : Real.sqrt (r ^ 2 + ε ^ 2) = r * Real.sqrt (1 + (ε / r) ^ 2) := by
    calc
      Real.sqrt (r ^ 2 + ε ^ 2) = Real.sqrt (r ^ 2 * (1 + (ε / r) ^ 2)) := by
        congr 1; field_simp [hr.ne']
      _ = Real.sqrt (r ^ 2) * Real.sqrt (1 + (ε / r) ^ 2) := Real.sqrt_mul (sq_nonneg r) _
      _ = r * Real.sqrt (1 + (ε / r) ^ 2) := by rw [Real.sqrt_sq hr.le]
  have hsne : Real.sqrt (1 + (ε / r) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan, hsqrt]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    field_simp [hsne]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    field_simp [hsne, hr.ne']

private lemma exists_geom_sep_radius {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) :
    ∃ r > 0,
      (∀ d : G.Dart, 4 * r < ‖pos d.snd - pos d.fst‖) ∧
      (∀ u v : V, u ≠ v → 2 * r < ‖pos u - pos v‖) ∧
      (∀ v : V, ∀ e : G.Dart, v ≠ e.fst → v ≠ e.snd →
        ∀ z ∈ segment ℝ (pos e.fst) (pos e.snd), 2 * r < ‖z - pos v‖) := by
  have : Finite G.Dart := finite_dart G
  have hr_len : ∃ r₁ > 0, ∀ d : G.Dart, 4 * r₁ < ‖pos d.snd - pos d.fst‖ :=
    exists_pos_forall_of_finite (fun _ _ _ _ hle h ↦ by linarith) fun d ↦
      ⟨‖pos d.snd - pos d.fst‖ / 5,
        div_pos (norm_pos_iff.mpr (pos_sub_ne_zero hP d.adj)) (by norm_num),
        by linarith [norm_pos_iff.mpr (pos_sub_ne_zero hP d.adj)]⟩
  have hr_vert : ∃ r₂ > 0, ∀ p : V × V, p.1 ≠ p.2 → 2 * r₂ < ‖pos p.1 - pos p.2‖ :=
    exists_pos_forall_of_finite (fun _ _ _ _ hle h hne ↦ lt_of_le_of_lt (by linarith) (h hne))
      fun p ↦ by
        by_cases hne : p.1 ≠ p.2
        · have hpos : 0 < ‖pos p.1 - pos p.2‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦
              hne (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h)))
          exact ⟨‖pos p.1 - pos p.2‖ / 3, by linarith, fun _ ↦ by linarith⟩
        · exact ⟨1, one_pos, fun h ↦ absurd h hne⟩
  have hr_seg : ∃ r₃ > 0, ∀ p : V × G.Dart, p.1 ≠ p.2.fst → p.1 ≠ p.2.snd →
      ∀ z ∈ segment ℝ (pos p.2.fst) (pos p.2.snd), 2 * r₃ < ‖z - pos p.1‖ :=
    exists_pos_forall_of_finite
      (fun _ _ _ _ hle h h1 h2 z hz ↦ lt_of_le_of_lt (by linarith) (h h1 h2 z hz)) fun p ↦ by
        by_cases h : p.1 ≠ p.2.fst ∧ p.1 ≠ p.2.snd
        · have hnot : pos p.1 ∈ (segment ℝ (pos p.2.fst) (pos p.2.snd))ᶜ :=
            notMem_segment_of_not_endpt hP h.1 h.2
          have hopen : IsOpen (segment ℝ (pos p.2.fst) (pos p.2.snd))ᶜ :=
            (isCompact_segment_complex _ _).isClosed.isOpen_compl
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (pos p.1) hnot
          refine ⟨δ / 3, by linarith, fun _ _ z hz ↦ ?_⟩
          have hge : δ ≤ Dist.dist z (pos p.1) := by
            by_contra hlt
            exact hball (Metric.mem_ball.mpr (lt_of_not_ge hlt)) hz
          rw [dist_eq_norm] at hge
          linarith
        · exact ⟨1, one_pos, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  obtain ⟨r₁, hr₁, hlen⟩ := hr_len
  obtain ⟨r₂, hr₂, hvert⟩ := hr_vert
  obtain ⟨r₃, hr₃, hseg⟩ := hr_seg
  refine ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, fun d ↦ ?_, fun u v hne ↦ ?_,
    fun v e h1 h2 z hz ↦ ?_⟩
  · linarith [min_le_left (min r₁ r₂) r₃, min_le_left r₁ r₂, hlen d]
  · linarith [min_le_left (min r₁ r₂) r₃, min_le_right r₁ r₂, hvert (u, v) hne]
  · linarith [min_le_right (min r₁ r₂) r₃, hseg (v, e) h1 h2 z hz]

private lemma exists_trimmed_off_graphLocus {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {r : ℝ} (hr : 0 < r) (hr_len : ∀ d : G.Dart, 4 * r < ‖pos d.snd - pos d.fst‖) :
    ∃ δ_trim > 0, ∀ {ε : ℝ}, 0 < ε → ε < δ_trim → ∀ d : G.Dart,
      ∀ p ∈ segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d)
          (pos d.snd - (r : ℂ) * unitVec pos d),
        p - (ε : ℂ) * Complex.I * unitVec pos d ∉ graphLocus G pos := by
  have : Finite G.Dart := finite_dart G
  let T : G.Dart → Set ℂ := fun d ↦
    segment ℝ (pos d.fst + (r : ℂ) * unitVec pos d) (pos d.snd - (r : ℂ) * unitVec pos d)
  let Kother : G.Dart → Set ℂ := fun d ↦
    Set.range pos ∪ ⋃ (e : G.Dart) (_ : e.edge ≠ d.edge), segment ℝ (pos e.fst) (pos e.snd)
  have hδ_trim_ex : ∃ δ_trim > 0, ∀ d : G.Dart, Metric.thickening δ_trim (T d) ⊆ (Kother d)ᶜ :=
    exists_pos_forall_of_finite
      (fun d _ _ _ hle h z hz ↦ h (Metric.thickening_mono hle (T d) hz)) fun d ↦ by
        have hK_closed : IsClosed (Kother d) := by
          refine IsClosed.union (Set.finite_range pos).isClosed ?_
          exact isClosed_iUnion_of_finite fun e ↦
            isClosed_iUnion_of_finite fun _ ↦ (isCompact_segment_complex _ _).isClosed
        have hsub : T d ⊆ (Kother d)ᶜ := by
          intro z hz hmem
          have hz_open : z ∈ openSegment ℝ (pos d.fst) (pos d.snd) :=
            trimmed_subset_openSegment hr (hr_len d) hz
          rcases hmem with ⟨v, rfl⟩ | hbi
          · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj v hz_open
          · simp only [Set.mem_iUnion] at hbi
            obtain ⟨e, hene, hze⟩ := hbi
            rcases mem_segment_iff_openSegment_or_endpt.mp hze with hze_open | (rfl | rfl)
            · exact Set.disjoint_left.mp
                (((isStraightLinePlanarDrawing_iff _ _).mp hP).2.2 d.adj e.adj hene.symm)
                hz_open hze_open
            · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj e.fst hz_open
            · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d.adj e.snd hz_open
        exact (isCompact_segment_complex _ _).exists_thickening_subset_open
          hK_closed.isOpen_compl hsub
  obtain ⟨δ_trim, hδ_trim, htrim_thick⟩ := hδ_trim_ex
  refine ⟨δ_trim, hδ_trim, fun {ε} hε hεδ d p hp hmem ↦ ?_⟩
  have hp_open : p ∈ openSegment ℝ (pos d.fst) (pos d.snd) :=
    trimmed_subset_openSegment hr (hr_len d) hp
  set z : ℂ := p - (ε : ℂ) * Complex.I * unitVec pos d
  have hdist : Dist.dist z p < δ_trim := by
    rw [dist_eq_norm]
    have hsub : z - p = -((ε : ℂ) * Complex.I * unitVec pos d) := by simp only [z]; ring
    rw [hsub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le,
      Complex.norm_I, norm_unitVec hP d, mul_one, mul_one]
    exact hεδ
  have hz_notK : z ∉ Kother d :=
    htrim_thick d (Metric.mem_thickening_iff.mpr ⟨p, hp, hdist⟩)
  rcases hmem with hv | hseg_u
  · exact hz_notK (Or.inl hv)
  · simp only [Set.mem_iUnion] at hseg_u
    obtain ⟨e, hze⟩ := hseg_u
    by_cases heq : e.edge = d.edge
    · rw [segment_eq_of_dart_edge_eq heq] at hze
      have him0 : ((z - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = 0 :=
        im_sub_mul_conj_unitVec_of_mem_segment hze
      have hp_seg : p ∈ segment ℝ (pos d.fst) (pos d.snd) :=
        openSegment_subset_segment _ _ _ hp_open
      have him_p : ((p - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = 0 :=
        im_sub_mul_conj_unitVec_of_mem_segment hp_seg
      have him_z : ((z - pos d.fst) * starRingEnd ℂ (unitVec pos d)).im = -ε := by
        have hexp : (z - pos d.fst) * starRingEnd ℂ (unitVec pos d) =
            (p - pos d.fst) * starRingEnd ℂ (unitVec pos d) -
              (ε : ℂ) * Complex.I * (unitVec pos d * starRingEnd ℂ (unitVec pos d)) := by
          simp only [z]; ring
        have huu : unitVec pos d * starRingEnd ℂ (unitVec pos d) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitVec hP d]
          norm_num
        rw [hexp, huu, mul_one, Complex.sub_im, him_p, zero_sub, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      linarith
    · exact hz_notK (Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heq, hze⟩⟩))

private lemma arc_point_notMem_graphLocus {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {r R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 2 * r)
    (hr_vert : ∀ u v : V, u ≠ v → 2 * r < ‖pos u - pos v‖)
    (hr_seg : ∀ v : V, ∀ e : G.Dart, v ≠ e.fst → v ≠ e.snd →
      ∀ z ∈ segment ℝ (pos e.fst) (pos e.snd), 2 * r < ‖z - pos v‖)
    (d : G.Dart) {φ : ℝ}
    (hφ_lo : dartArg pos d.symm < φ)
    (hφ_hi : φ < dartArg pos d.symm +
      (if dartArg pos d.symm < dartArg pos ((geomCCWRotationScheme G pos hP).facePerm d)
       then dartArg pos ((geomCCWRotationScheme G pos hP).facePerm d) - dartArg pos d.symm
       else dartArg pos ((geomCCWRotationScheme G pos hP).facePerm d) + 2 * Real.pi -
         dartArg pos d.symm)) :
    pos d.snd + (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∉ graphLocus G pos := by
  set R := geomCCWRotationScheme G pos hP
  set d' : G.Dart := R.facePerm d
  set b : ℂ := pos d.snd
  set z : ℂ := b + (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hd'fst : d'.fst = d.snd := R.fst_facePerm d
  have hnorm_z : ‖z - b‖ = R₀ := by
    simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  rintro (⟨v, hv⟩ | hseg_u)
  · by_cases hvb : v = d.snd
    · subst hvb
      have : ‖z - b‖ = 0 := by simp [← hv, b]
      linarith
    · have hlt := hr_vert v d.snd hvb
      rw [← hv] at hnorm_z
      linarith
  · simp only [Set.mem_iUnion] at hseg_u
    obtain ⟨e, hze⟩ := hseg_u
    by_cases hinc : d.snd = e.fst ∨ d.snd = e.snd
    · have hex_out : ∃ e' : G.Dart, e'.fst = d.snd ∧ z ∈ segment ℝ b (pos e'.snd) := by
        rcases hinc with h1 | h2
        · exact ⟨e, h1.symm, by simpa [b, h1] using hze⟩
        · exact ⟨e.symm, h2.symm, by rw [segment_symm] at hze; simpa [b, h2] using hze⟩
      obtain ⟨e', he'fst, hze'⟩ := hex_out
      obtain ⟨s, u, _, hu, hsu, hcomb⟩ := hze'
      have hu_pos : 0 < u := by
        refine lt_of_le_of_ne hu (fun hu0 ↦ ?_)
        have hs1 : s = 1 := by linarith
        have hzb : z = b := by rw [← hcomb, hs1, ← hu0]; simp
        rw [hzb, sub_self, norm_zero] at hnorm_z
        linarith
      have hzb_eq : z - b = ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * unitVec pos e' := by
        have hL_pos : 0 < ‖pos e'.snd - pos e'.fst‖ :=
          norm_pos_iff.mpr (pos_sub_ne_zero hP e'.adj)
        have hLb : (‖pos e'.snd - b‖ : ℂ) ≠ 0 := by
          have : ‖pos e'.snd - b‖ = ‖pos e'.snd - pos e'.fst‖ := by simp [b, he'fst]
          rw [this]
          exact Complex.ofReal_ne_zero.mpr hL_pos.ne'
        have hsub : z - b = (u : ℂ) * (pos e'.snd - b) := by
          rw [← hcomb]
          simp only [Complex.real_smul]
          have hsuc : (s : ℂ) + (u : ℂ) = 1 := by exact_mod_cast hsu
          linear_combination b * hsuc
        rw [hsub, unitVec, he'fst]
        change (u : ℂ) * (pos e'.snd - b) =
          ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * ((pos e'.snd - b) / (‖pos e'.snd - b‖ : ℂ))
        push_cast
        field_simp [hLb]
      have hnorm_u : u * ‖pos e'.snd - b‖ = R₀ := by
        have h1 := congrArg norm hzb_eq
        rw [hnorm_z, norm_mul, Complex.norm_real, norm_unitVec hP e', mul_one,
          Real.norm_of_nonneg (mul_nonneg hu_pos.le (norm_nonneg _))] at h1
        exact h1.symm
      have hexp_eq : Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp ((dartArg pos e' : ℂ) * Complex.I) := by
        rw [exp_arg_unitVec hP e']
        have h1 : (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = (R₀ : ℂ) * unitVec pos e' := by
          calc
            (R₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = z - b := by simp only [z]; ring
            _ = ((u * ‖pos e'.snd - b‖ : ℝ) : ℂ) * unitVec pos e' := hzb_eq
            _ = (R₀ : ℂ) * unitVec pos e' := by rw [hnorm_u]
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne') h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hφ_eq : φ = dartArg pos e' + (k : ℝ) * (2 * Real.pi) := by
        have hk' : ((φ - dartArg pos e' - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast at hk ⊢
          linear_combination hk
        have hzero : φ - dartArg pos e' - (k : ℝ) * (2 * Real.pi) = 0 :=
          Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero)
        linarith
      set θ₁ : ℝ := dartArg pos d.symm
      set θ₂ : ℝ := dartArg pos d'
      set θe : ℝ := dartArg pos e'
      have hchar := geomCCWRotationScheme_rot_characterization G pos hP d.symm
      have hadj_e' : G.Adj d.symm.fst e'.snd := by simpa [he'fst] using e'.adj
      have harg_e' : Complex.arg (pos e'.snd - pos d.symm.fst) = θe := by
        simp [θe, dartArg, he'fst]
      have harg_d' : Complex.arg (pos (R.rot d.symm).snd - pos d.symm.fst) = θ₂ := by
        change Complex.arg (pos d'.snd - pos d.snd) = dartArg pos d'
        simp [dartArg, hd'fst]
      have hchar1 : θ₁ < θ₂ → ¬ (θ₁ < θe ∧ θe < θ₂) := fun hlt ↦ by
        have h := hchar.1 (by rwa [harg_d']) e'.snd hadj_e'
        rwa [harg_e', harg_d'] at h
      have hchar2 : θ₂ ≤ θ₁ → ¬ (θ₁ < θe ∨ θe < θ₂) := fun hle ↦ by
        have h := hchar.2 (by rwa [harg_d']) e'.snd hadj_e'
        rwa [harg_e', harg_d'] at h
      have hθe_lo : -Real.pi < θe := Complex.neg_pi_lt_arg _
      have hθe_hi : θe ≤ Real.pi := Complex.arg_le_pi _
      have hθ₁_lo : -Real.pi < θ₁ := Complex.neg_pi_lt_arg _
      have hθ₁_hi : θ₁ ≤ Real.pi := Complex.arg_le_pi _
      have hθ₂_lo : -Real.pi < θ₂ := Complex.neg_pi_lt_arg _
      have hθ₂_hi : θ₂ ≤ Real.pi := Complex.arg_le_pi _
      have hpi : 0 < Real.pi := Real.pi_pos
      by_cases h12 : θ₁ < θ₂
      · simp only [h12, ↓reduceIte] at hφ_hi
        have hk_lt : (k : ℝ) < 1 := by
          have : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
          nlinarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by
          have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
          nlinarith
        have hk0 : k = 0 := by
          have h1 : k < 1 := by exact_mod_cast hk_lt
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at hφ_eq
        exact hchar1 h12 ⟨by linarith, by linarith⟩
      · simp only [h12, ↓reduceIte] at hφ_hi
        have h21 : θ₂ ≤ θ₁ := le_of_not_gt h12
        have hk_lt : (k : ℝ) < 2 := by
          have : (k : ℝ) * (2 * Real.pi) < 4 * Real.pi := by linarith
          nlinarith
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by
          have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
          nlinarith
        have hk_cases : k = 0 ∨ k = 1 := by
          have h1 : k < 2 := by exact_mod_cast hk_lt
          have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          omega
        rcases hk_cases with rfl | rfl
        · simp only [Int.cast_zero, zero_mul, add_zero] at hφ_eq
          exact hchar2 h21 (Or.inl (by linarith))
        · simp only [Int.cast_one, one_mul] at hφ_eq
          exact hchar2 h21 (Or.inr (by linarith))
    · push Not at hinc
      have hgt := hr_seg d.snd e hinc.1 hinc.2 z hze
      linarith

private lemma exists_offset_facial_paths {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    let R := geomCCWRotationScheme G pos hP
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : G.Dart,
      ∃ γ : _root_.Path (rightMid pos ε d) (rightMid pos ε (R.facePerm d)),
        ∀ t, γ t ∉ graphLocus G pos := by
  intro R
  have : Finite G.Dart := finite_dart G
  obtain ⟨r, hr_pos, hr_len, hr_vert, hr_seg⟩ := exists_geom_sep_radius hP
  obtain ⟨δ_trim, hδ_trim, hoff_trim⟩ := exists_trimmed_off_graphLocus hP hr_pos hr_len
  let Δ : G.Dart → ℝ := fun d ↦
    let θ₁ := dartArg pos d.symm
    let θ₂ := dartArg pos (R.facePerm d)
    if θ₁ < θ₂ then θ₂ - θ₁ else θ₂ + 2 * Real.pi - θ₁
  have hΔ_pos : ∀ d : G.Dart, 0 < Δ d := fun d ↦ by
    dsimp only [Δ]
    split_ifs with h
    · linarith
    · have h1 : dartArg pos d.symm ≤ Real.pi := Complex.arg_le_pi _
      have h2 : -Real.pi < dartArg pos (R.facePerm d) := Complex.neg_pi_lt_arg _
      linarith
  have hθ_ex : ∃ θ_min > 0, θ_min < Real.pi / 2 ∧ ∀ d : G.Dart, 2 * θ_min < Δ d := by
    obtain ⟨θ₀, hθ₀, hgap⟩ := exists_pos_forall_of_finite (P := fun d θ ↦ 2 * θ < Δ d)
      (fun _ _ _ _ hle h ↦ lt_of_le_of_lt (by linarith) h)
      (fun d ↦ ⟨Δ d / 3, by linarith [hΔ_pos d], by linarith [hΔ_pos d]⟩)
    refine ⟨min θ₀ (Real.pi / 4), lt_min hθ₀ (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),
      fun d ↦ lt_of_le_of_lt (by linarith [min_le_left θ₀ (Real.pi / 4)]) (hgap d)⟩
  obtain ⟨θ_min, hθ_pos, hθ_lt_half_pi, hθ_gap⟩ := hθ_ex
  have htan_pos : 0 < Real.tan θ_min := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt_half_pi
  set ε₀ : ℝ := min (min δ_trim r) (r * Real.tan θ_min)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hδ_trim hr_pos) (mul_pos hr_pos htan_pos)
  refine ⟨ε₀, hε₀_pos, fun ε hε hε₀ d ↦ ?_⟩
  have hε_trim : ε < δ_trim := lt_of_lt_of_le hε₀ ((min_le_left _ _).trans (min_le_left _ _))
  have hε_r : ε < r := lt_of_lt_of_le hε₀ ((min_le_left _ _).trans (min_le_right _ _))
  have hε_tan : ε < r * Real.tan θ_min := lt_of_lt_of_le hε₀ (min_le_right _ _)
  let d' : G.Dart := R.facePerm d
  have hd'fst : d'.fst = d.snd := R.fst_facePerm d
  have hmid_mem_T : ∀ e : G.Dart,
      (pos e.fst + pos e.snd) / 2 ∈
        segment ℝ (pos e.fst + (r : ℂ) * unitVec pos e)
          (pos e.snd - (r : ℂ) * unitVec pos e) := fun e ↦ by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  set p1_end : ℂ := (pos d.snd - (r : ℂ) * unitVec pos d) - (ε : ℂ) * Complex.I * unitVec pos d
  let γ₁ : _root_.Path (rightMid pos ε d) p1_end :=
    { toFun := fun t ↦
        ((1 - (t : ℝ)) • ((pos d.fst + pos d.snd) / 2) +
          (t : ℝ) • (pos d.snd - (r : ℂ) * unitVec pos d)) -
          (ε : ℂ) * Complex.I * unitVec pos d
      continuous_toFun := by fun_prop
      source' := by simp [rightMid]
      target' := by simp [p1_end] }
  have hγ₁_off : ∀ t, γ₁ t ∉ graphLocus G pos := fun t ↦
    hoff_trim hε hε_trim d _ ((convex_segment _ _) (hmid_mem_T d) (right_mem_segment ℝ _ _)
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  set p3_start : ℂ := (pos d'.fst + (r : ℂ) * unitVec pos d') - (ε : ℂ) * Complex.I * unitVec pos d'
  let γ₃ : _root_.Path p3_start (rightMid pos ε d') :=
    { toFun := fun t ↦
        ((1 - (t : ℝ)) • (pos d'.fst + (r : ℂ) * unitVec pos d') +
          (t : ℝ) • ((pos d'.fst + pos d'.snd) / 2)) -
          (ε : ℂ) * Complex.I * unitVec pos d'
      continuous_toFun := by fun_prop
      source' := by simp [p3_start]
      target' := by simp [rightMid] }
  have hγ₃_off : ∀ t, γ₃ t ∉ graphLocus G pos := fun t ↦
    hoff_trim hε hε_trim d' _ ((convex_segment _ _) (left_mem_segment ℝ _ _) (hmid_mem_T d')
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  set b : ℂ := pos d.snd
  set R₀ : ℝ := Real.sqrt (r ^ 2 + ε ^ 2)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
  have hR₀_lt : R₀ < 2 * r := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
  set α : ℝ := Real.arctan (ε / r)
  have hα_pos : 0 < α := by
    simpa [α, Real.arctan_zero] using Real.arctan_strictMono (div_pos hε hr_pos)
  have hα_lt : α < θ_min := by
    have hdiv : ε / r < Real.tan θ_min := (div_lt_iff₀ hr_pos).mpr (by linarith)
    calc
      α < Real.arctan (Real.tan θ_min) := Real.arctan_strictMono hdiv
      _ = θ_min := Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt_half_pi
  set θ₁ : ℝ := dartArg pos d.symm
  set φ₁ : ℝ := θ₁ + α
  set φ₂ : ℝ := θ₁ + Δ d - α
  have hφ_lt : φ₁ < φ₂ := by linarith [hθ_gap d]
  have hexp_Δ : Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) = unitVec pos d' := by
    dsimp only [Δ, θ₁]
    split_ifs with hlt
    · have : dartArg pos d.symm + (dartArg pos d' - dartArg pos d.symm) = dartArg pos d' := by ring
      rw [this]; exact exp_arg_unitVec hP d'
    · have : dartArg pos d.symm + (dartArg pos d' + 2 * Real.pi - dartArg pos d.symm) =
          dartArg pos d' + 2 * Real.pi := by ring
      rw [this, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simp [Complex.ofReal_mul]
      rw [h2pi, mul_one]
      exact exp_arg_unitVec hP d'
  let γ₂ : _root_.Path p1_end p3_start :=
    { toFun := fun t ↦
        b + (R₀ : ℂ) * Complex.exp (((φ₁ + (t : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by
        change b + (R₀ : ℂ) * Complex.exp (((φ₁ + (0 : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I) =
          p1_end
        rw [zero_mul, add_zero]
        simp only [φ₁, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : (R₀ : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) *
            Complex.exp ((α : ℂ) * Complex.I)) =
            ((R₀ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
              Complex.exp ((θ₁ : ℂ) * Complex.I) := by ring
        rw [h1, norm_mul_exp_arctan_mul_I hr_pos, exp_arg_unitVec hP d.symm, unitVec_symm]
        simp only [p1_end, b]; ring
      target' := by
        change b + (R₀ : ℂ) * Complex.exp (((φ₁ + (1 : ℝ) * (φ₂ - φ₁) : ℝ) : ℂ) * Complex.I) =
          p3_start
        have hsub_eq : φ₁ + (1 : ℝ) * (φ₂ - φ₁) = (θ₁ + Δ d) + (-α) := by
          simp only [φ₁, φ₂]; ring
        rw [hsub_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : (R₀ : ℂ) * (Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) =
            ((R₀ : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((θ₁ + Δ d : ℝ) : ℂ) * Complex.I) := by ring
        have hneg_α : (R₀ : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) - (ε : ℂ) * Complex.I := by
          have hsq : Real.sqrt (r ^ 2 + (-ε) ^ 2) = R₀ := by simp [R₀]
          have h := norm_mul_exp_arctan_mul_I (ε := -ε) hr_pos
          rw [hsq, neg_div, Real.arctan_neg] at h
          simpa [α, sub_eq_add_neg] using h
        rw [h1, hneg_α, hexp_Δ]
        simp only [p3_start, b, hd'fst]; ring }
  have hγ₂_off : ∀ t, γ₂ t ∉ graphLocus G pos := fun t ↦
    arc_point_notMem_graphLocus hP hR₀_pos hR₀_lt hr_vert hr_seg d
      (by
        have hlo : φ₁ ≤ φ₁ + (t : ℝ) * (φ₂ - φ₁) := by nlinarith [t.2.1, hφ_lt]
        change θ₁ < _
        linarith)
      (by
        have hhi : φ₁ + (t : ℝ) * (φ₂ - φ₁) ≤ φ₂ := by nlinarith [t.2.2, hφ_lt]
        change _ < θ₁ + Δ d
        linarith)
  refine ⟨(γ₁.trans γ₂).trans γ₃, fun t ↦ ?_⟩
  simp only [_root_.Path.trans_apply]
  split_ifs
  · exact hγ₁_off _
  · exact hγ₂_off _
  · exact hγ₃_off _

private lemma isPlanarMap_of_deleteEdgeDart_bridge {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (d₁ : G.Dart)
    (hP : IsPlanarMap (R.deleteEdgeDart d₁))
    (hbr : ¬ (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    IsPlanarMap R := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).1 (R.sameCycle_of_not_reachable_deleteEdge d₁ hbr)
  have hC := (compCount_deleteEdgeDart d₁).2 hbr
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card (G.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (G.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount G : ℤ)
  omega

private lemma isPlanarMap_of_deleteEdgeDart_chord {V : Type u} [Finite V] {G : SimpleGraph V}
    {R : G.RotationScheme} (d₁ : G.Dart)
    (hP : IsPlanarMap (R.deleteEdgeDart d₁))
    (hreach : (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd)
    (hnot : ¬ R.facePerm.SameCycle d₁ d₁.symm) :
    IsPlanarMap R := by
  have hE := card_edgeSet_deleteEdgeDart d₁
  have hF := (R.faceCount_deleteEdgeDart d₁).2 hnot
  have hC := (compCount_deleteEdgeDart d₁).1 hreach
  rw [isPlanarMap_iff] at hP ⊢
  change (Nat.card V : ℤ) - (Nat.card (G.deleteEdges {d₁.edge}).edgeSet : ℤ) +
      ((R.deleteEdgeDart d₁).faceCount : ℤ) =
    2 * (compCount (G.deleteEdges {d₁.edge}) : ℤ) at hP
  change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
    2 * (compCount G : ℤ)
  omega

private lemma not_sameCycle_facePerm_of_reachable_deleteEdge {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d₁ : G.Dart)
    (hreach : (G.deleteEdges {d₁.edge}).Reachable d₁.fst d₁.snd) :
    ¬ (geomCCWRotationScheme G pos hP).facePerm.SameCycle d₁ d₁.symm := by
  set R := geomCCWRotationScheme G pos hP
  set H := G.deleteEdges {d₁.edge}
  obtain ⟨p, _⟩ := hreach.exists_isPath
  have hlen_ge : 2 ≤ p.length := by
    by_contra hlt
    have hcases : p.length = 0 ∨ p.length = 1 := by omega
    rcases hcases with h0 | h1
    · have heq : d₁.fst = d₁.snd := by
        have h1 := p.getVert_zero
        have h2 := p.getVert_length
        rw [h0] at h2
        exact h1.symm.trans h2
      exact d₁.adj.ne heq
    · have hadj : H.Adj d₁.fst d₁.snd := by
        have h := p.adj_getVert_succ (show 0 < p.length by omega)
        rw [p.getVert_zero, show (0 + 1 : ℕ) = p.length by omega, p.getVert_length] at h
        exact h
      exact (deleteEdges_adj.mp hadj).2 (Set.mem_singleton _)
  set k : ℕ := p.length + 1
  have : NeZero k := ⟨by omega⟩
  let vSeq : Fin k → V := fun i ↦ p.getVert i.val
  let w : Fin k → ℂ := fun i ↦ pos (vSeq i)
  let i₀ : Fin k := ⟨p.length, Nat.lt_succ_self _⟩
  have hi₀_succ : i₀ + 1 = 0 := by
    ext
    simp [i₀, Fin.val_add, k]
  have hw_i₀ : w i₀ = pos d₁.snd := by
    simp [w, vSeq, i₀, p.getVert_length]
  have hw_i₀_succ : w (i₀ + 1) = pos d₁.fst := by
    simp [hi₀_succ, w, vSeq, p.getVert_zero]
  have hedge_H : ∀ i : Fin k, i ≠ i₀ → H.Adj (vSeq i) (vSeq (i + 1)) := by
    intro i hi
    have hilt : i.val < p.length := by
      have hle : i.val ≤ p.length := Nat.lt_succ_iff.mp i.isLt
      exact lt_of_le_of_ne hle (fun heq ↦ hi (Fin.ext heq))
    have hval : (i + 1).val = i.val + 1 := by
      have hk1 : 1 < k := by omega
      have h1 : (1 : Fin k).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hk1
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
    change H.Adj (p.getVert i.val) (p.getVert (i + 1).val)
    rw [hval]
    exact p.adj_getVert_succ hilt
  have hpoly_sub : Complex.polygonLocus w ⊆ graphLocus G pos := by
    intro z hz
    obtain ⟨i, hzi⟩ := (Complex.mem_polygonLocus_iff w).mp hz
    refine Or.inr (Set.mem_iUnion.mpr ?_)
    by_cases hi : i = i₀
    · subst hi
      rw [hw_i₀, hw_i₀_succ] at hzi
      exact ⟨d₁.symm, hzi⟩
    · have hadj : G.Adj (vSeq i) (vSeq (i + 1)) :=
        SimpleGraph.deleteEdges_le {d₁.edge} (hedge_H i hi)
      exact ⟨⟨(vSeq i, vSeq (i + 1)), hadj⟩, hzi⟩
  have hmid : ∀ i : Fin k, i ≠ i₀ →
      (w i₀ + w (i₀ + 1)) / 2 ∉ segment ℝ (w i) (w (i + 1)) := by
    intro i hi hmem
    have hHadj := hedge_H i hi
    have hGadj : G.Adj (vSeq i) (vSeq (i + 1)) := (deleteEdges_adj.mp hHadj).1
    have hedgene : s(vSeq i, vSeq (i + 1)) ≠ d₁.edge := by
      simpa using (deleteEdges_adj.mp hHadj).2
    have hmid_open : (w i₀ + w (i₀ + 1)) / 2 ∈ openSegment ℝ (pos d₁.fst) (pos d₁.snd) := by
      rw [hw_i₀, hw_i₀_succ]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rcases mem_segment_iff_openSegment_or_endpt.mp hmem with hopen | (h1 | h2)
    · exact Set.disjoint_left.mp
        (((isStraightLinePlanarDrawing_iff _ _).mp hP).2.2 d₁.adj hGadj hedgene.symm)
        hmid_open hopen
    · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d₁.adj (vSeq i)
        (by change w i ∈ _; rw [← h1]; exact hmid_open)
    · exact ((isStraightLinePlanarDrawing_iff _ _).mp hP).2.1 d₁.adj (vSeq (i + 1))
        (by change w (i + 1) ∈ _; rw [← h2]; exact hmid_open)
  have hne_i₀ : w i₀ ≠ w (i₀ + 1) := by
    rw [hw_i₀, hw_i₀_succ]
    exact fun h ↦ d₁.adj.ne.symm (((isStraightLinePlanarDrawing_iff _ _).mp hP).1 h)
  obtain ⟨δ₁, hδ₁, hsep⟩ := Complex.exists_pos_polygonalWinding_ne_across_edge w i₀ hne_i₀ hmid
  obtain ⟨ε₀, hε₀, hpaths⟩ := exists_offset_facial_paths G pos hP
  set ε : ℝ := min (δ₁ / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ₁) (half_pos hε₀)
  have hε_lt₁ : ε < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
  have hwind_step : ∀ d : G.Dart,
      Complex.polygonalWinding w (rightMid pos ε (R.facePerm d)) =
        Complex.polygonalWinding w (rightMid pos ε d) := fun d ↦ by
    obtain ⟨γ, hγ⟩ := hpaths ε hε_pos hε_lt₀ d
    exact (Complex.polygonalWinding_eq_of_path w γ (fun t ht ↦ hγ t (hpoly_sub ht))).symm
  have hwind_zpow : ∀ n : ℤ,
      Complex.polygonalWinding w (rightMid pos ε ((R.facePerm ^ n) d₁)) =
        Complex.polygonalWinding w (rightMid pos ε d₁) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hwind_step, ih]
    | pred k ih =>
      have hback : R.facePerm ((R.facePerm ^ (-(k : ℤ) - 1)) d₁) =
        (R.facePerm ^ (-(k : ℤ))) d₁ := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      rw [← hwind_step ((R.facePerm ^ (-(k : ℤ) - 1)) d₁), hback, ih]
  intro hsc
  obtain ⟨n, hn⟩ := hsc
  have heq : Complex.polygonalWinding w (rightMid pos ε d₁.symm) =
      Complex.polygonalWinding w (rightMid pos ε d₁) := by
    rw [← hn]; exact hwind_zpow n
  have hne := (hsep ε hε_pos hε_lt₁).2.2
  have hzPos : (w i₀ + w (i₀ + 1)) / 2 + (ε : ℂ) * Complex.I *
      ((w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)) = rightMid pos ε d₁ := by
    rw [hw_i₀, hw_i₀_succ]
    have hu : (pos d₁.fst - pos d₁.snd) / (‖pos d₁.fst - pos d₁.snd‖ : ℂ) = -unitVec pos d₁ := by
      simpa [unitVec] using unitVec_symm pos d₁
    rw [hu]
    simp only [rightMid]; ring
  have hzNeg : (w i₀ + w (i₀ + 1)) / 2 - (ε : ℂ) * Complex.I *
      ((w (i₀ + 1) - w i₀) / (‖w (i₀ + 1) - w i₀‖ : ℂ)) = rightMid pos ε d₁.symm := by
    rw [hw_i₀, hw_i₀_succ]
    rfl
  rw [hzPos, hzNeg] at hne
  exact hne heq.symm

/-- Euler's formula for straight-line planar drawings: the canonical counterclockwise angular
rotation scheme of any finite straight-line planar graph in `ℂ` is a genus-0 planar map. -/
theorem isPlanarMap_geomCCWRotationScheme {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    IsPlanarMap (geomCCWRotationScheme G pos hP) := by
  suffices h : ∀ n : ℕ, ∀ (G : SimpleGraph V) (hP : G.IsStraightLinePlanarDrawing pos),
      Nat.card G.edgeSet = n → IsPlanarMap (geomCCWRotationScheme G pos hP) from
    h (Nat.card G.edgeSet) G hP rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hP hcard
    by_cases hempty : G.edgeSet = ∅
    · have hGbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have hmem : s(u, v) ∈ G.edgeSet := huv
        rw [hempty] at hmem
        exact hmem
      have he : G ≃g (⊥ : SimpleGraph V) := isoOfEq hGbot
      exact (he.isPlanarMap_mapRotationScheme).mp
        (isPlanarMap_bot (he.mapRotationScheme (geomCCWRotationScheme G pos hP)))
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      rcases e with ⟨u, v⟩
      let d₁ : G.Dart := ⟨(u, v), he⟩
      set H : SimpleGraph V := G.deleteEdges {d₁.edge}
      have hHlt : Nat.card H.edgeSet < n := by
        have hcardH : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := card_edgeSet_deleteEdgeDart d₁
        omega
      have hIH : IsPlanarMap (geomCCWRotationScheme H pos
          (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge}))) :=
        ih (Nat.card H.edgeSet) hHlt H (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge})) rfl
      rw [← geomCCWRotationScheme_deleteEdgeDart G pos hP d₁] at hIH
      by_cases hreach : H.Reachable d₁.fst d₁.snd
      · exact isPlanarMap_of_deleteEdgeDart_chord d₁ hIH hreach
          (not_sameCycle_facePerm_of_reachable_deleteEdge hP d₁ hreach)
      · exact isPlanarMap_of_deleteEdgeDart_bridge d₁ hIH hreach

end

end SimpleGraph
