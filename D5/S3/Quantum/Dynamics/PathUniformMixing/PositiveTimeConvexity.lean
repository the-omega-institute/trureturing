/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveTimeConvexity
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/PositiveTimeConvexity
   mirror-E: none(waiver:symbolic-convex-transfer)
   anchors: []
   utility: none
   digest: Exact positive-time laws for stretched moments in a finite-dimensional orbit. -/

module

public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Exact finite laws from an intrinsic-interior point and a stretched moment vector. -/

open Set
open scoped BigOperators

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity

public theorem intrinsicInterior_closure_convex_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) :
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C := by
  have hA : affineSpan ℝ (closure C) = affineSpan ℝ C :=
    le_antisymm
      (affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ C)
        (affineSpan ℝ C).closed_of_finiteDimensional))
      (affineSpan_mono ℝ subset_closure)
  have hcl : ((↑) : affineSpan ℝ C → E) ⁻¹' closure C =
      closure (((↑) : affineSpan ℝ C → E) ⁻¹' C) := by
    have hc : intrinsicClosure ℝ C = closure C := intrinsicClosure_eq_closure ℝ C
    rw [← hc, intrinsicClosure, preimage_image_eq _ Subtype.val_injective]
  by_cases hn : C.Nonempty
  · have hi : (interior (((↑) : affineSpan ℝ C → E) ⁻¹' C)).Nonempty :=
      image_nonempty.mp (hn.intrinsicInterior hC)
    rw [intrinsicInterior, intrinsicInterior, hA, hcl]
    obtain ⟨x, hx⟩ := hi
    let : Nonempty (affineSpan ℝ C) := ⟨x⟩
    let e := (AffineIsometryEquiv.constVSub ℝ x).symm
    let he := e.toHomeomorph
    let f := (affineSpan ℝ C).subtype.comp e.toAffineEquiv.toAffineMap
    have hf : ⇑f = Subtype.val ∘ he := rfl
    have hfconv := hC.affine_preimage f
    rw [hf, preimage_comp] at hfconv
    have hnon : (interior (he ⁻¹' (((↑) : affineSpan ℝ C → E) ⁻¹' C))).Nonempty :=
      ⟨he.symm x, by rw [← he.preimage_interior]; simpa using hx⟩
    have heq := hfconv.interior_closure_eq_interior_of_nonempty_interior hnon
    rw [← he.preimage_closure, ← he.preimage_interior, ← he.preimage_interior] at heq
    rw [he.surjective.preimage_injective heq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, closure_empty]

private theorem mem_convex_of_stretch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) {u : E} {l : ℝ} (hl : 1 < l)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ (closure C)) (hu : l • u ∈ closure C) : u ∈ C := by
  rw [intrinsicInterior_closure_convex_eq hC] at h0
  apply intrinsicInterior_subset (𝕜 := ℝ)
  apply hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior h0
    (intrinsicClosure_eq_closure ℝ C ▸ hu)
  have hlpos : 0 < l := by linarith
  refine ⟨1 - l⁻¹, l⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hl), inv_pos.mpr hlpos,
    sub_add_cancel _ _, ?_⟩
  simp [smul_smul, inv_mul_cancel₀ hlpos.ne']

/-- A point in the convex hull of positive-time readouts has an exact law on
distinct positive times, with support bounded by the number of coordinates plus one. -/
public theorem exists_positive_time_law_of_mem_convexHull {J : Type*} [Fintype J]
    {timeMoments : ℝ → J → ℝ} {u : J → ℝ}
    (hu : u ∈ convexHull ℝ (timeMoments '' Ioi 0)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card J + 1 ∧
      ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
        (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ (∑ j, v j • timeMoments (t j)) = u := by
  classical
  obtain ⟨I, hI, y, v, hy, hyind, hv, hvs, hvy⟩ := eq_pos_convex_span_of_mem_convexHull hu
  let : Fintype I := hI
  have hcard : 1 ≤ Fintype.card I := by
    by_contra! h
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hvs
  have hbound : Fintype.card I ≤ Fintype.card J + 1 := by
    have hdim := hyind.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_le (vectorSpan ℝ (range y))) 1)
    simpa [Module.finrank_pi] using hdim
  have hypos (i : I) : ∃ t : ℝ, 0 < t ∧ timeMoments t = y i :=
    hy (mem_range_self i)
  choose t ht hty using hypos
  have htinj : Function.Injective t := fun i j hij =>
    hyind.injective ((hty i).symm.trans ((congrArg (timeMoments) hij).trans (hty j)))
  let eI := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, hcard, hbound, t ∘ eI, v ∘ eI, htinj.comp eI.injective,
    fun i => ht (eI i), fun i => hv (eI i), ?_, ?_⟩
  · exact (eI.sum_comp v).trans hvs
  · change (∑ i, v (eI i) • timeMoments (t (eI i))) = u
    simp_rw [hty]
    exact (eI.sum_comp (fun i => v i • y i)).trans hvy

/-- A convex combination in the closure at a point stretched from zero determines
an exact finite law, provided zero is in the intrinsic interior. -/
public theorem exists_positive_time_law_of_stretch {A J : Type*} [Fintype A] [Fintype J]
    {X : Type*} [TopologicalSpace X] {orbit : ℝ → X} {moment : X → J → ℝ}
    (hcontinuous : Continuous moment)
    (hzero : (0 : J → ℝ) ∈ intrinsicInterior ℝ (closure (convexHull ℝ ((moment ∘ orbit) '' Ioi 0))))
    (z : A → X) (w : A → ℝ) (u : J → ℝ) (l : ℝ)
    (hz : ∀ a, z a ∈ closure (orbit '' Ioi 0))
    (hw : ∀ a, 0 ≤ w a) (hws : (∑ a, w a) = 1)
    (hl : 1 < l) (hmean : (∑ a, w a • moment (z a)) = l • u) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card J + 1 ∧
      ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
        (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ (∑ j, v j • (moment ∘ orbit) (t j)) = u := by
  classical
  let timeMoments := moment ∘ orbit
  let S := timeMoments '' Ioi 0
  let C := convexHull ℝ S
  have hC : Convex ℝ C := convex_convexHull ℝ S
  have hzC (a : A) : moment (z a) ∈ closure C := by
    have himg := mem_closure_image hcontinuous.continuousAt (hz a)
    rw [image_image] at himg
    exact closure_mono (subset_convexHull ℝ S) himg
  have hstretch : l • u ∈ closure C := by
    rw [← hmean]
    exact hC.closure.sum_mem (fun a _ => hw a) hws (fun a _ => hzC a)
  have hu : u ∈ C := mem_convex_of_stretch hC hl hzero hstretch
  exact exists_positive_time_law_of_mem_convexHull hu

end D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity
