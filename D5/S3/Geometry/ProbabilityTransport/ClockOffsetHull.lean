/- GID: D5/S3/Geometry/ProbabilityTransport/ClockOffsetHull
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockOffsetHull
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The endpoint triangle decides strict separation across the first-activation window. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Hyperbolic interpolation places every shared-offset mean in the endpoint triangle. -/

set_option autoImplicit false

public section

open Real Set
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation (pairing)

namespace D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull

noncomputable section

/-- The full-mass response at scaled offset `t`, with commands spaced by `d`. -/
@[expose] def response (J d t : ℝ) : Fin 2 → ℝ :=
  fun i => J * sinh (t + (i.val : ℝ) * d)

/-- The means obtained at a single offset with the remaining mass on dormant cells. -/
@[expose] def attainable (J d : ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ t ∈ Icc d (3 * d), ∃ p ∈ Icc (0 : ℝ) 1, x = p • response J d t}

private def vertices (J d : ℝ) : Set (Fin 2 → ℝ) :=
  {0, response J d d, response J d (3 * d)}

/-- The convex hull of the zero response and the two full-mass endpoint responses. -/
def endpointHull (J d : ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (vertices J d)

private theorem sinh_interpolation (d t q : ℝ) :
    sinh (3 * d - t) * sinh (d + q) + sinh (t - d) * sinh (3 * d + q) =
      sinh (2 * d) * sinh (t + q) := by
  rw [show 3 * d - t = (3 * d + q) - (t + q) by ring,
    show t - d = (t + q) - (d + q) by ring,
    show 2 * d = (3 * d + q) - (d + q) by ring]
  simp only [sinh_sub]
  ring

private theorem positive_interpolation {J d t : ℝ} (hd : 0 < d)
    (ht : t ∈ Icc d (3 * d)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
      response J d t = α • response J d d + β • response J d (3 * d) := by
  let α := sinh (3 * d - t) / sinh (2 * d)
  let β := sinh (t - d) / sinh (2 * d)
  have hden : 0 < sinh (2 * d) := sinh_pos_iff.mpr (by linarith)
  have hx : 0 ≤ sinh (3 * d - t) := sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)
  have hy : 0 ≤ sinh (t - d) := sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.1)
  refine ⟨α, β, div_nonneg hx hden.le, div_nonneg hy hden.le, ?_, ?_⟩
  · dsimp [α, β]
    rw [← add_div]
    apply (div_le_one hden).2
    rw [show 2 * d = (3 * d - t) + (t - d) by ring, sinh_add]
    simpa [mul_comm] using
      add_le_add (le_mul_of_one_le_right hx (one_le_cosh (t - d)))
        (le_mul_of_one_le_left hy (one_le_cosh (3 * d - t)))
  · funext i
    simp only [response, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden.ne']
    linear_combination -J * sinh_interpolation d t ((i.val : ℝ) * d)

private theorem attainable_hull (J : ℝ) {d : ℝ} (hd : 0 < d) :
    convexHull ℝ (attainable J d) = endpointHull J d := by
  unfold endpointHull
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨t, ht, p, hp, rfl⟩
    obtain ⟨α, β, hα, hβ, hsum, hresponse⟩ := positive_interpolation (J := J) hd ht
    have hpα := mul_nonneg hp.1 hα
    have hpβ := mul_nonneg hp.1 hβ
    have hleft : 0 ≤ 1 - (p * α + p * β) := by
      rw [← mul_add]
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hsum hp.1).trans (by simpa using hp.2))
    refine mem_convexHull_of_exists_fintype (![1 - (p * α + p * β), p * α, p * β])
      (![0, response J d d, response J d (3 * d)]) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact hleft
      · exact hpα
      · exact hpβ
    · simp [Fin.sum_univ_three]; ring
    · intro i
      fin_cases i <;> simp [vertices]
    · rw [hresponse]
      simp [Fin.sum_univ_three, smul_add, mul_smul]
  · apply convexHull_mono
    have hlow : d ∈ Icc d (3 * d) := ⟨le_rfl, by linarith⟩
    have hhigh : 3 * d ∈ Icc d (3 * d) := ⟨by linarith, le_rfl⟩
    have h0 : (0 : Fin 2 → ℝ) ∈ attainable J d := ⟨d, hlow, 0, by simp, by simp⟩
    have hend (t : ℝ) (ht : t ∈ Icc d (3 * d)) : response J d t ∈ attainable J d :=
      ⟨t, ht, 1, by simp, by simp⟩
    simpa [vertices, insert_subset_iff, singleton_subset_iff] using
      And.intro h0 (And.intro (hend d hlow) (hend (3 * d) hhigh))

private def pairingMap (w : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun := pairing w
  map_add' a b := by simp [pairing, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem dot_representation (f : StrongDual ℝ (Fin 2 → ℝ)) :
    ∃ w : Fin 2 → ℝ, ∀ x, f x = pairing w x := by
  classical
  refine ⟨fun i => f (Pi.single i 1), fun x => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [pairing, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- A single signed weight separates all attainable means from a readout box exactly when the
box misses the endpoint triangle. The same triangle is the convex hull of the attainable means. -/
theorem attainable_hull_and_uniform_separation (J : ℝ) {d : ℝ} (hd : 0 < d) :
    convexHull ℝ (attainable J d) = endpointHull J d ∧
    ∀ l u : Fin 2 → ℝ,
      (∃ w : Fin 2 → ℝ, ∀ a ∈ attainable J d, ∀ r ∈ Icc l u,
        pairing w a < pairing w r) ↔ Disjoint (Icc l u) (endpointHull J d) := by
  refine ⟨attainable_hull J hd, fun l u => ?_⟩
  constructor
  · rintro ⟨w, hw⟩
    rw [Set.disjoint_left]
    intro r hr htri
    let H := {x | pairingMap w x < pairing w r}
    have hconv : Convex ℝ H := convex_halfSpace_lt (pairingMap w).isLinear _
    have hsub : attainable J d ⊆ H := fun a ha => hw a ha r hr
    rw [← attainable_hull J hd] at htri
    exact (lt_irrefl (pairing w r)) (convexHull_min hsub hconv htri)
  · intro hdis
    have hcompact : IsCompact (endpointHull J d) :=
      ((Set.finite_singleton _).insert _ |>.insert _).isCompact_convexHull ℝ
    obtain ⟨f, s, t, hs, hst, ht⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) hcompact (convex_Icc l u) isClosed_Icc hdis.symm
    obtain ⟨w, hdot⟩ := dot_representation f
    refine ⟨w, fun a ha r hr => ?_⟩
    have ha' : a ∈ endpointHull J d := by
      rw [← attainable_hull J hd]
      exact subset_convexHull ℝ _ ha
    simpa only [hdot] using (hs a ha').trans (hst.trans (ht r hr))

end

end D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
