/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/BendVertices
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal bend vertices lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.FourVertices

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

/-- On a triangular hull, an affine inequality is determined by the three
    vertex inequalities. -/
theorem affine_le_on_hull {A : Set Point} (hA : A.Finite)
    (f g : Point →ᵃ[ℝ] ℝ) (h : ∀ x ∈ A, f x ≤ g x) :
    ∀ x ∈ convexHull ℝ A, f x ≤ g x := by
  classical
  let _ := hA.fintype
  let p : A → Point := Subtype.val
  have hr : range p = A := Subtype.range_coe
  intro x hx
  rw [← hr] at hx
  obtain ⟨w,hw,_⟩ := exists_min_height p Subtype.val_injective (fun _ => 0) hx
  rw [affine_map_respects_weights p f hw,affine_map_respects_weights p g hw]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i i.property) (hw.1 i))

theorem bend_vertex_inequality (q : Fin 4 → Point) (f g : Point →ᵃ[ℝ] ℝ)
    {a b : Fin 4}
    (he : ∀ i ≠ a, i ≠ b → f (q i) = g (q i))
    {x : Point} (hx : x ∈ convexHull ℝ (range q \ {q a})) (hlt : f x < g x) :
    f (q b) < g (q b) := by
  by_contra! hn
  apply hlt.not_ge
  refine affine_le_on_hull ((finite_range q).subset Set.sdiff_subset) g f ?_ _ hx
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  have hia : i ≠ a := fun e => hi (congrArg q e)
  by_cases hib : i = b
  · exact hib.symm ▸ hn
  · exact (he i hia hib).symm.le

noncomputable def extendWeights {ι κ : Type*} (e : ι ↪ κ) (w : ι → ℝ) : κ → ℝ :=
  Function.extend e w (fun _ => 0)

theorem extendWeights_at {ι κ : Type*} (e : ι ↪ κ) (w : ι → ℝ) (i : ι) :
    extendWeights e w (e i) = w i := e.injective.extend_apply w (fun _ => 0) i

theorem extendWeights_off {ι κ : Type*} (e : ι ↪ κ) (w : ι → ℝ) (j : κ)
    (hj : j ∉ range e) : extendWeights e w j = 0 := Function.extend_apply' w (fun _ => 0) j hj

theorem sum_extendWeights {ι κ H : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid H]
    (e : ι ↪ κ) (w : ι → ℝ) (v : κ → ℝ → H) (hv : ∀ i, v i 0 = 0) :
    (∑ i, v i (extendWeights e w i)) = ∑ i, v (e i) (w i) := by
  classical
  calc
    _ = ∑ i ∈ (univ : Finset ι).map e, v i (extendWeights e w i) := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [extendWeights_off, hv]
      rintro ⟨j,rfl⟩
      exact hi (mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    _ = _ := by rw [sum_map]; simp only [extendWeights_at]

theorem represents_extendWeights {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (p : κ → Point) {x : Point} {w : ι → ℝ}
    (hw : represents (p ∘ e) x w) : represents p x (extendWeights e w) := by
  constructor
  · intro j
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj
      rw [extendWeights_at]
      exact hw.1 i
    · rw [extendWeights_off e w j hj]
  · constructor
    · calc
        _ = ∑ i, w i := sum_extendWeights e w (fun _ x => x) (fun _ => rfl)
        _ = 1 := hw.2.1
    · rw [show (∑ i, extendWeights e w i • p i) = ∑ i, w i • (p ∘ e) i from
        sum_extendWeights e w (fun j a => a • p j) (fun j => zero_smul ℝ (p j))]
      exact hw.2.2

theorem exposed_under_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (p : κ → Point) (h : κ → ℝ)
    (he : ∀ j w, represents p (p j) w → h j ≤ ∑ k, w k * h k) :
    ∀ j w, represents (p ∘ e) (p (e j)) w → h (e j) ≤ ∑ k, w k * h (e k) := by
  intro j w hw
  have hle := he (e j) (extendWeights e w) (represents_extendWeights e p hw)
  exact hle.trans_eq (sum_extendWeights e w (fun k a => a * h k) (fun k => zero_mul (h k)))

end D5.S3.Geometry.PlanarTriangulation
