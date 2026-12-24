/- GID: D5/S3/Geometry/PlanarTriangulation/Flip/AffineCircuit
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal affine circuit lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.CircuitShift

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

/-- For four points whose last three are affinely independent, their affine
    relations are multiples of any one with nonzero first coefficient. -/
theorem affine_circuit_unique (p : Fin 4 → Point)
    (hind : AffineIndependent ℝ (fun i : Fin 3 => p i.succ))
    (d : Fin 4 → ℝ) (h0 : d 0 ≠ 0)
    (hs : ∑ i, d i = 0) (hv : ∑ i, d i • p i = 0)
    (a : Fin 4 → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ i, a i • p i = 0) :
    ∃ c : ℝ, ∀ i, a i = c * d i := by
  let c := a 0 / d 0
  let b (i : Fin 4) : ℝ := a i - c * d i
  have hzero : b 0 = 0 := by
    dsimp [b,c]
    rw [div_mul_cancel₀ _ h0,sub_self]
  have bs : (∑ i, b i) = 0 := by simp only [b,sum_sub_distrib,← mul_sum,ha,hs,mul_zero,sub_zero]
  have bv : (∑ i, b i • p i) = 0 := by
    simp only [b,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hb,hv,smul_zero,sub_zero]
  rw [Fin.sum_univ_succ, hzero, zero_add] at bs
  rw [Fin.sum_univ_succ, hzero, zero_smul, zero_add] at bv
  refine ⟨c,fun i => sub_eq_zero.mp ?_⟩
  refine Fin.cases hzero (fun j => hind.eq_zero_of_sum_eq_zero bs bv j (Finset.mem_univ _)) i

theorem two_triangles_share_diagonal (p : Fin 4 → Point)
    (hp : Function.Injective p)
    (hind : AffineIndependent ℝ (fun i : Fin 3 => p i.succ))
    (hc : (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty) :
    convexHull ℝ (Set.range p \ {p 0}) ∩ convexHull ℝ (Set.range p \ {p 1}) =
      convexHull ℝ ({p 2,p 3} : Set Point) := by
  classical
  have cover (i : Fin 4) : p '' ((Finset.univ.erase i : Finset (Fin 4)) : Set (Fin 4)) =
      Set.range p \ {p i} := by
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨mem_range_self j,fun he => (mem_erase.mp hj).1 (hp he)⟩
    · rintro ⟨⟨j,rfl⟩,hm⟩
      exact ⟨j,mem_erase.mpr ⟨fun h => hm (congrArg p h),Finset.mem_univ _⟩,rfl⟩
  apply Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono ?_) (convexHull_mono ?_))
  · intro x hx
    rw [← cover 0] at hx
    obtain ⟨u,hu,hu0⟩ := weights_from_supported_hull p hp _ hx.1
    have hx₂ : x ∈ convexHull ℝ (p '' ((Finset.univ.erase 1 : Finset (Fin 4)) : Set (Fin 4))) := by
      rw [cover 1]
      exact hx.2
    obtain ⟨v,hv,hv1⟩ := weights_from_supported_hull p hp _ hx₂
    have hu0' : u 0 = 0 := hu0 0 (by simp)
    have hv1' : v 1 = 0 := hv1 1 (by simp)
    obtain ⟨d,h0,h1,_,_,hs,hp'⟩ := crossing_diagonals_circuit p hc
    have hsu : (∑ j, (u j - v j)) = 0 := by simp only [sum_sub_distrib,hu.2.1,hv.2.1,sub_self]
    have hvu : (∑ j, (u j - v j) • p j) = 0 := by simp only [sub_smul,sum_sub_distrib,hu.2.2,hv.2.2,sub_self]
    obtain ⟨c,hc'⟩ := affine_circuit_unique p hind d h0.ne' hs hp' (fun j => u j - v j) hsu hvu
    have hc0 := hc' 0
    have hc1 := hc' 1
    have hzc : c = 0 := by
      have le0 : c * d 0 ≤ 0 := by linarith only [hc0,hu0',hv.1 0]
      have gt0 : 0 ≤ c * d 1 := by linarith only [hc1,hv1',hu.1 1]
      exact le_antisymm (nonpos_of_mul_nonpos_left le0 h0) (nonneg_of_mul_nonneg_left gt0 h1)
    have hu1 : u 1 = 0 := by rw [hzc,zero_mul,hv1',sub_zero] at hc1; exact hc1
    let S : Finset (Fin 4) := {2,3}
    have hsU : supportedOn S u := by
      intro i hi
      fin_cases i
      · exact hu0'
      · exact hu1
      · exact (hi (by decide)).elim
      · exact (hi (by decide)).elim
    apply convexHull_mono _ (supported_hull_from_weights p S hu hsU)
    rintro _ ⟨j,hj,rfl⟩
    have hh : j = 2 ∨ j = 3 := by simpa [S] using hj
    rcases hh with rfl | rfl <;> simp
  all_goals
    intro x hx
    rcases (show x = p 2 ∨ x = p 3 from hx) with rfl | rfl
    all_goals
      refine ⟨mem_range_self _, fun h => ?_⟩
      have he := hp (Set.mem_singleton_iff.mp h)
      exact (by decide : _ ≠ _) he

end D5.S3.Geometry.PlanarTriangulation
