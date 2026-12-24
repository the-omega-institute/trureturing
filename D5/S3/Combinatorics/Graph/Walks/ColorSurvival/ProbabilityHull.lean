/- GID: D5/S3/Combinatorics/Graph/Walks/ColorSurvival/ProbabilityHull
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/ColorSurvival/ProbabilityHull
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The survival pairs of balanced regular graphs are exactly the rational points of a finite real convex hull. -/

import D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ReverseReadout
import D5.S3.Geometry.Convex.RationalSimplexImage

noncomputable section

open scoped BigOperators Matrix Classical
open WilliamsWalkPolytope

namespace GrayJohnson

private abbrev Equation (d t : ℕ) := Bool ⊕ (LocalType d t × LocalType d t)

private def constraintMatrix (K : Type*) [Field K] (d t : ℕ) :
    Matrix (Equation d t) (Profile d t) K
  | .inl c, p => if p.1.1.1 = c then 1 else 0
  | .inr (a, b), p =>
      (if p.1.1 = a then ((p.1.2 b : ℕ) : K) else 0) -
      (if p.1.1 = b then ((p.1.2 a : ℕ) : K) else 0)

private def constraintRhs (K : Type*) [Field K] (d t : ℕ) : Equation d t → K
  | .inl _ => 1 / 2
  | .inr _ => 0

private def readoutMatrix (K : Type*) [Field K] (d t : ℕ) :
    Matrix Bool (Profile d t) K :=
  fun c p => (2 / (d : K) ^ t) *
    (if p.1.1.1 = c then ((p.1.1.2 (Fin.last t) : ℕ) : K) else 0)

private theorem constraint_mulVec_inl {K : Type*} [Field K] {d t : ℕ}
    (x : Profile d t → K) (c : Bool) :
    ((constraintMatrix K d t).mulVecLin x) (.inl c) = colourMass x c := by
  simp [Matrix.mulVec, dotProduct, constraintMatrix, colourMass, mul_comm]

private theorem constraint_mulVec_inr {K : Type*} [Field K] {d t : ℕ}
    (x : Profile d t → K) (a b : LocalType d t) :
    ((constraintMatrix K d t).mulVecLin x) (.inr (a, b)) =
      stubMass x a b - stubMass x b a := by
  simp [Matrix.mulVec, dotProduct, constraintMatrix, stubMass,
    mul_sub, Finset.sum_sub_distrib, mul_comm]

private theorem feasible_iff_mem_simplexFiber {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d t : ℕ} {x : Profile d t → K} :
    Feasible x ↔ x ∈ simplexFiber (constraintMatrix K d t).mulVecLin (constraintRhs K d t) := by
  change Feasible x ↔
    ((∀ p, 0 ≤ x p) ∧ ∑ p, x p = 1) ∧
    (constraintMatrix K d t).mulVecLin x = constraintRhs K d t
  constructor
  · intro hx
    refine ⟨⟨hx.1, hx.sum_eq_one⟩, funext ?_⟩
    rintro (c | ⟨a, b⟩)
    · exact (constraint_mulVec_inl x c).trans (hx.2.1 c)
    · exact (constraint_mulVec_inr x a b).trans (sub_eq_zero.mpr (hx.2.2 a b))
  · rintro ⟨⟨hx, _⟩, h⟩
    refine ⟨hx, fun c => ?_, fun a b => ?_⟩
    · rw [← constraint_mulVec_inl x c, h]
      rfl
    · apply sub_eq_zero.mp
      rw [← constraint_mulVec_inr x a b, h]
      rfl

private theorem readout_eq_mulVecLin (K : Type*) [Field K] (d t : ℕ) :
    readout K d t = (readoutMatrix K d t).mulVecLin := by
  ext x c
  simp [readout, readoutMatrix, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

private theorem realMatrix_constraintMatrix (d t : ℕ) :
    realMatrix (constraintMatrix ℚ d t) = constraintMatrix ℝ d t := by
  ext r p
  rcases r with c | ⟨a, b⟩
  · simp only [realMatrix, Matrix.map_apply, constraintMatrix]
    split_ifs <;> norm_num
  · simp only [realMatrix, Matrix.map_apply, constraintMatrix]
    split_ifs <;> norm_cast

private theorem ratCast_constraintRhs (d t : ℕ) :
    ratCast (constraintRhs ℚ d t) = constraintRhs ℝ d t := by
  funext r
  cases r <;> norm_num [ratCast, constraintRhs]

private theorem realMatrix_readoutMatrix (d t : ℕ) :
    realMatrix (readoutMatrix ℚ d t) = readoutMatrix ℝ d t := by
  ext c p
  by_cases h : p.1.1.1 = c <;> simp [realMatrix, readoutMatrix, h]

/-- The probability pairs from all finite nonempty balanced simple graphs of degree d. -/
def Attainable (d t : ℕ) (z : Bool → ℚ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (colour : V → Bool),
    G.IsRegularOfDegree d ∧ Balanced colour ∧ probability G colour d t = z

private theorem attainable_iff_rational_readout {d t : ℕ} (hd : 0 < d) (z : Bool → ℚ) :
    Attainable d t z ↔ ∃ x : Profile d t → ℚ, Feasible x ∧ readout ℚ d t x = z := by
  constructor
  · rintro ⟨V, hfin, hV, G, colour, hreg, hbal, hz⟩
    let := hfin
    let := hV
    obtain ⟨x, hx, he⟩ := exists_feasible_probability G colour hreg hd hbal t
    exact ⟨x, hx, he.symm.trans hz⟩
  · rintro ⟨x, hx, rfl⟩
    exact exists_probability_of_feasible hd hx

private theorem attainable_iff_mem_rational_image {d t : ℕ} (hd : 0 < d) (z : Bool → ℚ) :
    Attainable d t z ↔
      z ∈ (readoutMatrix ℚ d t).mulVecLin ''
        simplexFiber (constraintMatrix ℚ d t).mulVecLin (constraintRhs ℚ d t) := by
  rw [attainable_iff_rational_readout hd]
  simp only [Set.mem_image, feasible_iff_mem_simplexFiber, readout_eq_mulVecLin]

private theorem ratCast_mem_real_readout_iff {d t : ℕ} (hd : 0 < d) (z : Bool → ℚ) :
    ratCast z ∈ readout ℝ d t '' {x | Feasible x} ↔ Attainable d t z := by
  rw [attainable_iff_mem_rational_image hd]
  have hset : {x : Profile d t → ℝ | Feasible x} =
      simplexFiber (constraintMatrix ℝ d t).mulVecLin (constraintRhs ℝ d t) :=
    Set.ext fun _ => feasible_iff_mem_simplexFiber
  rw [hset, readout_eq_mulVecLin, ← realMatrix_constraintMatrix,
    ← ratCast_constraintRhs, ← realMatrix_readoutMatrix]
  exact ratCast_mem_realImage_iff _ _ _ _

/-- The color masses and walk-count bounds place each readout coordinate in the unit interval. -/
private theorem readout_mem_unitSquare {d t : ℕ} (hd : 0 < d)
    {x : Profile d t → ℝ} (hx : Feasible x) (c : Bool) :
    0 ≤ readout ℝ d t x c ∧ readout ℝ d t x c ≤ 1 := by
  change 0 ≤ (2 / (d : ℝ) ^ t) *
      ∑ p : Profile d t, x p * (if p.1.1.1 = c then ((p.1.1.2 (Fin.last t) : ℕ) : ℝ) else 0) ∧
    (2 / (d : ℝ) ^ t) *
      ∑ p : Profile d t, x p * (if p.1.1.1 = c then ((p.1.1.2 (Fin.last t) : ℕ) : ℝ) else 0) ≤ 1
  have hpow : 0 < (d : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hd) _
  have hscale : 0 ≤ (2 : ℝ) / (d : ℝ) ^ t := div_nonneg (by norm_num) hpow.le
  constructor
  · apply mul_nonneg hscale
    apply Finset.sum_nonneg
    intro p _
    apply mul_nonneg (hx.1 p)
    split_ifs <;> positivity
  · have hsum : (∑ p : Profile d t,
          x p * (if p.1.1.1 = c then ((p.1.1.2 (Fin.last t) : ℕ) : ℝ) else 0)) ≤
          (d : ℝ) ^ t * colourMass x c := by
      rw [colourMass, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p.1.1.1 = c
      · simp only [ite_eq_left hp, mul_one, mul_comm ((d : ℝ) ^ t)]
        apply mul_le_mul_of_nonneg_left _ (hx.1 p)
        exact_mod_cast Nat.le_of_lt_succ (p.1.1.2 (Fin.last t)).isLt
      · simp [hp]
    calc
      _ ≤ (2 / (d : ℝ) ^ t) * ((d : ℝ) ^ t * colourMass x c) :=
        mul_le_mul_of_nonneg_left hsum hscale
      _ = 1 := by rw [hx.2.1 c]; field_simp

/-- The feasible real readout is a finite rational convex hull, and its rational points are
exactly the probability pairs of finite nonempty balanced simple d-regular graphs. -/
theorem probability_pairs_eq_rational_hull {d t : ℕ} (hd : 0 < d) :
    ∃ vertices : Finset (Bool → ℚ),
      readout ℝ d t '' {x | Feasible x} =
        convexHull ℝ (ratCast '' (vertices : Set (Bool → ℚ))) ∧
      (∀ z : Bool → ℚ, Attainable d t z ↔
        ratCast z ∈ convexHull ℝ (ratCast '' (vertices : Set (Bool → ℚ)))) ∧
      (∀ y ∈ convexHull ℝ (ratCast '' (vertices : Set (Bool → ℚ))),
        ∀ c : Bool, 0 ≤ y c ∧ y c ≤ 1) := by
  obtain ⟨vertices, h⟩ := image_eq_convexHull_ratCast
    (constraintMatrix ℚ d t) (constraintRhs ℚ d t) (readoutMatrix ℚ d t)
  rw [realMatrix_constraintMatrix, ratCast_constraintRhs, realMatrix_readoutMatrix,
    ← readout_eq_mulVecLin] at h
  have hset : {x : Profile d t → ℝ | Feasible x} =
      simplexFiber (constraintMatrix ℝ d t).mulVecLin (constraintRhs ℝ d t) :=
    Set.ext fun _ => feasible_iff_mem_simplexFiber
  rw [← hset] at h
  refine ⟨vertices, h, fun z => h ▸ (ratCast_mem_real_readout_iff hd z).symm, ?_⟩
  rw [← h]
  rintro _ ⟨x, hx, rfl⟩ c
  exact readout_mem_unitSquare hd hx c

end GrayJohnson
