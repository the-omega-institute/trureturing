/- GID: D5/S3/Geometry/Convex/RationalSimplexImage
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/RationalSimplexImage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.KreinMilman]
   utility: none
   digest: A rational simplex fiber has a finite rational image hull and rational preimages at rational image points. -/

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WilliamsWalkPolytope

open Set
open scoped BigOperators Matrix

variable {ι m n : Type*} [Fintype ι]

/-- A fiber of a linear map on the standard simplex. -/
def simplexFiber {K E : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E] [Module K E]
    (L : (ι → K) →ₗ[K] E) (b : E) : Set (ι → K) :=
  stdSimplex K ι ∩ L ⁻¹' {b}

private theorem simplexFiber_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (ι → ℝ) →ₗ[ℝ] E) (b : E) : Convex ℝ (simplexFiber L b) :=
  (convex_stdSimplex ℝ ι).inter ((convex_singleton b).linear_preimage L)

private theorem simplexFiber_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T1Space E] (L : (ι → ℝ) →ₗ[ℝ] E) (hL : Continuous L) (b : E) :
    IsCompact (simplexFiber L b) :=
  (isCompact_stdSimplex ℝ ι).inter_right (isClosed_singleton.preimage hL)

/-- An extreme point is the unique solution of the signed equations on its support. -/
private theorem eq_of_extremePoint_of_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : (ι → ℝ) →ₗ[ℝ] E} {b : E} {x y : ι → ℝ}
    (hx : x ∈ (simplexFiber L b).extremePoints ℝ)
    (hySum : ∑ i, y i = 1) (hyL : L y = b)
    (hyZero : ∀ i, x i = 0 → y i = 0) : y = x := by
  classical
  by_contra hne
  have hxNonneg : ∀ i, 0 ≤ x i := hx.1.1.1
  have hxSum : ∑ i, x i = 1 := hx.1.1.2
  have hxL : L x = b := hx.1.2
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hdSum : ∑ i, d i = 0 := by
    simp [d, Finset.sum_sub_distrib, hySum, hxSum]
  have hdL : L d = 0 := by simp [d, hyL, hxL]
  let bound (i : ι) := if x i = 0 then 1 else x i / (1 + |d i|)
  have boundPos (i : ι) : 0 < bound i := by
    by_cases hz : x i = 0
    · simp [bound, hz]
    · simpa [bound, hz] using
        div_pos ((hxNonneg i).lt_of_ne (Ne.symm hz)) (by positivity : 0 < 1 + |d i|)
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    simpa only [Function.ne_iff, Pi.zero_apply] using hd
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ bound ⟨i, Finset.mem_univ i⟩
  let ε := bound j
  have hε : 0 < ε := boundPos j
  have hsmall (i : ι) : |ε * d i| ≤ x i := by
    by_cases hz : x i = 0
    · simp [d, hz, hyZero i hz]
    have h := hj i (Finset.mem_univ i)
    change ε ≤ bound i at h
    simp only [bound, if_neg hz] at h
    have h₁ : ε * (1 + |d i|) ≤ x i :=
      (le_div_iff₀ (by positivity : 0 < 1 + |d i|)).mp h
    rw [abs_mul, abs_of_pos hε]
    linarith
  have hplus : x + ε • d ∈ simplexFiber L b := by
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · change 0 ≤ x i + ε * d i
      linarith [neg_abs_le (ε * d i), hsmall i]
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hdSum, hxSum]
    · change L (x + ε • d) = b
      simp [hxL, hdL]
  have hminus : x - ε • d ∈ simplexFiber L b := by
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · change 0 ≤ x i - ε * d i
      linarith [le_abs_self (ε * d i), hsmall i]
    · simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hdSum, hxSum]
    · change L (x - ε • d) = b
      simp [hxL, hdL]
  have hsegment : x ∈ openSegment ℝ (x + ε • d) (x - ε • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k
    change (1/2 : ℝ) * (x k + ε * d k) + (1/2 : ℝ) * (x k - ε * d k) = x k
    ring
  have hcollapse := congrFun (hx.2 hplus hminus hsegment) i
  change x i + ε * d i = x i at hcollapse
  exact (mul_ne_zero hε.ne' hi) (by linarith)

private theorem finite_extremePoints_simplexFiber {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (ι → ℝ) →ₗ[ℝ] E) (b : E) : ((simplexFiber L b).extremePoints ℝ).Finite := by
  classical
  let support (x : ι → ℝ) := Finset.univ.filter (fun i => x i ≠ 0)
  refine Set.Finite.of_injOn (f := support) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro x hx y hy hxy
  refine (eq_of_extremePoint_of_zero hx hy.1.1.2 hy.1.2 fun i hz => ?_).symm
  have hnot : i ∉ support x := by simp [support, hz]
  rw [hxy] at hnot
  simpa [support] using hnot

private theorem simplexFiber_eq_convexHull_extremePoints
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T1Space E]
    (L : (ι → ℝ) →ₗ[ℝ] E) (hL : Continuous L) (b : E) :
    simplexFiber L b = convexHull ℝ ((simplexFiber L b).extremePoints ℝ) := by
  have h := closure_convexHull_extremePoints
    (simplexFiber_isCompact L hL b) (simplexFiber_convex L b)
  rw [((finite_extremePoints_simplexFiber L b).isClosed_convexHull ℝ).closure_eq] at h
  exact h.symm

/-- Coordinatewise rational inclusion. -/
def ratCast {α : Type*} (x : α → ℚ) : α → ℝ :=
  fun i => (x i : ℝ)

/-- Real extension of a rational matrix. -/
def realMatrix (A : Matrix m ι ℚ) : Matrix m ι ℝ :=
  A.map fun q => (q : ℝ)

private theorem ratCast_mulVec (A : Matrix m ι ℚ) (x : ι → ℚ) :
    (realMatrix A) *ᵥ ratCast x = ratCast (A *ᵥ x) := by
  ext i
  simp [realMatrix, ratCast, Matrix.mulVec, dotProduct]

private theorem exists_rat_retraction :
    ∃ r : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, r (q : ℝ) = q := by
  let f := Algebra.linearMap ℚ ℝ
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  exact ⟨r, fun q => LinearMap.congr_fun hr q⟩

/-- Every extreme point of a rational simplex fiber has rational coordinates. -/
private theorem extremePoint_ratCast (A : Matrix m ι ℚ) (b : m → ℚ) {x : ι → ℝ}
    (hx : x ∈ (simplexFiber (realMatrix A).mulVecLin (ratCast b)).extremePoints ℝ) :
    ∃ q : ι → ℚ, ratCast q = x := by
  obtain ⟨r, hr⟩ := exists_rat_retraction
  let q : ι → ℚ := fun i => r (x i)
  have hsum : ∑ i, x i = 1 := hx.1.1.2
  have hAx : (realMatrix A) *ᵥ x = ratCast b := hx.1.2
  have hrOne : r 1 = 1 := by simpa using hr 1
  have hqsum : ∑ i, q i = 1 := by
    simpa only [q, map_sum, hrOne] using congrArg r hsum
  have hqAx : A *ᵥ q = b := by
    ext i
    change ∑ j, A i j * q j = b i
    calc
      ∑ j, A i j * q j = ∑ j, r ((A i j : ℝ) * x j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Rat.smul_def (A i j) (x j), r.map_smul]
        rfl
      _ = r (∑ j, (A i j : ℝ) * x j) := (map_sum r _ _).symm
      _ = r (b i : ℝ) := congrArg r (congrFun hAx i)
      _ = b i := hr _
  refine ⟨q, eq_of_extremePoint_of_zero hx ?_ ?_ ?_⟩
  · change ∑ i, (q i : ℝ) = 1
    exact_mod_cast hqsum
  · change (realMatrix A) *ᵥ ratCast q = ratCast b
    rw [ratCast_mulVec, hqAx]
  · intro i hi
    simp [ratCast, q, hi]

private theorem ratCast_injective {α : Type*} : Function.Injective (@ratCast α) :=
  fun _ _ h => funext fun i => Rat.cast_injective (congrFun h i)

private theorem mem_simplexFiber_ratCast [Fintype m] (A : Matrix m ι ℚ) (b : m → ℚ)
    (q : ι → ℚ) :
    ratCast q ∈ simplexFiber (realMatrix A).mulVecLin (ratCast b) ↔
      q ∈ simplexFiber A.mulVecLin b := by
  change ((∀ i, 0 ≤ (q i : ℝ)) ∧ ∑ i, (q i : ℝ) = 1) ∧
      (realMatrix A) *ᵥ ratCast q = ratCast b ↔
    ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧ A *ᵥ q = b
  rw [ratCast_mulVec, ratCast_injective.eq_iff]
  norm_cast

/-- A nonempty real simplex fiber of rational equations has a rational feasible point. -/
private theorem real_simplexFiber_nonempty_iff [Fintype m] (A : Matrix m ι ℚ) (b : m → ℚ) :
    (simplexFiber (realMatrix A).mulVecLin (ratCast b)).Nonempty ↔
      (simplexFiber A.mulVecLin b).Nonempty := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (simplexFiber_isCompact _ (LinearMap.continuous_of_finiteDimensional _) _)
      |>.extremePoints_nonempty h
    obtain ⟨q, hq⟩ := extremePoint_ratCast A b hx
    exact ⟨q, (mem_simplexFiber_ratCast A b q).mp (hq.symm ▸ hx.1)⟩
  · rintro ⟨q, hq⟩
    exact ⟨ratCast q, (mem_simplexFiber_ratCast A b q).mpr hq⟩

/-- The real linear image of a rational simplex fiber is a finite rational convex hull. -/
theorem image_eq_convexHull_ratCast [Fintype m]
    (A : Matrix m ι ℚ) (b : m → ℚ) (B : Matrix n ι ℚ) :
    ∃ vertices : Finset (n → ℚ),
      (realMatrix B).mulVecLin '' simplexFiber (realMatrix A).mulVecLin (ratCast b) =
        convexHull ℝ (ratCast '' (vertices : Set (n → ℚ))) := by
  classical
  let L := (realMatrix A).mulVecLin
  let extremes := (simplexFiber L (ratCast b)).extremePoints ℝ
  let rationalVertices := ratCast ⁻¹' extremes
  have hfin : rationalVertices.Finite :=
    Set.Finite.preimage ratCast_injective.injOn (finite_extremePoints_simplexFiber L (ratCast b))
  have hvertices : ratCast '' rationalVertices = extremes := by
    apply image_preimage_eq_of_subset
    intro x hx
    exact extremePoint_ratCast A b hx
  let projected := B.mulVecLin '' rationalVertices
  have hpfin : projected.Finite := hfin.image _
  refine ⟨hpfin.toFinset, ?_⟩
  rw [hpfin.coe_toFinset,
    simplexFiber_eq_convexHull_extremePoints L (LinearMap.continuous_of_finiteDimensional _) _,
    (realMatrix B).mulVecLin.image_convexHull]
  change convexHull ℝ ((realMatrix B).mulVecLin '' extremes) =
    convexHull ℝ (ratCast '' (B.mulVecLin '' rationalVertices))
  rw [← hvertices, image_image, image_image]
  congr 1
  exact image_congr fun q _ => ratCast_mulVec B q

private theorem simplexFiber_fromRows [Fintype m] [Fintype n]
    (A : Matrix m ι ℚ) (B : Matrix n ι ℚ) (b : m → ℚ) (z : n → ℚ) (q : ι → ℚ) :
    q ∈ simplexFiber (Matrix.fromRows A B).mulVecLin (Sum.elim b z) ↔
      q ∈ simplexFiber A.mulVecLin b ∧ B *ᵥ q = z := by
  change (q ∈ stdSimplex ℚ ι ∧ (Matrix.fromRows A B) *ᵥ q = Sum.elim b z) ↔
    (q ∈ stdSimplex ℚ ι ∧ A *ᵥ q = b) ∧ B *ᵥ q = z
  rw [Matrix.fromRows_mulVec]
  constructor
  · rintro ⟨hq, heq⟩
    exact ⟨⟨hq, funext fun i => congrFun heq (.inl i)⟩,
      funext fun i => congrFun heq (.inr i)⟩
  · rintro ⟨⟨hq, hA⟩, hB⟩
    exact ⟨hq, by rw [hA, hB]⟩

private theorem realMatrix_fromRows (A : Matrix m ι ℚ) (B : Matrix n ι ℚ) :
    realMatrix (Matrix.fromRows A B) = Matrix.fromRows (realMatrix A) (realMatrix B) := by
  ext i j
  cases i <;> rfl

/-- A rational point in the real image has a rational feasible preimage. -/
theorem ratCast_mem_realImage_iff [Fintype m] [Fintype n]
    (A : Matrix m ι ℚ) (b : m → ℚ) (B : Matrix n ι ℚ) (z : n → ℚ) :
    ratCast z ∈ (realMatrix B).mulVecLin '' simplexFiber (realMatrix A).mulVecLin (ratCast b) ↔
      z ∈ B.mulVecLin '' simplexFiber A.mulVecLin b := by
  constructor
  · rintro ⟨x, hx, hBx⟩
    have h : (simplexFiber (realMatrix (Matrix.fromRows A B)).mulVecLin
        (ratCast (Sum.elim b z))).Nonempty := by
      refine ⟨x, hx.1, ?_⟩
      change (realMatrix (Matrix.fromRows A B)) *ᵥ x = ratCast (Sum.elim b z)
      rw [realMatrix_fromRows, Matrix.fromRows_mulVec]
      have hAx : (realMatrix A) *ᵥ x = ratCast b := hx.2
      change (realMatrix B) *ᵥ x = ratCast z at hBx
      rw [hAx, hBx]
      funext s
      cases s <;> rfl
    obtain ⟨q, hq⟩ :=
      (real_simplexFiber_nonempty_iff (Matrix.fromRows A B) (Sum.elim b z)).mp h
    exact ⟨q, (simplexFiber_fromRows A B b z q).mp hq⟩
  · rintro ⟨q, hq, hBq⟩
    refine ⟨ratCast q, (mem_simplexFiber_ratCast A b q).mpr hq, ?_⟩
    change (realMatrix B) *ᵥ ratCast q = ratCast z
    change B *ᵥ q = z at hBq
    rw [ratCast_mulVec, hBq]

end WilliamsWalkPolytope
