/- GID: D5/S3/Arith/Lattices/EuclideanThreeLatticeTransference
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/EuclideanThreeLatticeTransference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A lower bound on integral dual lengths gives a quantitative three-dimensional covering bound. -/
module

public import D5.S3.Arith.AbsoluteValues.Heights.MinkowskiSecond
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

/-!
SOURCE-ONLY UNCOMPILED. Classical geometry of numbers, following the successive-minima
and determinant method of Minkowski and Cassels; no novelty or acceptance is claimed.
The simultaneously attaining family is used as a REAL basis, never as an integral basis.
-/

public section

open Module MeasureTheory Metric Set Matrix WithLp
open scoped Pointwise Topology RealInnerProductSpace

namespace D5.S3.Arith.Lattices.EuclideanThreeLatticeTransference

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev standard : Basis (Fin 3) ℝ E :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private theorem standard_det (v : Fin 3 → E) :
    standard.det v = Matrix.det (fun i j => v i j) := by
  rw [Basis.det_apply]
  have hm : standard.toMatrix v = (fun i j => v i j)ᵀ := by
    ext i j
    simp [standard, Basis.toMatrix_apply]
  rw [hm, Matrix.det_transpose]

private theorem covolume_eq_abs_standard_det (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin 3) ℤ L) :
    ZLattice.covolume L = |standard.det ((↑) ∘ b)| := by
  have hfund : volume.real (ZSpan.fundamentalDomain standard) = 1 := by
    rw [measureReal_def,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped standard volume)]
    have hvol := (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
    simpa only [standard, OrthonormalBasis.coe_toBasis, hvol, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b standard, hfund, mul_one]

/-- The determinant quotient is integral for arbitrary lattice vectors; no primitivity
or integral-basis property is imposed on those vectors. -/
private theorem determinant_integer_multiple (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin 3) ℤ L)
    {p q z : E} (hp : p ∈ L) (hq : q ∈ L) (hz : z ∈ L) :
    ∃ k : ℤ, standard.det ![p, q, z] = standard.det ((↑) ∘ b) * (k : ℝ) := by
  classical
  let u : Fin 3 → L := ![⟨p, hp⟩, ⟨q, hq⟩, ⟨z, hz⟩]
  let r : Basis (Fin 3) ℝ E := b.ofZLatticeBasis ℝ L
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => b.repr (u j) i
  have hA : r.toMatrix (fun j => (u j : E)) = A.map (Int.castRingHom ℝ) := by
    ext i j
    exact b.ofZLatticeBasis_repr_apply ℝ L (u j) i
  have hfactor : standard.det (fun j => (u j : E)) =
      standard.det r * r.det (fun j => (u j : E)) := by
    have h := congrArg (fun f : E [⋀^Fin 3]→ₗ[ℝ] ℝ => f (fun j => (u j : E)))
      (standard.det.eq_smul_basis_det r)
    simpa only [smul_apply, smul_eq_mul] using h
  refine ⟨A.det, ?_⟩
  have hcast : r.det (fun j => (u j : E)) = (A.det : ℝ) := by
    rw [Basis.det_apply, hA, Int.cast_det]
  rw [hcast] at hfactor
  have hu : (fun j => (u j : E)) = ![p, q, z] := by
    ext j
    fin_cases j <;> rfl
  have hr : (r : Fin 3 → E) = ((↑) ∘ b) := by
    ext i
    exact b.ofZLatticeBasis_apply ℝ L i
  rw [hu, hr] at hfactor
  exact hfactor

/-- The normalized cross product is a nonzero integral dual vector. -/
private theorem exists_dual_norm_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {p q : E} (hp : p ∈ L) (hq : q ∈ L) (hind : LinearIndependent ℝ ![p, q]) :
    ∃ y ∈ (innerₗ E).dualSubmodule L, y ≠ 0 ∧
      ‖y‖ ≤ ‖p‖ * ‖q‖ / ZLattice.covolume L := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 3 := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
    simp
  let b : Basis (Fin 3) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcard)
  let D : ℝ := standard.det ((↑) ∘ b)
  let C : E := toLp 2 (ofLp p ⨯₃ ofLp q)
  have hDabs : |D| = ZLattice.covolume L :=
    (covolume_eq_abs_standard_det L b).symm
  have hDelta : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hD : D ≠ 0 := by
    apply abs_pos.mp
    rw [hDabs]
    exact hDelta
  have hpair : LinearIndependent ℝ ![ofLp p, ofLp q] := by
    have h := hind.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
        (LinearEquiv.ker_eq_bot _)
    convert h using 1
    ext i
    fin_cases i <;> rfl
  have hC : C ≠ 0 := by
    intro hz
    have hz' := congrArg WithLp.ofLp hz
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr hpair) (by simpa [C] using hz')
  have htriple (z : E) : inner ℝ C z = standard.det ![p, q, z] := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, standard_det]
    have hrows : (fun i j => (![p, q, z] i) j) = ![ofLp p, ofLp q, ofLp z] := by
      ext i j
      fin_cases i <;> rfl
    rw [hrows]
    change ofLp z ⬝ᵥ (ofLp p ⨯₃ ofLp q) =
      Matrix.det ![ofLp p, ofLp q, ofLp z]
    rw [triple_product_permutation, triple_product_eq_det]
  refine ⟨D⁻¹ • C, ?_, smul_ne_zero (inv_ne_zero hD) hC, ?_⟩
  · intro z hz
    obtain ⟨k, hk⟩ := determinant_integer_multiple L b hp hq hz
    apply Submodule.mem_one.mpr
    refine ⟨k, ?_⟩
    change (k : ℝ) = inner ℝ (D⁻¹ • C) z
    rw [inner_smul_left, star_trivial, htriple, hk]
    change (k : ℝ) = D⁻¹ * (D * (k : ℝ))
    field_simp [hD]
  · have hcross : ‖C‖ ≤ ‖p‖ * ‖q‖ := by
      rw [C, InnerProductGeometry.norm_ofLp_crossProduct]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.sin_le_one _)
    calc
      ‖D⁻¹ • C‖ = ‖C‖ / ZLattice.covolume L := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, hDabs]
        ring
      _ ≤ ‖p‖ * ‖q‖ / ZLattice.covolume L :=
        div_le_div_of_nonneg_right hcross hDelta.le

/-- Centered coefficient rounding in a real basis made of lattice vectors. -/
private theorem exists_centered_rounding (L : Submodule ℤ E) (v : Fin 3 → E)
    (hvL : ∀ i, v i ∈ L) (hind : LinearIndependent ℝ v) (x : E) :
    ∃ z ∈ L, ‖x - z‖ ≤ (‖v 0‖ + ‖v 1‖ + ‖v 2‖) / 2 := by
  classical
  let b : Basis (Fin 3) ℝ E := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  let n : Fin 3 → ℤ := fun i => ⌊b.repr x i + (1 / 2 : ℝ)⌋
  let z : E := ∑ i, n i • v i
  have hzL : z ∈ L := Submodule.sum_mem _ fun i _ => L.smul_mem (n i) (hvL i)
  have hcoeff (i : Fin 3) : |b.repr x i - (n i : ℝ)| ≤ 1 / 2 := by
    have hlo := Int.floor_le (b.repr x i + (1 / 2 : ℝ))
    have hhi := Int.lt_floor_add_one (b.repr x i + (1 / 2 : ℝ))
    apply abs_le.mpr
    constructor <;> dsimp [n] <;> linarith
  have hrepr : (∑ i, b.repr x i • v i) = x := by
    simpa [b] using b.sum_repr x
  have hexp : x - z = ∑ i, (b.repr x i - (n i : ℝ)) • v i := by
    calc
      x - z = (∑ i, b.repr x i • v i) - ∑ i, n i • v i := by rw [hrepr]; rfl
      _ = _ := by simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
  refine ⟨z, hzL, ?_⟩
  calc
    ‖x - z‖ = ‖∑ i, (b.repr x i - (n i : ℝ)) • v i‖ := congrArg norm hexp
    _ ≤ ∑ i, ‖(b.repr x i - (n i : ℝ)) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖v i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hcoeff i) (norm_nonneg _)
    _ = (‖v 0‖ + ‖v 1‖ + ‖v 2‖) / 2 := by
      simp [Fin.sum_univ_succ] <;> ring

/-- Quantitative Euclidean three-dimensional lattice transference. The dual consists
of vectors pairing integrally with every vector of `L`. This covers every target `x`. -/
theorem exists_sub_norm_mul_le (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] (d : ℝ) (hd : 0 < d)
    (hdual : ∀ y ∈ (innerₗ (EuclideanSpace ℝ (Fin 3))).dualSubmodule L,
      y ≠ 0 → d ≤ ‖y‖) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ v ∈ L, ‖x - v‖ * d ≤ 9 / Real.pi := by
  classical
  let B : Set E := ball 0 1
  have hconv : Convex ℝ B := convex_ball 0 1
  have hsym : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa only [B, mem_ball_zero_iff, norm_neg] using hx
  have hint : (interior B).Nonempty := by
    rw [(isOpen_ball : IsOpen B).interior_eq]
    exact ⟨0, by simp [B]⟩
  have hbounded : Bornology.IsBounded B := isBounded_ball
  obtain ⟨v, hvL, hind, hmin⟩ : ∃ v : Fin 3 → E,
      (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧
      ∀ i : Fin 3, ‖v i‖ = ZLattice.successiveMinimum L B i := by
    simpa [B, gauge_unit_ball] using
      ZLattice.exists_linearIndependent_gauge_eq_successiveMinimum L hconv hsym hint hbounded
  have hvol : (volume B).toReal = Real.pi * 4 / 3 := by
    simp [B, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hm := ZLattice.prod_successiveMinimum_mul_measure_le L volume hconv hsym hint hbounded
  have hm' : ‖v 0‖ * ‖v 1‖ * ‖v 2‖ * (Real.pi * 4 / 3) ≤
      8 * ZLattice.covolume L := by
    simpa [finrank_euclideanSpace_fin, Finset.prod_range_succ,
      hvol, ← hmin 0, ← hmin 1, ← hmin 2] using hm
  have hprod : ‖v 0‖ * ‖v 1‖ * ‖v 2‖ ≤ (6 / Real.pi) * ZLattice.covolume L := by
    calc
      _ ≤ (8 * ZLattice.covolume L) / (Real.pi * 4 / 3) :=
        (le_div_iff₀ (by positivity)).mpr hm'
      _ = _ := by field_simp [Real.pi_ne_zero] <;> ring
  have h02 : ‖v 0‖ ≤ ‖v 2‖ := by
    rw [hmin 0, hmin 2]
    exact ZLattice.successiveMinimum_le_of_le (by norm_num) (by simp) hconv hsym hint
  have h12 : ‖v 1‖ ≤ ‖v 2‖ := by
    rw [hmin 1, hmin 2]
    exact ZLattice.successiveMinimum_le_of_le (by norm_num) (by simp) hconv hsym hint
  have hpair : LinearIndependent ℝ ![v 0, v 1] := by
    have h := hind.comp (fun i : Fin 2 => i.castLE (by decide : 2 ≤ 3))
      (Fin.castLE_injective (by decide : 2 ≤ 3))
    convert h using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨y, hy, hy0, hynorm⟩ := exists_dual_norm_le L (hvL 0) (hvL 1) hpair
  have hDelta : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hdDelta : d * ZLattice.covolume L ≤ ‖v 0‖ * ‖v 1‖ :=
    (le_div_iff₀ hDelta).mp ((hdual y hy hy0).trans hynorm)
  have hlast : d * ‖v 2‖ ≤ 6 / Real.pi := by
    apply (mul_le_mul_right hDelta).mp
    calc
      (d * ‖v 2‖) * ZLattice.covolume L =
          (d * ZLattice.covolume L) * ‖v 2‖ := by ring
      _ ≤ (‖v 0‖ * ‖v 1‖) * ‖v 2‖ :=
        mul_le_mul_of_nonneg_right hdDelta (norm_nonneg _)
      _ ≤ (6 / Real.pi) * ZLattice.covolume L := hprod
  obtain ⟨z, hz, hzdist⟩ := exists_centered_rounding L v hvL hind x
  refine ⟨z, hz, ?_⟩
  have hzlast : ‖x - z‖ ≤ (3 / 2 : ℝ) * ‖v 2‖ := by linarith
  calc
    ‖x - z‖ * d ≤ ((3 / 2 : ℝ) * ‖v 2‖) * d :=
      mul_le_mul_of_nonneg_right hzlast hd.le
    _ = (3 / 2 : ℝ) * (d * ‖v 2‖) := by ring
    _ ≤ (3 / 2 : ℝ) * (6 / Real.pi) :=
      mul_le_mul_of_nonneg_left hlast (by norm_num)
    _ = 9 / Real.pi := by ring

end D5.S3.Arith.Lattices.EuclideanThreeLatticeTransference
