/- GID: D5/S3/SpectralTopology/HermitianRankOneStrictMonotonicity
   generality: G
   mirror-B: D5/B/S3/SpectralTopology/HermitianRankOneStrictMonotonicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict comparison of positive ordered eigenvalues of a coupled rank-one pencil. -/

import D5.S3.SpectralTopology.HermitianEigenvaluePerturbation
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Strict comparison for a coupled rank-one pencil

Equality in the ordered min-max comparison forces a nonzero vector to be
both an eigenvector of the lower-parameter operator and in the kernel of
the positive semidefinite perturbation. For a nonzero eigenvalue the
rank-one equation makes this vector proportional to the generating vector.
The coupling excludes that kernel membership.
-/

noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace D5.S3.SpectralTopology.HermitianRankOneStrictMonotonicity

open HermitianEigenvaluePerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {n : ℕ} {T B : E →ₗ[ℂ] E}

/-- Equality in a spectral lower bound forces all occupied coordinates to
have eigenvalue equal to the bound. -/
private theorem apply_eq_smul_of_re_inner_eq
    (hT : T.IsSymmetric) (hn : finrank ℂ E = n) (x : E) (μ : ℝ)
    (hsupport : ∀ i, (hT.eigenvectorBasis hn).repr x i = 0 ∨
      μ ≤ hT.eigenvalues hn i)
    (heq : RCLike.re ⟪T x, x⟫_ℂ = μ * ‖x‖ ^ 2) :
    T x = (μ : ℂ) • x := by
  let b := hT.eigenvectorBasis hn
  have hsum : ∑ i, (hT.eigenvalues hn i - μ) * ‖b.repr x i‖ ^ 2 = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm,
      ← re_inner_apply_self_eq_sum_eigenvalues_mul_sq hT hn x, heq, sub_self]
  have hnonneg (i : Fin n) : 0 ≤ (hT.eigenvalues hn i - μ) * ‖b.repr x i‖ ^ 2 := by
    rcases hsupport i with hi | hi
    · simp [b, hi]
    · exact mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)
  apply b.repr.injective
  ext i
  change b.repr (T x) i = b.repr ((μ : ℂ) • x) i
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  change (hT.eigenvectorBasis hn).repr (T x) i = _
  rw [hT.eigenvectorBasis_apply_self_apply]
  change (hT.eigenvalues hn i : ℂ) * b.repr x i = (μ : ℂ) * b.repr x i
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hnonneg j)).mp hsum i (Finset.mem_univ i)) with hi | hi
  · rw [sub_eq_zero.mp hi]
  · have hz : b.repr x i = 0 := norm_eq_zero.mp (by nlinarith only [hi])
    rw [hz, mul_zero, mul_zero]

omit [FiniteDimensional ℂ E] in
private theorem re_inner_add_smul (x : E) (d : ℝ) :
    RCLike.re ⟪(T + (d : ℂ) • B) x, x⟫_ℂ =
      RCLike.re ⟪T x, x⟫_ℂ + d * RCLike.re ⟪B x, x⟫_ℂ := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, map_add,
    inner_smul_left, Complex.conj_ofReal]
  congr 1
  change ((d : ℂ) * ⟪B x, x⟫_ℂ).re = d * (⟪B x, x⟫_ℂ).re
  simp [Complex.mul_re]

/-- A tie under a positive semidefinite increment has a common kernel
eigenvector at the ordered eigenvalue. -/
private theorem exists_eigenvector_in_ker_of_eigenvalues_eq
    (hT : T.IsSymmetric) (hB : B.IsPositive) (hn : finrank ℂ E = n)
    (k : Fin n) {d : ℝ} (hd : 0 < d)
    (heq : hT.eigenvalues hn k =
      (hT.add (hB.isSymmetric.smul (by simp : star (d : ℂ) = (d : ℂ)))).eigenvalues hn k) :
    ∃ x : E, x ≠ 0 ∧ B x = 0 ∧ T x = (hT.eigenvalues hn k : ℂ) • x := by
  classical
  let b := hT.eigenvectorBasis hn
  let I := Finset.Iic k
  let V := Submodule.span ℂ (b '' (I : Set (Fin n)))
  have hdim : finrank ℂ V = (k : ℕ) + 1 := by
    exact (finrank_span_image b I).trans (Fin.card_Iic k)
  obtain ⟨x, hx, hnx, hup⟩ := exists_unit_vector_re_inner_le_eigenvalue
    (hT.add (hB.isSymmetric.smul (by simp : star (d : ℂ) = (d : ℂ)))) hn k V hdim
  have hlo : hT.eigenvalues hn k ≤ RCLike.re ⟪T x, x⟫_ℂ := by
    simpa only [hnx, one_pow, mul_one] using
      le_re_inner_apply_self_of_mem_spanIndices hT hn
        (fun i hi => hT.eigenvalues_antitone hn (Finset.mem_Iic.mp hi)) hx
  rw [← heq, re_inner_add_smul] at hup
  have hBnonneg := hB.re_inner_nonneg_left x
  have hprod_nonneg := mul_nonneg hd.le hBnonneg
  have hprod : d * RCLike.re ⟪B x, x⟫_ℂ = 0 := by linarith
  have hBzero := (mul_eq_zero.mp hprod).resolve_left hd.ne'
  refine ⟨x, fun hx0 => by simp [hx0] at hnx, ?_, ?_⟩
  · have h := apply_eq_smul_of_re_inner_eq hB.isSymmetric hn x 0
      (fun i => Or.inr (hB.nonneg_eigenvalues hn i)) (by simpa using hBzero)
    simpa using h
  · apply apply_eq_smul_of_re_inner_eq hT hn
    · intro i
      by_cases hi : i ∈ I
      · exact Or.inr (hT.eigenvalues_antitone hn (Finset.mem_Iic.mp hi))
      · left
        have hs := b.toBasis.repr_support_subset_of_mem_span (I : Set (Fin n)) (by simpa using hx)
        have hz : i ∉ (b.toBasis.repr x).support := fun h => hi (hs h)
        simpa [b] using Finsupp.notMem_support_iff.mp hz
    · rw [hnx, one_pow, mul_one]
      linarith

omit [FiniteDimensional ℂ E] in
/-- The Hermitian pencil with rank-one term generated by `a` and slope `B`. -/
private theorem pencil_isSymmetric (a : E) (hB : B.IsPositive) (s : ℝ) :
    ((InnerProductSpace.rankOne ℂ a a).toLinearMap + (s : ℂ) • B).IsSymmetric :=
  (InnerProductSpace.isSymmetric_rankOne_self a).add (hB.isSymmetric.smul (by simp))

/-- Every decreasingly ordered eigenvalue of the rank-one pencil increases
strictly between two parameters whenever its value at the upper parameter
is positive. The index counts eigenvalues with multiplicity. -/
theorem eigenvalue_lt_of_pos (a : E) (hB : B.IsPositive) (hBa : B a ≠ 0)
    (hn : finrank ℂ E = n) (k : Fin n) {s t : ℝ} (hst : s < t)
    (hpos : 0 < ((InnerProductSpace.isSymmetric_rankOne_self a).add
      (hB.isSymmetric.smul (by simp : star (t : ℂ) = (t : ℂ)))).eigenvalues hn k) :
    ((InnerProductSpace.isSymmetric_rankOne_self a).add
      (hB.isSymmetric.smul (by simp : star (s : ℂ) = (s : ℂ)))).eigenvalues hn k <
    ((InnerProductSpace.isSymmetric_rankOne_self a).add
      (hB.isSymmetric.smul (by simp : star (t : ℂ) = (t : ℂ)))).eigenvalues hn k := by
  let hS := pencil_isSymmetric a hB s
  let hT := pencil_isSymmetric a hB t
  change 0 < hT.eigenvalues hn k at hpos
  change hS.eigenvalues hn k < hT.eigenvalues hn k
  let d := t - s
  have hd : 0 < d := sub_pos.mpr hst
  let hU := hS.add (hB.isSymmetric.smul (by simp : star (d : ℂ) = (d : ℂ)))
  have hUeq : (InnerProductSpace.rankOne ℂ a a).toLinearMap + (s : ℂ) • B +
      (d : ℂ) • B = (InnerProductSpace.rankOne ℂ a a).toLinearMap + (t : ℂ) • B := by
    rw [add_assoc, ← add_smul, ← Complex.ofReal_add]
    congr 3
    dsimp [d]
    ring
  have hband : hU.eigenvalues hn k = hT.eigenvalues hn k := by
    let SymmetricMap := {A : E →ₗ[ℂ] E // A.IsSymmetric}
    exact congrArg (fun A : SymmetricMap => A.2.eigenvalues hn k)
      (Subtype.ext hUeq : (⟨_, hU⟩ : SymmetricMap) = ⟨_, hT⟩)
  rw [← hband] at hpos ⊢
  obtain ⟨V, hV, hlo⟩ := exists_submodule_forall_unit_eigenvalue_le_re_inner hS hn k
  obtain ⟨x, hx, hnx, hup⟩ := exists_unit_vector_re_inner_le_eigenvalue hU hn k V hV
  have hweak : hS.eigenvalues hn k ≤ hU.eigenvalues hn k := by
    have hl := hlo x hx hnx
    rw [re_inner_add_smul] at hup
    linarith [mul_nonneg hd.le (hB.re_inner_nonneg_left x)]
  refine lt_of_le_of_ne hweak fun heq => ?_
  obtain ⟨z, hz, hBz, hSz⟩ := exists_eigenvector_in_ker_of_eigenvalues_eq hS hB hn k hd heq
  change ((InnerProductSpace.rankOne ℂ a a).toLinearMap + (s : ℂ) • B) z = _ at hSz
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hBz, smul_zero, add_zero,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply] at hSz
  have hmul := congrArg B hSz
  simp only [map_smul, hBz, smul_zero] at hmul
  have horth := (smul_eq_zero.mp hmul).resolve_right hBa
  rw [horth, zero_smul] at hSz
  have hμ : (hS.eigenvalues hn k : ℂ) ≠ 0 := by
    rw [← heq] at hpos
    exact_mod_cast hpos.ne'
  exact hz ((smul_eq_zero.mp hSz.symm).resolve_left hμ)

end D5.S3.SpectralTopology.HermitianRankOneStrictMonotonicity
