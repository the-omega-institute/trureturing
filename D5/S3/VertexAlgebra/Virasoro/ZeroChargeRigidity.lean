/- GID: D5/S3/VertexAlgebra/Virasoro/ZeroChargeRigidity
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/Virasoro/ZeroChargeRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Basic]
   utility: none
   digest: Pointwise unitary truncated zero-charge Virasoro modes vanish on a pre-Hilbert core. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic

/-!
An elementary Gram-square proof of zero-central-charge rigidity. The carrier
is a complex normed inner product space, with no completeness, eigenvector,
vacuum, irreducibility or finite-dimensionality assumption. All identities
and the positive-mode truncation hold pointwise on this same invariant core.
The argument is the classical c = 0 unitarity calculation, with no claim of
literature novelty and no use of classification of Virasoro representations.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (D : ℤ → Module.End ℂ V)
variable (adj : ∀ (n : ℤ) (u v : V), ⟪D n u, v⟫_ℂ = ⟪u, D (-n) v⟫_ℂ)
variable (bracket : ∀ (i j : ℤ) (u : V),
  D i (D j u) - D j (D i u) = ((i - j : ℤ) : ℂ) • D (i + j) u)

private lemma self_re (v : V) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) v

private lemma re_mul_real (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

private lemma re_symm (v w : V) : (⟪v, w⟫_ℂ).re = (⟪w, v⟫_ℂ).re := by
  simpa only [RCLike.re_eq_complex_re] using (inner_re_symm (𝕜 := ℂ) v w)

include bracket

private lemma commute (i j : ℤ) (u : V) :
    D i (D j u) = D j (D i u) + ((i : ℂ) - (j : ℂ)) • D (i + j) u := by
  have h := bracket i j u
  push_cast at h
  exact sub_eq_iff_eq_add'.mp h

private lemma raise_lower (k : ℤ) (u : V) (hu : D k u = 0) :
    D k (D (-k) u) = (2 * (k : ℂ)) • D 0 u := by
  rw [commute D bracket, hu, map_zero]
  simp only [add_neg_cancel, Int.cast_neg, sub_neg_eq_add, zero_add]
  congr 1
  ring

private lemma positive_zero (k : ℤ) (u : V) (hu : D k u = 0) :
    D k (D 0 u) = 0 := by
  rw [commute D bracket, hu, map_zero, add_zero, Int.cast_zero, sub_zero,
    hu, smul_zero, add_zero]

private lemma double_raise (k : ℤ) (u : V) (hu : D k u = 0)
    (h2u : D (2 * k) u = 0) :
    D (2 * k) (D (-k) (D (-k) u)) = (6 * (k : ℂ) ^ 2) • D 0 u := by
  have hfirst : D (2 * k) (D (-k) u) = 0 := by
    rw [commute D bracket, h2u, map_zero]
    have hi : 2 * k + -k = k := by ring
    rw [hi, hu, smul_zero, add_zero]
  rw [commute D bracket, hfirst, map_zero]
  have hi : 2 * k + -k = k := by ring
  rw [hi, raise_lower D bracket k u hu, smul_smul, zero_add]
  push_cast
  congr 1
  ring

private lemma twice_raise (k : ℤ) (u : V) (hu : D k u = 0) :
    D k (D k (D (-k) (D (-k) u))) =
      (8 * (k : ℂ) ^ 2) • D 0 (D 0 u) +
        (4 * (k : ℂ) ^ 3) • D 0 u := by
  have hzero : D 0 (D (-k) u) =
      D (-k) (D 0 u) + (k : ℂ) • D (-k) u := by
    simpa using commute D bracket 0 (-k) u
  have hone : D k (D (-k) (D (-k) u)) =
      (4 * (k : ℂ)) • D (-k) (D 0 u) +
        (2 * (k : ℂ) ^ 2) • D (-k) u := by
    rw [commute D bracket, raise_lower D bracket k u hu, map_smul]
    simp only [add_neg_cancel, Int.cast_neg, sub_neg_eq_add]
    rw [hzero]
    module
  rw [hone, map_add, map_smul, map_smul,
    raise_lower D bracket k (D 0 u) (positive_zero D bracket k u hu),
    raise_lower D bracket k u hu]
  module

include adj

private lemma gram_square (k : ℤ) (u : V) (hu : D k u = 0)
    (h2u : D (2 * k) u = 0) :
    ‖D (-k) (D (-k) u) - ((3 * (k : ℝ) / 2 : ℝ) : ℂ) • D (-(2 * k)) u‖ ^ 2 =
      8 * (k : ℝ) ^ 2 * ‖D 0 u‖ ^ 2 -
        5 * (k : ℝ) ^ 3 * (⟪u, D 0 u⟫_ℂ).re := by
  have hx : ⟪D (-(2 * k)) u, D (-(2 * k)) u⟫_ℂ =
      (4 * (k : ℂ)) * ⟪u, D 0 u⟫_ℂ := by
    rw [adj, neg_neg, raise_lower D bracket (2 * k) u h2u, inner_smul_right]
    push_cast
    ring
  have hxy : ⟪D (-(2 * k)) u, D (-k) (D (-k) u)⟫_ℂ =
      (6 * (k : ℂ) ^ 2) * ⟪u, D 0 u⟫_ℂ := by
    rw [adj, neg_neg, double_raise D bracket k u hu h2u, inner_smul_right]
  have hy : ⟪D (-k) (D (-k) u), D (-k) (D (-k) u)⟫_ℂ =
      (8 * (k : ℂ) ^ 2) * ⟪D 0 u, D 0 u⟫_ℂ +
        (4 * (k : ℂ) ^ 3) * ⟪u, D 0 u⟫_ℂ := by
    rw [adj, neg_neg, adj, neg_neg, twice_raise D bracket k u hu,
      inner_add_right, inner_smul_right, inner_smul_right]
    have hs := adj 0 u (D 0 u)
    simp only [neg_zero] at hs
    rw [← hs]
  have hxr := congrArg Complex.re hx
  have hxyr := congrArg Complex.re hxy
  have hyr := congrArg Complex.re hy
  simp only [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.add_re,
    re_mul_real, self_re] at hxr hxyr hyr
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]
  simp only [RCLike.re_eq_complex_re, re_mul_real]
  rw [re_symm, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hxr, hxyr, hyr]
  ring

/-- A pointwise adjoint zero-charge Virasoro action with pointwise truncation
on a complex pre-Hilbert core has every mode zero. -/
theorem modes_vanish
    (truncation : ∀ u : V, ∃ N : ℤ, ∀ n : ℤ, N ≤ n → D n u = 0) :
    ∀ (n : ℤ) (u : V), D n u = 0 := by
  have diagonal (u : V) : (⟪u, D 0 u⟫_ℂ).re = 0 := by
    obtain ⟨N, hN⟩ := truncation u
    have nonneg : 0 ≤ (⟪u, D 0 u⟫_ℂ).re := by
      let k : ℤ := max N 1
      have hk : 0 < (k : ℝ) := by
        dsimp [k]
        exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (le_max_right N 1))
      have hkN : N ≤ k := le_max_left _ _
      have h := adj (-k) u (D (-k) u)
      rw [neg_neg, raise_lower D bracket k u (hN k hkN), inner_smul_right] at h
      have hr := congrArg Complex.re h
      simp only [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, re_mul_real, self_re] at hr
      nlinarith [sq_nonneg ‖D (-k) u‖]
    apply le_antisymm _ nonneg
    by_contra h
    have ha : 0 < (⟪u, D 0 u⟫_ℂ).re := lt_of_not_ge h
    obtain ⟨K, hK⟩ := exists_int_gt (8 * ‖D 0 u‖ ^ 2 /
      (5 * (⟪u, D 0 u⟫_ℂ).re))
    let k : ℤ := max N (max K 1)
    have hk0 : 0 < k :=
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_right K 1) (le_max_right N _))
    have hk : 0 < (k : ℝ) := by exact_mod_cast hk0
    have hkN : N ≤ k := le_max_left _ _
    have h2kN : N ≤ 2 * k := by omega
    have hKk : (K : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_trans (le_max_left K 1) (le_max_right N _))
    have bound := (div_lt_iff₀ (by positivity : 0 < 5 * (⟪u, D 0 u⟫_ℂ).re)).mp
      (lt_of_lt_of_le hK hKk)
    have hg := gram_square D adj bracket k u (hN k hkN) (hN (2 * k) h2kN)
    have hp := sq_nonneg ‖D (-k) (D (-k) u) - ((3 * (k : ℝ) / 2 : ℝ) : ℂ) • D (-(2 * k)) u‖
    rw [hg] at hp
    have hn : 8 * ‖D 0 u‖ ^ 2 - 5 * (k : ℝ) * (⟪u, D 0 u⟫_ℂ).re < 0 := by linarith
    have := mul_neg_of_pos_of_neg (sq_pos_of_pos hk) hn
    nlinarith
  have zero_mode (u : V) : D 0 u = 0 := by
    have h := diagonal (u + D 0 u)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right] at h
    have hs := adj 0 u (D 0 u)
    simp only [neg_zero] at hs
    rw [← hs] at h
    simp only [Complex.add_re, self_re] at h
    have hu := diagonal u
    have hd := diagonal (D 0 u)
    have hz : ‖D 0 u‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  intro n u
  by_cases hn : n = 0
  · subst n; exact zero_mode u
  have h := bracket 0 n u
  simp only [zero_mode, map_zero, sub_self, zero_sub, zero_add] at h
  have hscalar : ((-n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr hn)
  exact (smul_eq_zero.mp h.symm).resolve_left hscalar

end D5.S3.VertexAlgebra.Virasoro.ZeroChargeRigidity
