/- GID: D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Comparison/SectorProjectionBounds
   mirror-E: none(waiver:symbolic-projection-optimization)
   anchors: []
   utility: none
   digest: Sharp squared projection mass bounds for two vectors in independent sectors. -/

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open scoped InnerProductSpace
open RCLike Submodule

noncomputable section

namespace D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A subspace admitting orthogonal projection. -/
abbrev Projectable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] := {P : Submodule 𝕜 E // P.HasOrthogonalProjection}

/-- Squared norm captured by a projectable subspace. -/
def mass (P : Projectable 𝕜 E) (x : E) : ℝ :=
  letI := P.2
  ‖P.1.starProjection x‖ ^ 2

private theorem mass_nonneg (P : Projectable 𝕜 E) (x : E) : 0 ≤ mass P x := by
  unfold mass
  positivity

private theorem mass_scalar (P : Projectable 𝕜 E) (a : 𝕜) (x : E) :
    mass P (a • x) = ‖a‖ ^ 2 * mass P x := by
  let _ := P.2
  simp [mass, norm_smul, mul_pow]

private def residual (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (x y : E) : ℝ :=
  ‖y‖ ^ 2 - ‖⟪x, y⟫_𝕜‖ ^ 2 / ‖x‖ ^ 2

private theorem span_mass (x y : E) :
    mass (⟨𝕜 ∙ x, inferInstance⟩ : Projectable 𝕜 E) y =
      ‖⟪x, y⟫_𝕜‖ ^ 2 / ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · subst x
    simp [mass]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [mass, starProjection_singleton, norm_smul, norm_div, norm_ofReal,
    abs_of_nonneg (sq_nonneg ‖x‖), mul_pow, div_pow]
  field_simp

private theorem residual_mass (x y : E) :
    mass (⟨(𝕜 ∙ x)ᗮ, inferInstance⟩ : Projectable 𝕜 E) y = residual 𝕜 x y := by
  have hp := (𝕜 ∙ x).norm_sq_eq_add_norm_sq_starProjection y
  change ‖y‖ ^ 2 = mass (⟨𝕜 ∙ x, inferInstance⟩ : Projectable 𝕜 E) y +
    mass (⟨(𝕜 ∙ x)ᗮ, inferInstance⟩ : Projectable 𝕜 E) y at hp
  rw [span_mass] at hp
  unfold residual
  linarith

private theorem zero_sector (x y : E) :
    IsGreatest {t | ∃ P : Projectable 𝕜 E, mass P x = 0 ∧ mass P y = t}
      (residual 𝕜 x y) := by
  constructor
  · refine ⟨⟨(𝕜 ∙ x)ᗮ, inferInstance⟩, ?_, residual_mass x y⟩
    have hx : x ∈ (𝕜 ∙ x : Submodule 𝕜 E) := mem_span_singleton_self x
    have hz : (𝕜 ∙ x : Submodule 𝕜 E)ᗮ.starProjection x = 0 :=
      starProjection_orthogonal_apply_eq_zero hx
    simp [mass, hz]
  · rintro t ⟨P, hzero, rfl⟩
    let _ := P.2
    have hz : P.1.starProjection x = 0 := by simpa [mass] using hzero
    let z := ((𝕜 ∙ x)ᗮ : Submodule 𝕜 E).starProjection y
    have hy : P.1.starProjection y = P.1.starProjection z := by
      rw [show z = y - (𝕜 ∙ x : Submodule 𝕜 E).starProjection y by
        simp [z], map_sub, starProjection_singleton, map_smul, hz,
        smul_zero, sub_zero]
    rw [← residual_mass]
    apply pow_le_pow_left₀ (norm_nonneg _) _
    simpa only [hy] using P.1.norm_starProjection_apply_le z

private theorem re_mass (P : Projectable 𝕜 E) (x : E) :
    re ⟪x, (letI := P.2; P.1.starProjection x)⟫_𝕜 = mass P x := by
  let _ := P.2
  rw [← inner_starProjection_left_eq_right]
  simpa [mass] using P.1.re_inner_starProjection_eq_normSq x

private theorem mass_cross (P : Projectable 𝕜 E) (x y : E) :
    let _ := P.2
    re ⟪y - x, P.1.starProjection (y + x)⟫_𝕜 = mass P y - mass P x := by
  let _ := P.2
  change re ⟪y - x, P.1.starProjection (y + x)⟫_𝕜 = _
  have h : re ⟪y, P.1.starProjection x⟫_𝕜 = re ⟪x, P.1.starProjection y⟫_𝕜 := by
    rw [← inner_starProjection_left_eq_right P.1 y x, inner_re_symm]
  simp only [map_add, inner_sub_left, inner_add_right, map_sub, re_mass, h]
  ring

private theorem reflected_cross (P : Projectable 𝕜 E) (x y : E) :
    letI := P.2
    re ⟪y - x, P.1.reflection (y + x)⟫_𝕜 =
      2 * (mass P y - mass P x) - (‖y‖ ^ 2 - ‖x‖ ^ 2) := by
  let _ := P.2
  change re ⟪y - x, P.1.reflection (y + x)⟫_𝕜 = _
  have h : re ⟪y - x, y + x⟫_𝕜 = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    simp only [inner_sub_left, inner_add_right, map_sub, map_add, inner_self_eq_norm_sq]
    rw [inner_re_symm (𝕜 := 𝕜) y x]
    ring
  rw [reflection_apply]
  have he (z : E) : ((2 : ℕ) • z) = (2 : 𝕜) • z := by simp [two_smul]
  rw [he, inner_sub_right, map_sub, inner_smul_right, ofNat_mul_re, mass_cross P x y, h]

private theorem align_reflection (u v : E) (h : ⟪u, v⟫_𝕜 = (re ⟪u, v⟫_𝕜 : 𝕜)) :
    ∃ P : Projectable 𝕜 E, (letI := P.2; re ⟪u, P.1.reflection v⟫_𝕜) = ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · exact ⟨⟨𝕜 ∙ u, inferInstance⟩, by simp [hu]⟩
  by_cases hv : v = 0
  · exact ⟨⟨𝕜 ∙ u, inferInstance⟩, by simp [hv]⟩
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  let z := ((‖v‖ / ‖u‖ : ℝ) : 𝕜) • u
  have hz : ‖z‖ = ‖v‖ := by
    simp [z, norm_smul, hu']
  have hre : ⟪z, v⟫_𝕜 = ⟪v, z⟫_𝕜 := by
    have hh : ⟪v, u⟫_𝕜 = ⟪u, v⟫_𝕜 := by
      calc
        ⟪v, u⟫_𝕜 = (starRingEnd 𝕜) ⟪u, v⟫_𝕜 := (inner_conj_symm _ _).symm
        _ = (re ⟪u, v⟫_𝕜 : 𝕜) := by
          calc
            (starRingEnd 𝕜) ⟪u, v⟫_𝕜 = (starRingEnd 𝕜) (re ⟪u, v⟫_𝕜 : 𝕜) := congrArg _ h
            _ = _ := conj_ofReal _
        _ = _ := h.symm
    simp [z, inner_smul_left, inner_smul_right, hh, mul_comm]
  let Q : Submodule 𝕜 E := 𝕜 ∙ (v + z)
  have hQ : Q.reflection v = z := by
    have hsum : v + z ∈ Q := mem_span_singleton_self _
    have hdiff : v - z ∈ Qᗮ := by
      apply (mem_orthogonal_singleton_iff_inner_left (𝕜 := 𝕜)).mpr
      rw [inner_sub_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hz, hre]
      ring
    have hfix := Q.reflection_mem_subspace_eq_self hsum
    have hneg := Q.reflection_mem_subspace_orthogonalComplement_eq_neg hdiff
    rw [map_add] at hfix
    rw [map_sub] at hneg
    have eq : Q.reflection v + Q.reflection v = z + z := by
      calc
        _ = (Q.reflection v + Q.reflection z) + (Q.reflection v - Q.reflection z) := by abel
        _ = (v + z) + -(v - z) := by rw [hfix, hneg]
        _ = _ := by abel
    apply (smul_right_injective E (show (2 : 𝕜) ≠ 0 by norm_num))
    simpa only [two_smul] using eq
  refine ⟨⟨Q, inferInstanceAs ((𝕜 ∙ (v + z)).HasOrthogonalProjection)⟩, ?_⟩
  change re ⟪u, Q.reflection v⟫_𝕜 = _
  rw [hQ, show z = (((‖v‖ / ‖u‖ : ℝ) : 𝕜) • u) by rfl,
    inner_smul_right, inner_self_eq_norm_sq_to_K, ← ofReal_pow, ← ofReal_mul, ofReal_re]
  field_simp

private theorem gap_exact (x y : E)
    (h : ⟪y - x, y + x⟫_𝕜 = (re ⟪y - x, y + x⟫_𝕜 : 𝕜)) :
    IsGreatest {t | ∃ P : Projectable 𝕜 E, mass P y - mass P x = t}
      ((‖y‖ ^ 2 - ‖x‖ ^ 2 + ‖y - x‖ * ‖y + x‖) / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := align_reflection (y - x) (y + x) h
    rw [reflected_cross] at hP
    exact ⟨P, by linarith⟩
  · rintro t ⟨P, rfl⟩
    let _ := P.2
    have hcs := (re_le_norm (⟪y - x, P.1.reflection (y + x)⟫_𝕜)).trans (norm_inner_le_norm _ _)
    rw [reflected_cross, LinearIsometryEquiv.norm_map] at hcs
    linarith

private theorem phase (z : 𝕜) : ∃ a : 𝕜, ‖a‖ = 1 ∧ a * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨(starRingEnd 𝕜) z / (‖z‖ : 𝕜), ?_, ?_⟩
  · simp [norm_div, hn]
  · rw [div_mul_eq_mul_div, RCLike.conj_mul, div_eq_iff (by exact_mod_cast hn)]
    ring

private theorem exact_sector (x y : E) :
    IsGreatest {t | ∃ P : Projectable 𝕜 E, mass P y - mass P x = t}
      ((‖y‖ ^ 2 - ‖x‖ ^ 2 +
        Real.sqrt ((‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 - 4 * ‖⟪x, y⟫_𝕜‖ ^ 2)) / 2) := by
  obtain ⟨a, ha, hz⟩ := phase ⟪x, y⟫_𝕜
  have hnorm : ‖a • y‖ = ‖y‖ := by rw [norm_smul, ha, one_mul]
  have hxy : ⟪x, a • y⟫_𝕜 = (‖⟪x, y⟫_𝕜‖ : 𝕜) := by rw [inner_smul_right, hz]
  have hyx : ⟪a • y, x⟫_𝕜 = (‖⟪x, y⟫_𝕜‖ : 𝕜) := by
    rw [← inner_conj_symm, hxy, conj_ofReal]
  have h : ⟪a • y - x, a • y + x⟫_𝕜 = (re ⟪a • y - x, a • y + x⟫_𝕜 : 𝕜) := by
    rw [inner_sub_left, inner_add_right, inner_add_right, hyx, hxy,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
    simp only [← ofReal_pow, ← ofReal_add, ← ofReal_sub, ofReal_re]
  have hs : ‖a • y - x‖ * ‖a • y + x‖ =
      Real.sqrt ((‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 - 4 * ‖⟪x, y⟫_𝕜‖ ^ 2) := by
    have hs0 : 0 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 - 4 * ‖⟪x, y⟫_𝕜‖ ^ 2 := by
      have hcs := norm_inner_le_norm (𝕜 := 𝕜) x y
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcs 2, sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)]
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq hs0, mul_pow,
        norm_sub_sq (𝕜 := 𝕜), norm_add_sq (𝕜 := 𝕜), hyx, ofReal_re, hnorm]
    · ring
    · positivity
  have hg := gap_exact x (a • y) h
  simp only [hs, hnorm, mass_scalar, ha, one_pow, one_mul] at hg
  exact hg


variable {J : Type*} [Fintype J] {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]

/-- For independently projected sector components, under zero captured mass of the first
vector, the greatest captured mass of the second is the sum of the squared residuals after
removing its component along the first in each sector. Division by zero is zero. -/
theorem zero_mass_maximum (x y : ∀ j, V j) :
    IsGreatest
      {t | ∃ P : ∀ j, Projectable 𝕜 (V j), (∑ j, mass (P j) (x j)) = 0 ∧
        (∑ j, mass (P j) (y j)) = t}
      (∑ j, (‖y j‖ ^ 2 - ‖⟪x j, y j⟫_𝕜‖ ^ 2 / ‖x j‖ ^ 2)) := by
  classical
  choose P hx hy using fun j => (zero_sector (𝕜 := 𝕜) (x j) (y j)).1
  refine ⟨⟨P, by simp [hx], Finset.sum_congr rfl fun j _ => hy j⟩, ?_⟩
  rintro t ⟨R, hz, rfl⟩
  apply Finset.sum_le_sum
  intro j hj
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mass_nonneg (R i) (x i))).mp hz j hj
  exact (zero_sector (x j) (y j)).2 ⟨R j, hzero, rfl⟩

/-- The largest signed difference of projected square norms is a sum of explicit
two-vector expressions, one for each independently projected sector. -/
theorem gap_maximum (x y : ∀ j, V j) :
    IsGreatest
      {t | ∃ P : ∀ j, Projectable 𝕜 (V j), (∑ j, (mass (P j) (y j) - mass (P j) (x j))) = t}
      (∑ j, ((‖y j‖ ^ 2 - ‖x j‖ ^ 2 +
        Real.sqrt ((‖x j‖ ^ 2 + ‖y j‖ ^ 2) ^ 2 - 4 * ‖⟪x j, y j⟫_𝕜‖ ^ 2)) / 2)) := by
  classical
  choose P hP using fun j => (exact_sector (𝕜 := 𝕜) (x j) (y j)).1
  refine ⟨⟨P, Finset.sum_congr rfl fun j _ => hP j⟩, ?_⟩
  rintro t ⟨R, rfl⟩
  exact Finset.sum_le_sum fun j _ => (exact_sector (x j) (y j)).2 ⟨R j, rfl⟩

end D5.S3.Quantum.Algebra.Comparison.SectorProjectionBounds
