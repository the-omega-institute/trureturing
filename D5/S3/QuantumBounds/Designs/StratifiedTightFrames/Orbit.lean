/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/Orbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Permutation averages of squared Gram entries and centered moments. -/

import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames

variable {𝕜 : Type*} [RCLike 𝕜]
variable {D N : ℕ}

private theorem row_sum (A : Frames 𝕜 D N) (hA : IsUNTF A) (i : Fin N) :
    ∑ j, sqGram A i j = (N : ℝ) / D := by
  let G := Aᴴ * A
  have hG : Gᴴ = G := by simp [G, Matrix.conjTranspose_mul]
  have hmul : (G * G) i i = (N : 𝕜) / D := by
    have heq : G * G = ((N : 𝕜) / D) • G := by
      calc
        G * G = Aᴴ * (A * Aᴴ) * A := by simp [G, Matrix.mul_assoc]
        _ = _ := by
          rw [hA.2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [heq, Matrix.smul_apply, smul_eq_mul]
    change (N : 𝕜) / D * (Aᴴ * A) i i = (N : 𝕜) / D
    rw [hA.1 i, mul_one]
  have hsum : (∑ j, (sqGram A i j : 𝕜)) = (N : 𝕜) / D := by
    rw [← hmul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hstar : star (G i j) = G j i := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hG j) i
    rw [← hstar]
    simpa only [RCLike.star_def, RCLike.ofReal_pow, sqGram, G] using
      (RCLike.mul_conj (G i j)).symm
  have hcast : (((N : ℝ) / D : ℝ) : 𝕜) = (N : 𝕜) / D := by
    simp only [RCLike.ofReal_div, RCLike.ofReal_natCast]
  rw [← hcast, ← map_sum] at hsum
  exact RCLike.ofReal_injective hsum

private theorem off_diagonal_row_sum (A : Frames 𝕜 D N) (hA : IsUNTF A) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, sqGram A i j = (N : ℝ) / D - 1 := by
  have hdiag : sqGram A i i = 1 := by simp [sqGram, hA.1 i]
  have h := Finset.sum_erase_add Finset.univ (sqGram A i) (Finset.mem_univ i)
  rw [hdiag, row_sum A hA i] at h
  linarith

private theorem orbit_row_constant (A : Frames 𝕜 D N) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) :
    (∑ σ : Equiv.Perm (Fin N), sqGram A (σ i) (σ j)) =
      ∑ σ : Equiv.Perm (Fin N), sqGram A (σ i) (σ k) := by
  let τ := Equiv.swap j k
  have hi : τ i = i := Equiv.swap_apply_of_ne_of_ne hij hik
  have hj : τ j = k := Equiv.swap_apply_left j k
  symm
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (by
    intro σ
    change sqGram A (σ i) (σ k) = sqGram A ((σ * τ) i) ((σ * τ) j)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, hj])

private theorem permuted_row_sum (A : Frames 𝕜 D N) (hA : IsUNTF A)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, sqGram A (σ i) (σ j) = (N : ℝ) / D - 1 := by
  rw [← off_diagonal_row_sum A hA (σ i)]
  apply Finset.sum_equiv σ
  · intro j
    simp
  · intro j _
    rfl

/-- The full permutation sum of each squared off-diagonal Gram entry. -/
theorem orbit_sum_sqGram (A : Frames 𝕜 D N) (hA : IsUNTF A)
    (hD : 0 < D) (hN : 1 < N) {i j : Fin N} (hij : i ≠ j) :
    (∑ σ : Equiv.Perm (Fin N), sqGram A (σ i) (σ j)) =
      (N.factorial : ℝ) * target D N := by
  let orbit (k : Fin N) := ∑ σ : Equiv.Perm (Fin N), sqGram A (σ i) (σ k)
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have h : ((N : ℝ) - 1) * orbit j = (N.factorial : ℝ) * ((N : ℝ) / D - 1) := by
    calc
      _ = ∑ k ∈ Finset.univ.erase i, orbit j := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ∑ k ∈ Finset.univ.erase i, orbit k := by
        apply Finset.sum_congr rfl
        intro k hk
        exact orbit_row_constant A hij (Finset.ne_of_mem_erase hk).symm
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ k ∈ Finset.univ.erase i, sqGram A (σ i) (σ k) :=
        Finset.sum_comm
      _ = _ := by
        simp only [permuted_row_sum A hA, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  change orbit j = _
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hN'))
  rw [h, target]
  field_simp

private theorem continuous_sqGram (i j : Fin N) :
    Continuous (fun A : Frames 𝕜 D N => sqGram A i j) := by
  exact ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_elem i j).norm.pow 2

/-- Each unordered pair is represented by its strictly increasing ordered pair. -/
abbrev Labels (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

noncomputable def moment (A : UNTF 𝕜 D N) (p : Labels N) : ℝ :=
  sqGram A.val p.val.1 p.val.2 - target D N

theorem continuous_moment : Continuous (moment (𝕜 := 𝕜) (D := D) (N := N)) :=
  continuous_pi fun p => ((continuous_sqGram p.val.1 p.val.2).comp
    continuous_subtype_val).sub continuous_const

/-- Precomposition of synthesis columns by an index permutation. -/
def permute (σ : Equiv.Perm (Fin N)) (A : UNTF 𝕜 D N) : UNTF 𝕜 D N :=
  ⟨A.val.submatrix id σ, by
    constructor
    · intro i
      rw [Matrix.conjTranspose_submatrix,
        ← Matrix.submatrix_mul _ _ σ id σ Function.bijective_id]
      exact A.property.1 (σ i)
    · rw [Matrix.conjTranspose_submatrix,
        ← Matrix.submatrix_mul _ _ id σ id σ.bijective]
      exact A.property.2⟩

theorem permute_one (A : UNTF 𝕜 D N) : permute 1 A = A :=
  Subtype.ext rfl

private theorem sqGram_permute (σ : Equiv.Perm (Fin N)) (A : UNTF 𝕜 D N) (i j : Fin N) :
    sqGram (permute σ A).val i j = sqGram A.val (σ i) (σ j) := by
  rw [sqGram_eq_inner, sqGram_eq_inner]
  rfl

private theorem sqGram_flip (A : Frames 𝕜 D N) (i j : Fin N) :
    sqGram A i j = sqGram A j i := by
  rw [sqGram_eq_inner, sqGram_eq_inner, norm_inner_symm]

noncomputable def momentVector (A : UNTF 𝕜 D N) : EuclideanSpace ℝ (Labels N) :=
  WithLp.toLp 2 (moment A)

theorem continuous_momentVector :
    Continuous (momentVector (𝕜 := 𝕜) (D := D) (N := N)) :=
  Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Labels N => ℝ)) continuous_moment

theorem sum_momentVector_orbit (hD : 0 < D) (hN : 1 < N) (A : UNTF 𝕜 D N) :
    (∑ σ : Equiv.Perm (Fin N), momentVector (permute σ A)) = 0 := by
  ext p
  change (∑ σ : Equiv.Perm (Fin N), momentVector (permute σ A)) p = 0
  simp only [WithLp.ofLp_sum, Finset.sum_apply, momentVector,
    moment, sqGram_permute, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    orbit_sum_sqGram A.val A.property hD hN p.property.ne, sub_self]

theorem isSUNTF_of_sum_momentVector_eq_zero {R : ℕ} (hR : 0 < R)
    (A : Fin R → UNTF 𝕜 D N) (hz : ∑ r, momentVector (A r) = 0) :
    IsSUNTF (fun r => (A r).val) := by
  refine ⟨hR, fun r => (A r).property, ?_⟩
  have hincreasing (i j : Fin N) (hij : i < j) :
      (∑ r, sqGram (A r).val i j) / (R : ℝ) = target D N := by
    have h := congrArg (fun x : EuclideanSpace ℝ (Labels N) => x ⟨(i, j), hij⟩) hz
    simp only [WithLp.ofLp_sum, Finset.sum_apply, momentVector,
      PiLp.zero_apply, moment, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_eq_zero] at h
    rw [h, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hR.ne')]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hincreasing i j hlt
  · simp_rw [sqGram_flip _ i j]
    exact hincreasing j i hgt

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames
