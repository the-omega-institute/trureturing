/- GID: D5/S3/Geometry/PositiveKernels/CharacterSignGram
   generality: G
   mirror-B: D5/B/S3/Geometry/PositiveKernels/CharacterSignGram
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Classify zeros, separation, and exact finite Gram rank for character-sign kernels. -/

module

import OmegaBuild.Commands
public import D5.S3.Geometry.FixedCarrierGramRank.Upper
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-!
A rational phase and sign give a rank-four Gram certificate on an additive group.
Its exact finite-sample rank is the dimension of the span of the active feature columns.
The subtraction laws let callers use characters already given in unbundled form.
-/

compile_only_with_mathlib

set_option autoImplicit false

public section

namespace Omega.Geometry.FixedCarrierGramRank.CharacterGram

open scoped BigOperators Matrix

variable {G : Type*} [AddGroup G] {q w : ℚ}
variable {χ : G → unitary (Plane q)} {σ : G → ℚ}

/-- The rational overlap of a phase and a sign, with the constant coordinate included. -/
@[expose] def kernel (χ : G → unitary (Plane q)) (σ : G → ℚ) (w : ℚ) (x y : G) : ℚ :=
  (1 + w * (χ (x - y)).val.re + (1 - w) * σ (x - y)) / 2

/-- The constant, phase real part, phase imaginary part, and sign on the sample. -/
@[expose] def sampleFeatures {G ι : Type*} {q : ℚ}
    (χ : G → unitary (Plane q)) (σ : G → ℚ) (v : ι → G) (k : Fin 4) (i : ι) : ℝ :=
  ![1, (χ (v i)).val.re, (χ (v i)).val.im, σ (v i)] k

/-- Diagonal coefficients of the four sample features. -/
@[expose] noncomputable def featureWeights (q w : ℚ) : Fin 4 → ℝ :=
  ![1 / 2, (w : ℝ) / 2, (q : ℝ) * w / 2, (1 - (w : ℝ)) / 2]

/-- The unscaled feature columns of nonzero weight that are nonzero on the sample. -/
def activeFeatures {ι : Type*} (f : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ) : Set (ι → ℝ) :=
  f '' {k | c k ≠ 0 ∧ f k ≠ 0}

variable (hχ : ∀ x y, χ (x - y) = χ x / χ y)
variable (hσ : ∀ x y, σ (x - y) = σ x * σ y)
variable (hσsq : ∀ x, σ x ^ 2 = 1)

include hχ in
private theorem phase_at_zero : χ 0 = 1 := by
  simpa using hχ (0 : G) 0

include hσ hσsq in
private theorem sign_at_zero : σ 0 = 1 := by
  simpa only [sub_self, ← pow_two, hσsq] using hσ (0 : G) 0

include hχ hσ in
/-- The rational weighted dot product of the four feature coordinates. -/
private theorem kernel_apply (w : ℚ) (x y : G) :
    kernel χ σ w x y =
      (1 + w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
        (1 - w) * (σ x * σ y)) / 2 := by
  rw [kernel, hχ, ← plane_re_div, hσ]

include hχ hσ in
private theorem kernel_symmetric (w : ℚ) (x y : G) : kernel χ σ w x y = kernel χ σ w y x := by
  rw [kernel_apply hχ hσ, kernel_apply hχ hσ]
  ring

private theorem kernel_translate (χ : G → unitary (Plane q)) (σ : G → ℚ) (w : ℚ) (x y a : G) :
    kernel χ σ w (x + a) (y + a) = kernel χ σ w x y := by
  rw [kernel, kernel, add_sub_add_right_eq_sub]

include hχ hσ hσsq in
private theorem kernel_normalized (w : ℚ) (x : G) : kernel χ σ w x x = 1 := by
  rw [kernel, sub_self, phase_at_zero hχ, sign_at_zero hσ hσsq]
  change (1 + w * 1 + (1 - w) * 1) / 2 = 1
  ring

omit [AddGroup G] in
private theorem sign_bounds (hσsq : ∀ x, σ x ^ 2 = 1) (x : G) : -1 ≤ σ x ∧ σ x ≤ 1 := by
  constructor <;> nlinarith only [hσsq x]

include hσsq in
private theorem kernel_bounds (hq : 0 ≤ q) (hw : 0 ≤ w) (hw₁ : w ≤ 1) (x y : G) :
    0 ≤ kernel χ σ w x y ∧ kernel χ σ w x y ≤ 1 := by
  obtain ⟨hphase₀, hphase₁⟩ := abs_le.mp (plane_re_bound hq (χ (x - y)))
  obtain ⟨hsign₀, hsign₁⟩ := sign_bounds hσsq (x - y)
  have hs := sub_nonneg.mpr hw₁
  unfold kernel
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hphase₀ hw, mul_le_mul_of_nonneg_left hsign₀ hs]
  · linarith only [mul_le_mul_of_nonneg_left hphase₁ hw, mul_le_mul_of_nonneg_left hsign₁ hs]

private theorem weighted_eq_one_iff {a b : ℚ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hw : 0 < w) (hw₁ : w ≤ 1) :
    w * a + (1 - w) * b = 1 ↔ a = 1 ∧ (w = 1 ∨ b = 1) := by
  constructor
  · intro h
    have hA := mul_nonneg hw.le (sub_nonneg.mpr ha)
    have hB := mul_nonneg (sub_nonneg.mpr hw₁) (sub_nonneg.mpr hb)
    have hsum : w * (1 - a) + (1 - w) * (1 - b) = 0 := by linarith only [h]
    have hzA : w * (1 - a) = 0 := by linarith only [hB, hsum, hA]
    have hzB : (1 - w) * (1 - b) = 0 := by linarith only [hA, hsum, hB]
    have ha' := (mul_eq_zero.mp hzA).resolve_left hw.ne'
    exact ⟨by linarith only [ha'], (mul_eq_zero.mp hzB).imp
      (fun h' => by linarith only [h']) (fun h' => by linarith only [h'])⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> ring

private theorem phase_im_zero_of_sq_re {u : unitary (Plane q)}
    (hq : 0 < q) (h : u.val.re ^ 2 = 1) : u.val.im = 0 := by
  have hz : q * u.val.im ^ 2 = 0 := by linarith only [plane_norm u, h]
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ((mul_eq_zero.mp hz).resolve_left hq.ne')

private theorem phase_re_eq_one_iff {u : unitary (Plane q)} (hq : 0 < q) :
    u.val.re = 1 ↔ u = 1 := by
  constructor
  · intro h
    have hi := phase_im_zero_of_sq_re hq (by rw [h, one_pow])
    exact Subtype.ext (QuadraticAlgebra.ext h hi)
  · rintro rfl
    rfl

private theorem phase_re_eq_neg_one_iff {u : unitary (Plane q)} (hq : 0 < q) :
    u.val.re = -1 ↔ u = -1 := by
  constructor
  · intro h
    have hi := phase_im_zero_of_sq_re hq (by rw [h]; norm_num)
    exact Subtype.ext (QuadraticAlgebra.ext h hi)
  · rintro rfl
    rfl

/-- Equality to one requires each positively weighted character to be at the identity. -/
private theorem kernel_eq_one_iff (hq : 0 < q) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hσsq : ∀ x, σ x ^ 2 = 1) (x y : G) :
    kernel χ σ w x y = 1 ↔ χ (x - y) = 1 ∧ (w = 1 ∨ σ (x - y) = 1) := by
  have ha := (abs_le.mp (plane_re_bound hq.le (χ (x - y)))).2
  have hb := (sign_bounds hσsq (x - y)).2
  unfold kernel
  rw [show (1 + w * (χ (x - y)).val.re + (1 - w) * σ (x - y)) / 2 = 1 ↔
      w * (χ (x - y)).val.re + (1 - w) * σ (x - y) = 1 by constructor <;> intro h <;> linarith]
  rw [weighted_eq_one_iff ha hb hw hw₁, phase_re_eq_one_iff hq]

/-- Equality to zero requires each positively weighted character to be at minus one. -/
theorem kernel_eq_zero_iff (hq : 0 < q) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hσsq : ∀ x, σ x ^ 2 = 1) (x y : G) :
    kernel χ σ w x y = 0 ↔ χ (x - y) = -1 ∧ (w = 1 ∨ σ (x - y) = -1) := by
  have ha : -(χ (x - y)).val.re ≤ 1 := by
    linarith only [(abs_le.mp (plane_re_bound hq.le (χ (x - y)))).1]
  have hb : -σ (x - y) ≤ 1 := by
    linarith only [(sign_bounds hσsq (x - y)).1]
  unfold kernel
  rw [show (1 + w * (χ (x - y)).val.re + (1 - w) * σ (x - y)) / 2 = 0 ↔
      w * (-(χ (x - y)).val.re) + (1 - w) * (-σ (x - y)) = 1 by
    constructor <;> intro h <;> linarith]
  rw [weighted_eq_one_iff ha hb hw hw₁, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg,
    phase_re_eq_neg_one_iff hq]

private theorem featureWeights_nonneg (hw : 0 ≤ w) (hqw : 0 ≤ q * w) (hw₁ : w ≤ 1)
    (k : Fin 4) : 0 ≤ featureWeights q w k := by
  have hwR : 0 ≤ (w : ℝ) := by exact_mod_cast hw
  have hqwR : 0 ≤ (q : ℝ) * (w : ℝ) := by exact_mod_cast hqw
  have hsR : 0 ≤ 1 - (w : ℝ) := by exact_mod_cast sub_nonneg.mpr hw₁
  fin_cases k <;> simp [featureWeights, Matrix.cons_val] <;> positivity

include hχ hσ in
private theorem kernel_factor {ι : Type*} (v : ι → G) :
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    (Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)) =
      F * Matrix.diagonal (featureWeights q w) * Fᵀ := by
  dsimp only
  ext i j
  rw [Matrix.of_apply, kernel_apply hχ hσ, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.of_apply, sampleFeatures, featureWeights, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  push_cast
  ring

private theorem weighted_span {ι : Type*} (f : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ)
    (hc : ∀ k, 0 ≤ c k) :
    Submodule.span ℝ (Set.range fun k => Real.sqrt (c k) • f k) =
      Submodule.span ℝ (activeFeatures f c) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    by_cases hk : c k = 0
    · simp [hk]
    by_cases hf : f k = 0
    · simp [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ⟨hk, hf⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, ⟨hk, _⟩, rfl⟩
    have hs : Real.sqrt (c k) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hc k) hk.symm)).ne'
    have hspan : Submodule.span ℝ {Real.sqrt (c k) • f k} ≤
        Submodule.span ℝ (Set.range fun j => Real.sqrt (c j) • f j) :=
      Submodule.span_mono (by simp)
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hs)] at hspan
    exact hspan (Submodule.mem_span_singleton_self _)

/-- On a finite sample, the real Gram rank is the dimension spanned by the active features. -/
theorem rank_eq_finrank_activeFeatures {G ι : Type*} [AddGroup G] [Fintype ι]
    {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (hχ : ∀ x y, χ (x - y) = χ x / χ y) (hσ : ∀ x y, σ (x - y) = σ x * σ y)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hw₁ : w ≤ 1) (v : ι → G) :
    (Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)).rank =
      Module.finrank ℝ
        (Submodule.span ℝ (activeFeatures (sampleFeatures χ σ v) (featureWeights q w))) := by
  classical
  let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
  let D := Matrix.diagonal fun k => Real.sqrt (featureWeights q w k)
  have hc := featureWeights_nonneg hw (mul_nonneg hq hw) hw₁
  have hD : D * D = Matrix.diagonal (featureWeights q w) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    exact Real.mul_self_sqrt (hc k)
  have hfactor : (Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)) =
      (F * D) * (F * D)ᵀ := by
    rw [kernel_factor hχ hσ, Matrix.transpose_mul, Matrix.diagonal_transpose,
      ← Matrix.mul_assoc, Matrix.mul_assoc F D D, hD]
  have hcols : (F * D).col = fun k =>
      Real.sqrt (featureWeights q w k) • sampleFeatures χ σ v k := by
    funext k i
    change (F * D) i k = _
    rw [Matrix.mul_diagonal, mul_comm]
    rfl
  rw [hfactor, Matrix.rank_self_mul_transpose, Matrix.rank_eq_finrank_span_cols, hcols,
    weighted_span _ _ hc]

include hχ hσ in
/-- PSD and rank on arbitrary finite samples, including repeated points and the empty sample. -/
theorem kernel_gram (hq : 0 ≤ q) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    {ι : Type*} [Fintype ι] (v : ι → G) :
    let M := Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)
    M.PosSemidef ∧ M.rank ≤ 4 := by
  classical
  let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
  have hsub : activeFeatures (sampleFeatures χ σ v) (featureWeights q w) ⊆ Set.range F.col := by
    rintro _ ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  dsimp only
  constructor
  · rw [kernel_factor hχ hσ]
    have hD : (Matrix.diagonal (featureWeights q w)).PosSemidef :=
      Matrix.PosSemidef.diagonal (featureWeights_nonneg hw (mul_nonneg hq hw) hw₁)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same F
  · rw [rank_eq_finrank_activeFeatures hχ hσ hq hw hw₁, ← Fintype.card_fin 4]
    exact (Submodule.finrank_mono (Submodule.span_mono hsub)).trans
      ((Matrix.rank_eq_finrank_span_cols F).symm ▸ Matrix.rank_le_card_width F)

include hχ hσ hσsq in
/-- The joint kernel must be trivial when both characters have positive weight.
At weight one the criterion involves the phase alone. -/
theorem isGramKernel_iff (hq : 0 < q) (hw : 0 < w) (hw₁ : w ≤ 1) :
    IsGramKernel 4 (kernel χ σ w) ↔ ∀ g, χ g = 1 → (w = 1 ∨ σ g = 1) → g = 0 := by
  constructor
  · intro hK g hg hs
    apply hK.separates g 0
    exact (kernel_eq_one_iff hq hw hw₁ hσsq g 0).mpr (by simpa only [sub_zero] using And.intro hg hs)
  · intro hjoint
    exact {
      symmetric := kernel_symmetric hχ hσ w
      translate := kernel_translate χ σ w
      normalized := kernel_normalized hχ hσ hσsq w
      bounds := kernel_bounds hσsq hq.le hw.le hw₁
      separates := fun x y h => by
        obtain ⟨hphase, hsign⟩ := (kernel_eq_one_iff hq hw hw₁ hσsq x y).mp h
        exact sub_eq_zero.mp (hjoint (x - y) hphase hsign)
      psd := fun _ v => (kernel_gram hχ hσ hq.le hw.le hw₁ v).1
      rank := fun _ v => (kernel_gram hχ hσ hq.le hw.le hw₁ v).2 }

end Omega.Geometry.FixedCarrierGramRank.CharacterGram
