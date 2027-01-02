/- GID: D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.PosDef, mathlib/module/Mathlib.RingTheory.RootsOfUnity.Complex, mathlib/module/Mathlib.Algebra.Ring.GeomSum]
   utility: none
   digest: Actual state-adapted rank-one Fourier POVMs, uniform Born probabilities, nonzero diagonal determinant and cyclic block separation. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/- Library-first: protected Measurement/QutritRankOneMicOrthogonalPairs and
   Measurement/PovmOutcomeLowerBound give existing rank-one MIC and outcome-count
   frameworks. The actual matrix normalization and block separation below use
   pinned Mathlib Matrix.PosDef and PrimitiveRoot complex roots; no independent
   informational-completeness assumption is added. The full determinant stability
   and all-state extremality theorem are in the accompanying written dossier. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators ComplexOrder
open Matrix
namespace D5.S3.Quantum.Measurement.IntrinsicRandomness.AllStateMIC

/-- State-adapted weights, in the eigenbasis of the density operator. -/
def weight {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (b i : Fin d) : ℝ :=
  (d : ℝ)⁻¹ + e * ((if b = i then 1 else 0) - p b)

/-- The actual diagonal block of the state-adapted Fourier effects. -/
def weightMatrix {d : ℕ} (p : Fin d → ℝ) (e : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun b i => weight p e b i

theorem column_sum {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (hp : ∑ b, p b = 1) (i : Fin d) :
    ∑ b, weight p e b i = 1 := by
  classical
  unfold weight
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp, sub_self, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

theorem weighted_row_sum {d : ℕ} (p : Fin d → ℝ) (e : ℝ)
    (hp : ∑ i, p i = 1) (b : Fin d) :
    ∑ i, weight p e b i * p i = (d : ℝ)⁻¹ := by
  classical
  simp only [weight, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hp, mul_one, sub_self, mul_zero, add_zero]

theorem weight_positive {d : ℕ} (p : Fin d → ℝ) (e : ℝ)
    (hp : ∀ b, 0 ≤ p b) (hs : ∑ b, p b = 1)
    (he : 0 < e) (hsmall : e < (d : ℝ)⁻¹) (b i : Fin d) :
    0 < weight p e b i := by
  classical
  have hb : p b ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ b)
  unfold weight
  split_ifs <;> nlinarith [mul_nonneg he.le (sub_nonneg.mpr hb), mul_nonneg he.le (hp b)]

theorem mulVec_formula {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (x : Fin d → ℝ)
    (b : Fin d) :
    (weightMatrix p e *ᵥ x) b =
      (d : ℝ)⁻¹ * (∑ i, x i) + e * (x b - p b * (∑ i, x i)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, weightMatrix, weight, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The exact kernel argument works on the genuine state-adapted weight matrix. -/
theorem weight_kernel_zero {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (hp : ∑ b, p b = 1) (he : e ≠ 0) (x : Fin d → ℝ)
    (hx : weightMatrix p e *ᵥ x = 0) : x = 0 := by
  classical
  have hs : ∑ i, x i = 0 := by
    have h : ∑ b, (weightMatrix p e *ᵥ x) b = ∑ i, x i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul]
      change (∑ b, weight p e b i) * x i = x i
      rw [column_sum p e hp i, one_mul]
    rw [hx] at h
    simpa using h.symm
  funext b
  have hb := congrFun hx b
  rw [mulVec_formula, hs] at hb
  simpa [he] using hb

private def root (d : ℕ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / d)

private theorem root_primitive (d : ℕ) [NeZero d] :
    IsPrimitiveRoot (root d) d :=
  Complex.isPrimitiveRoot_exp d (NeZero.ne d)

private theorem root_norm (d : ℕ) [NeZero d] : ‖root d‖ = 1 :=
  (root_primitive d).norm'_eq_one (NeZero.ne d)

private theorem unit_mul_star (x : ℂ) (hx : ‖x‖ = 1) : x * star x = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hx]
  norm_num

/-- Exact column orthogonality of the actual cyclic Fourier characters. -/
theorem cyclic_orthogonality {d : ℕ} [NeZero d] (i k : Fin d) :
    ∑ j : Fin d, (root d ^ (i.val * j.val)) * star (root d ^ (k.val * j.val)) =
      if i = k then (d : ℂ) else 0 := by
  classical
  let z := root d
  let r := z ^ i.val * star (z ^ k.val)
  have hrpow : r ^ d = 1 := by
    dsimp only [r]
    rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul,
      Nat.mul_comm i.val d, Nat.mul_comm k.val d, pow_mul, pow_mul]
    rw [(root_primitive d).pow_eq_one]
    simp
  have hterm (j : Fin d) :
      z ^ (i.val * j.val) * star (z ^ (k.val * j.val)) = r ^ j.val := by
    simp only [r, mul_pow, ← pow_mul, ← star_pow]
  change (∑ j : Fin d, z ^ (i.val * j.val) * star (z ^ (k.val * j.val))) = _
  simp only [hterm]
  by_cases hik : i = k
  · subst k
    have hr : r = 1 := unit_mul_star (z ^ i.val) (by simp [z, root_norm])
    simp [hr]
  · have hr : r ≠ 1 := by
      intro h
      have hkunit : star (z ^ k.val) * z ^ k.val = 1 := by
        rw [mul_comm]
        exact unit_mul_star _ (by simp [z, root_norm])
      have hEq : z ^ i.val = z ^ k.val := by
        calc
          z ^ i.val = (z ^ i.val * star (z ^ k.val)) * z ^ k.val := by rw [mul_assoc, hkunit, mul_one]
          _ = z ^ k.val := by change r * z ^ k.val = _; rw [h, one_mul]
      exact hik (Fin.ext ((root_primitive d).pow_inj i.isLt k.isLt hEq))
    simp only [hik, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j)]
    have h := geom_sum_mul r d
    rw [hrpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hr)

/-- The literal amplitude with a state-dependent weight and an exact large-root chirp. -/
def baseVector {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (b i : Fin d) : ℂ :=
  (Real.sqrt (weight p e b i / d) : ℂ) * root (2^(d+2)) ^ (b.val * 2^i.val)

/-- The actual d-squared effects, each defined as a rank-one outer product. -/
def effects {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (b j : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  let v := fun i : Fin d => baseVector p e b i * root d ^ (i.val * j.val)
  Matrix.vecMulVec v (star v)

private theorem baseVector_sq {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (b i : Fin d)
    (h : 0 ≤ weight p e b i / d) :
    baseVector p e b i * star (baseVector p e b i) = (weight p e b i / d : ℝ) := by
  have : NeZero (2^(d+2) : ℕ) := ⟨by positivity⟩
  let c := root (2^(d+2)) ^ (b.val * 2^i.val)
  have hc : c * star c = 1 := unit_mul_star _ (by simp [c, root_norm])
  change (↑(Real.sqrt (weight p e b i / d)) * c) *
      star (↑(Real.sqrt (weight p e b i / d)) * c) = _
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  change (↑(Real.sqrt (weight p e b i / d)) * c) *
      (star c * ↑(Real.sqrt (weight p e b i / d))) = _
  rw [← mul_assoc, mul_assoc _ c, hc, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt h]

theorem effects_entry {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (b j i k : Fin d) :
    effects p e b j i k = (baseVector p e b i * star (baseVector p e b k)) *
      (root d ^ (i.val * j.val) * star (root d ^ (k.val * j.val))) := by
  simp only [effects, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  ring

theorem effects_posSemidef {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (b j : Fin d) :
    (effects p e b j).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem effects_diagonal {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (b j i : Fin d) (h : 0 ≤ weight p e b i / d) :
    effects p e b j i i = (weight p e b i / d : ℝ) := by
  rw [effects_entry, baseVector_sq p e b i h,
    unit_mul_star _ (by simp [root_norm]), mul_one]

/-- Literal state-weighted Born probabilities, for every Fourier outcome. -/
theorem uniform_probability {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (hp : ∑ i, p i = 1) (hn : ∀ b i, 0 ≤ weight p e b i / d)
    (b j : Fin d) :
    Matrix.trace (Matrix.diagonal (fun i => (p i : ℂ)) * effects p e b j) =
      ((d : ℂ)^2)⁻¹ := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, effects_diagonal p e b j _ (hn b _)]
  norm_cast
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [show (∑ i, p i * weight p e b i) = (d : ℝ)⁻¹ by
    simpa only [mul_comm] using weighted_row_sum p e hp b]
  push_cast
  ring

/-- The complete state-adapted effects sum to the identity exactly. -/
theorem effects_normalized {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (hp : ∑ i, p i = 1) (hn : ∀ b i, 0 ≤ weight p e b i / d) :
    ∑ b, ∑ j, effects p e b j = 1 := by
  classical
  ext i k
  simp only [Matrix.sum_apply, effects_entry, ← Finset.mul_sum, cyclic_orthogonality,
    Matrix.one_apply]
  by_cases hik : i = k
  · subst k
    simp only [ite_true, baseVector_sq p e _ _ (hn _ _)]
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    norm_cast
    simp only [div_mul_cancel₀ _ hd, column_sum p e hp]
  · simp [hik]

/-- The diagonal block has genuinely nonzero determinant. -/
theorem weight_det_ne_zero {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (hp : ∑ i, p i = 1) (he : e ≠ 0) : (weightMatrix p e).det ≠ 0 := by
  have hInj : Function.Injective (weightMatrix p e).mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply weight_kernel_zero p e hp he
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)).ne_zero

/-- Each actual effect has rank exactly one, with no positivity assumption on the
state beyond the strict positivity of the constructed weights. -/
theorem effects_rank_one {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (b j : Fin d) (hn : ∀ i, 0 < weight p e b i / d) :
    (effects p e b j).rank = 1 := by
  let E := effects p e b j
  have hle : E.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hne : E.rank ≠ 0 := by
    intro h
    have hz : E.mulVecLin = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hv := congrFun (LinearMap.congr_fun hz (Pi.single i 1)) i
    simp only [LinearMap.zero_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hv
    change effects p e b j i i = 0 at hv
    rw [effects_diagonal p e b j i (hn i).le] at hv
    exact (ne_of_gt (hn i)) (by exact_mod_cast hv)
  change E.rank = 1
  omega

/-- Every probability vector, including rank deficient ones, gives an actual
normalized rank-one POVM with all d squared weighted Born probabilities equal. -/
theorem uniform_rank_one_povm {d : ℕ} [NeZero d]
    (p : Fin d → ℝ) (e : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : 0 < e) (hsmall : e < (d : ℝ)⁻¹) :
    (∀ b j, (effects p e b j).PosSemidef ∧ (effects p e b j).rank = 1) ∧
      (∑ a : Fin d × Fin d, effects p e a.1 a.2 = 1) ∧
      (∀ b j, Matrix.trace (Matrix.diagonal (fun i => (p i : ℂ)) * effects p e b j) =
        ((d : ℂ)^2)⁻¹) ∧ (weightMatrix p e).det ≠ 0 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hw (b i : Fin d) : 0 < weight p e b i / d :=
    div_pos (weight_positive p e hp hs he hsmall b i) hd
  refine ⟨fun b j => ⟨effects_posSemidef p e b j, effects_rank_one p e b j (hw b)⟩,
    ?_, fun b j => uniform_probability p e hs (fun b i => (hw b i).le) b j,
    weight_det_ne_zero p e hs he.ne'⟩
  rw [Fintype.sum_prod_type]
  exact effects_normalized p e hs (fun b i => (hw b i).le)

/-- Frequency ratio between two literal cyclic Fourier coordinates. -/
def phaseRatio {d : ℕ} (i k : Fin d) : ℂ :=
  root d ^ i.val * star (root d ^ k.val)

private theorem phaseRatio_pow {d : ℕ} [NeZero d] (i k : Fin d) :
    phaseRatio i k ^ d = 1 := by
  unfold phaseRatio
  rw [mul_pow, ← pow_mul, ← star_pow, ← pow_mul,
    Nat.mul_comm i.val d, Nat.mul_comm k.val d, pow_mul, pow_mul,
    (root_primitive d).pow_eq_one]
  simp

/-- Actual Fourier extraction of a cyclic diagonal at frequency delta. -/
def fourierBlock {d : ℕ} (p : Fin d → ℝ) (e : ℝ) (b delta : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ j : Fin d, star (root d ^ (delta.val * j.val)) • effects p e b j

/-- Each entry of the actual Fourier-extracted operator vanishes off its
frequency diagonal; the retained coefficient is the literal chirped amplitude. -/
theorem fourierBlock_entry {d : ℕ} [NeZero d] (p : Fin d → ℝ) (e : ℝ)
    (b delta i k : Fin d) :
    fourierBlock p e b delta i k =
      if phaseRatio i k = root d ^ delta.val then
        (d : ℂ) * (baseVector p e b i * star (baseVector p e b k))
      else 0 := by
  classical
  let a := phaseRatio i k
  let z := root d ^ delta.val
  let r := a * star z
  let c := baseVector p e b i * star (baseVector p e b k)
  have hzu : z * star z = 1 := unit_mul_star z (by simp [z, root_norm])
  have hr : r ^ d = 1 := by
    dsimp only [r]
    rw [mul_pow, show a ^ d = 1 from phaseRatio_pow i k,
      ← star_pow, show z ^ d = 1 by
        dsimp only [z]
        rw [← pow_mul, Nat.mul_comm, pow_mul, (root_primitive d).pow_eq_one, one_pow]]
    simp
  have hterm (j : Fin d) :
      star (root d ^ (delta.val * j.val)) * effects p e b j i k = c * r ^ j.val := by
    rw [effects_entry]
    simp only [r, a, z, c, phaseRatio, mul_pow, ← pow_mul, ← star_pow]
    ring
  have hsum : fourierBlock p e b delta i k = c * ∑ j : Fin d, r ^ j.val := by
    simp only [fourierBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hterm, Finset.mul_sum]
  rw [hsum]
  by_cases hz : a = z
  · have hr1 : r = 1 := by rw [show r = a * star z from rfl, hz, hzu]
    change c * (∑ j : Fin d, r ^ j.val) = if a = z then (d:ℂ)*c else 0
    simp [hz, hr1, mul_comm]
  · have hr1 : r ≠ 1 := by
      intro h
      apply hz
      calc
        a = (a * star z) * z := by rw [mul_assoc, mul_comm (star z), hzu, mul_one]
        _ = z := by change r * z = z; rw [h, one_mul]
    have hgeom := geom_sum_mul r d
    rw [hr, sub_self] at hgeom
    have hzero := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr1)
    change c * (∑ j : Fin d, r ^ j.val) = if a = z then (d:ℂ)*c else 0
    simp only [hz, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j), hzero, mul_zero]

end D5.S3.Quantum.Measurement.IntrinsicRandomness.AllStateMIC
