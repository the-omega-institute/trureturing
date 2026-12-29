/- GID: D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complex spectral powers satisfy Gram transport and the HS Lipschitz bound. -/

import D5.S3.Quantum.Recovery.SpectralTransposeRecovery
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Complex spectral powers, Gram transport, and Hilbert-Schmidt Lipschitz estimate

For any positive semidefinite complex matrix `M`, `posPower M hM z` applies the
supported scalar power `x ↦ x^z` (vanishing on the kernel) in the spectral
decomposition. We establish basis-independent spectral characterization,
functoriality under square roots, transposes, and Kronecker products, the
rectangular Gram power transport identity `X (Xᴴ X)^(-α) Xᴴ = (X Xᴴ)^(1 - α)`,
and the uniform Hilbert-Schmidt Lipschitz bound
`‖A^(1 - it) - B^(1 - it)‖_HS² ≤ (1 + t²) ‖A - B‖_HS²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open D5.S3.Quantum.Recovery.SpectralTransposeRecovery

namespace D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower

section ScalarComplexPower

/-- Scalar complex power `x ^ z` on `ℝ` vanishing outside `(0, ∞)`. -/
def scalarPosPower (z : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then Complex.exp ((Real.log x : ℂ) * z) else 0

private lemma scalarPosPower_of_pos {z : ℂ} {x : ℝ} (hx : 0 < x) :
    scalarPosPower z x = Complex.exp ((Real.log x : ℂ) * z) := by
  simp [scalarPosPower, hx]

private lemma scalarPosPower_of_nonpos {z : ℂ} {x : ℝ} (hx : x ≤ 0) :
    scalarPosPower z x = 0 := by
  simp [scalarPosPower, not_lt.mpr hx]

private lemma scalarPosPower_zero (z : ℂ) : scalarPosPower z 0 = 0 :=
  scalarPosPower_of_nonpos le_rfl

private lemma scalarPosPower_add (z w : ℂ) (x : ℝ) :
    scalarPosPower z x * scalarPosPower w x = scalarPosPower (z + w) x := by
  by_cases hx : 0 < x
  · simp only [scalarPosPower, hx, ↓reduceIte, mul_add, Complex.exp_add]
  · simp [scalarPosPower, hx]

private lemma scalarPosPower_star (z : ℂ) (x : ℝ) :
    star (scalarPosPower z x) = scalarPosPower (star z) x := by
  by_cases hx : 0 < x
  · simp only [scalarPosPower, hx, ↓reduceIte, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal]
  · simp [scalarPosPower, hx]

private lemma scalarPosPower_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    scalarPosPower 1 x = (x : ℂ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [scalarPosPower]
  · rw [scalarPosPower_of_pos hpos, mul_one, ← Complex.ofReal_exp, Real.exp_log hpos]

private lemma scalarPosPower_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    scalarPosPower ((1 / 2 : ℝ) : ℂ) x = (Real.sqrt x : ℂ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [scalarPosPower]
  · rw [scalarPosPower_of_pos hpos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos,
      Complex.ofReal_exp, Complex.ofReal_mul]

private lemma scalarPosPower_mul_pos (z : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    scalarPosPower z (x * y) = scalarPosPower z x * scalarPosPower z y := by
  rw [scalarPosPower_of_pos (mul_pos hx hy), scalarPosPower_of_pos hx, scalarPosPower_of_pos hy,
    Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma scalarPosPower_sqrt_comp (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    scalarPosPower z (Real.sqrt x) = scalarPosPower (z / 2) x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [scalarPosPower]
  · rw [scalarPosPower_of_pos (Real.sqrt_pos.mpr hpos), scalarPosPower_of_pos hpos,
      Real.log_sqrt hpos.le, Complex.ofReal_div, Complex.ofReal_ofNat]
    congr 1; ring

private lemma norm_scalarPosPower_one_sub_I (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) x‖ = x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [scalarPosPower]
  · rw [scalarPosPower_of_pos hpos, Complex.norm_exp]
    have hre : ((Real.log x : ℂ) * ((1 : ℂ) - (t : ℂ) * Complex.I)).re = Real.log x := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_log hpos]

private lemma hasDerivAt_scalarPosPower_one_sub_I (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I))
      (((1 : ℂ) - (t : ℂ) * Complex.I) *
        Complex.exp ((Real.log x : ℂ) * (-(t : ℂ) * Complex.I))) x := by
  have heq : scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) =ᶠ[nhds x]
      fun y : ℝ => Complex.exp ((Real.log y : ℂ) * ((1 : ℂ) - (t : ℂ) * Complex.I)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact scalarPosPower_of_pos hy
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hexp := (hlog.mul_const ((1 : ℂ) - (t : ℂ) * Complex.I)).cexp
  convert hexp using 1
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsplit : Complex.exp ((Real.log x : ℂ) * ((1 : ℂ) - (t : ℂ) * Complex.I)) =
      (x : ℂ) * Complex.exp ((Real.log x : ℂ) * (-(t : ℂ) * Complex.I)) := by
    rw [mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log hx, ← mul_neg, ← neg_mul]
  rw [hsplit, Complex.ofReal_inv]
  field_simp [hx0]

/-- Exact scalar Lipschitz inequality `‖x^(1-it) - y^(1-it)‖ ≤ √(1 + t²) |x - y|` on `[0, ∞)`. -/
theorem norm_scalarPosPower_sub_le (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) a -
      scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) b‖ ≤
      Real.sqrt (1 + t ^ 2) * |a - b| := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rcases ha.eq_or_lt with rfl | hpos
  · rw [scalarPosPower_zero, zero_sub, norm_neg, norm_scalarPosPower_one_sub_I t hb,
      zero_sub, abs_neg, abs_of_nonneg hb]
    nlinarith
  · have hbound : ∀ y ∈ Set.Icc a b,
        ‖((1 : ℂ) - (t : ℂ) * Complex.I) *
          Complex.exp ((Real.log y : ℂ) * (-(t : ℂ) * Complex.I))‖ ≤
          Real.sqrt (1 + t ^ 2) := by
      intro y _
      rw [norm_mul, Complex.norm_exp]
      have hre : ((Real.log y : ℂ) * (-(t : ℂ) * Complex.I)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero, mul_one, Complex.norm_def, Complex.normSq_apply]
      have hsq : ((1 : ℂ) - (t : ℂ) * Complex.I).re * ((1 : ℂ) - (t : ℂ) * Complex.I).re +
          ((1 : ℂ) - (t : ℂ) * Complex.I).im * ((1 : ℂ) - (t : ℂ) * Complex.I).im =
          1 + t ^ 2 := by simp; ring
      rw [hsq]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I))
      (f' := fun y => ((1 : ℂ) - (t : ℂ) * Complex.I) *
        Complex.exp ((Real.log y : ℂ) * (-(t : ℂ) * Complex.I)))
      (s := Set.Icc a b) (C := Real.sqrt (1 + t ^ 2))
      (fun y hy =>
        (hasDerivAt_scalarPosPower_one_sub_I t (lt_of_lt_of_le hpos hy.1)).hasDerivWithinAt)
      hbound (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [norm_sub_rev, Real.norm_eq_abs, abs_sub_comm] at hmvt
    exact hmvt

private lemma normSq_scalarPosPower_sub_le (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Complex.normSq (scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) a -
      scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) b) ≤
      (1 + t ^ 2) * (a - b) ^ 2 := by
  have h := norm_scalarPosPower_sub_le t ha hb
  rw [← Complex.sq_norm]
  calc
    ‖scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) a -
        scalarPosPower ((1 : ℂ) - (t : ℂ) * Complex.I) b‖ ^ 2
      ≤ (Real.sqrt (1 + t ^ 2) * |a - b|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = Real.sqrt (1 + t ^ 2) ^ 2 * |a - b| ^ 2 := by ring
    _ = (1 + t ^ 2) * (a - b) ^ 2 := by rw [Real.sq_sqrt (by positivity), sq_abs]

end ScalarComplexPower

section HilbertSchmidt

variable {r c : Type*} [Fintype r] [Fintype c]

/-- Squared Hilbert-Schmidt (Frobenius) norm as the sum of squared entry moduli. -/
def hsNormSq (A : Matrix r c ℂ) : ℝ :=
  ∑ i : r, ∑ j : c, Complex.normSq (A i j)

private lemma hsNormSq_nonneg (A : Matrix r c ℂ) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma hsNormSq_eq_trace_re (A : Matrix r c ℂ) :
    hsNormSq A = (A * Aᴴ).trace.re := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma hsNormSq_eq_conjTranspose_trace_re (A : Matrix r c ℂ) :
    hsNormSq A = (Aᴴ * A).trace.re := by
  rw [hsNormSq_eq_trace_re, Matrix.trace_mul_comm]

private lemma hsNormSq_unitary_mul [DecidableEq r] (U : Matrix r r ℂ) (hU : Uᴴ * U = 1)
    (A : Matrix r c ℂ) : hsNormSq (U * A) = hsNormSq A := by
  rw [hsNormSq_eq_conjTranspose_trace_re, hsNormSq_eq_conjTranspose_trace_re,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

private lemma hsNormSq_mul_unitary [DecidableEq c] (A : Matrix r c ℂ) (V : Matrix c c ℂ)
    (hV : V * Vᴴ = 1) : hsNormSq (A * V) = hsNormSq A := by
  rw [hsNormSq_eq_trace_re, hsNormSq_eq_trace_re,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Aᴴ, hV, Matrix.one_mul]

private lemma hsNormSq_sub_pythagoras (A B : Matrix r c ℂ)
    (horth : (Bᴴ * (A - B)).trace = 0) :
    hsNormSq A = hsNormSq B + hsNormSq (A - B) := by
  have h1 : A = B + (A - B) := by abel
  have h2 : ((A - B)ᴴ * B).trace = 0 := by
    have hc : ((A - B)ᴴ * B).trace = star (Bᴴ * (A - B)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [hc, horth, star_zero]
  conv_lhs => rw [h1]
  rw [hsNormSq_eq_conjTranspose_trace_re, hsNormSq_eq_conjTranspose_trace_re,
    hsNormSq_eq_conjTranspose_trace_re, Matrix.conjTranspose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, horth, h2]
  simp

private lemma mulVec_vecMulVec {a b : Type*} [Fintype b] (u : a → ℂ) (v w : b → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring

end HilbertSchmidt

section MatrixPowersAndHS

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Complex spectral functional calculus on a Hermitian matrix. -/
private def posFunc (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℂ) : Matrix n n ℂ :=
  (hM.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i : n => f (hM.eigenvalues i)) *
    (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- Complex power `M ^ z` supported on the strictly positive eigenspace of `M`. -/
def posPower (M : Matrix n n ℂ) (hM : M.PosSemidef) (z : ℂ) : Matrix n n ℂ :=
  posFunc M hM.1 (scalarPosPower z)

private lemma posFunc_mul (M : Matrix n n ℂ) (hM : M.IsHermitian) (f g : ℝ → ℂ) :
    posFunc M hM f * posFunc M hM g = posFunc M hM (fun x => f x * g x) := by
  unfold posFunc
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  change (U * diagonal (fun i => f (hM.eigenvalues i)) * Uᴴ) *
      (U * diagonal (fun i => g (hM.eigenvalues i)) * Uᴴ) = _
  calc
    (U * diagonal (fun i => f (hM.eigenvalues i)) * Uᴴ) *
        (U * diagonal (fun i => g (hM.eigenvalues i)) * Uᴴ)
      = U * (diagonal (fun i => f (hM.eigenvalues i)) *
          ((Uᴴ * U) * diagonal (fun i => g (hM.eigenvalues i)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => f (hM.eigenvalues i)) *
          diagonal (fun i => g (hM.eigenvalues i))) * Uᴴ := by
            rw [hU, Matrix.one_mul]
    _ = U * diagonal (fun i => f (hM.eigenvalues i) * g (hM.eigenvalues i)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]

private lemma posFunc_conjTranspose (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℂ) :
    (posFunc M hM f)ᴴ = posFunc M hM (fun x => star (f x)) := by
  unfold posFunc
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

private lemma posFunc_congr (M : Matrix n n ℂ) (hM : M.PosSemidef) {f g : ℝ → ℂ}
    (hfg : ∀ x ≥ 0, f x = g x) : posFunc M hM.1 f = posFunc M hM.1 g := by
  unfold posFunc
  rw [show (fun i => f (hM.1.eigenvalues i)) = fun i => g (hM.1.eigenvalues i) from
    funext fun i => hfg _ (hM.eigenvalues_nonneg i)]

private lemma posFunc_real_eq_cfc (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ) :
    posFunc M hM (fun x => (f x : ℂ)) = cfc f M := by
  rw [hM.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private lemma posFunc_mulVec_eigenvector (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℂ)
    (i : n) :
    posFunc M hM f *ᵥ (fun x => hM.eigenvectorBasis i x) =
      f (hM.eigenvalues i) • (fun x => hM.eigenvectorBasis i x) := by
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hcol : (fun x => hM.eigenvectorBasis i x) = U *ᵥ Pi.single i 1 := by
    ext x; simp [U, Matrix.mulVec_single]
  unfold posFunc
  change (U * diagonal (fun j => f (hM.eigenvalues j)) * Uᴴ) *ᵥ _ = _
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * _) Uᴴ U, hU, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  have hdiag : diagonal (fun j => f (hM.eigenvalues j)) *ᵥ Pi.single i 1 =
      f (hM.eigenvalues i) • Pi.single i 1 := by
    ext j
    rw [Matrix.mulVec_diagonal]
    by_cases hji : j = i <;> simp [hji]
  rw [hdiag, Matrix.mulVec_smul]

private lemma posFunc_eq_sum_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) (f : ℝ → ℂ) (hf0 : f 0 = 0)
    (μ : ι → ℝ) (w : ι → n → ℂ) (hμ : ∀ k, 0 < μ k)
    (horth : ∀ j k, star (w j) ⬝ᵥ w k = if j = k then 1 else 0)
    (hsum : M = ∑ k : ι, (μ k : ℂ) • vecMulVec (w k) (star (w k))) :
    posFunc M hM.1 f = ∑ k : ι, f (μ k) • vecMulVec (w k) (star (w k)) := by
  let S : Matrix n n ℂ := ∑ k : ι, f (μ k) • vecMulVec (w k) (star (w k))
  have hMw (k : ι) : M *ᵥ w k = (μ k : ℂ) • w k := by
    rw [hsum, Matrix.sum_mulVec]
    have hterm (j : ι) :
        ((μ j : ℂ) • vecMulVec (w j) (star (w j))) *ᵥ w k =
          if j = k then (μ k : ℂ) • w k else 0 := by
      rw [Matrix.smul_mulVec, mulVec_vecMulVec, horth j k]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    simp_rw [hterm]; simp
  have heig (i : n) :
      posFunc M hM.1 f *ᵥ (fun x => hM.1.eigenvectorBasis i x) =
        S *ᵥ (fun x => hM.1.eigenvectorBasis i x) := by
    let e : n → ℂ := fun x => hM.1.eigenvectorBasis i x
    let ν : ℝ := hM.1.eigenvalues i
    have hMe : M *ᵥ e = (ν : ℂ) • e := by
      have h1 := posFunc_mulVec_eigenvector M hM.1 Complex.ofReal i
      have hM_id : posFunc M hM.1 Complex.ofReal = M :=
        (posFunc_real_eq_cfc M hM.1 id).trans (cfc_id' ℝ M hM.1.isSelfAdjoint)
      rw [hM_id] at h1; exact h1
    have hdot_eq (k : ι) : (μ k : ℂ) * (star (w k) ⬝ᵥ e) = (ν : ℂ) * (star (w k) ⬝ᵥ e) := by
      have h1 : star (w k) ⬝ᵥ (M *ᵥ e) = (ν : ℂ) * (star (w k) ⬝ᵥ e) := by
        rw [hMe, dotProduct_smul, smul_eq_mul]
      have h2 : star (w k) ⬝ᵥ (M *ᵥ e) = (μ k : ℂ) * (star (w k) ⬝ᵥ e) := by
        calc
          star (w k) ⬝ᵥ (M *ᵥ e) = star (Mᴴ *ᵥ w k) ⬝ᵥ e := by
            rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = star (M *ᵥ w k) ⬝ᵥ e := by rw [hM.1.eq]
          _ = star ((μ k : ℂ) • w k) ⬝ᵥ e := by rw [hMw k]
          _ = (μ k : ℂ) * (star (w k) ⬝ᵥ e) := by
            rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      exact h2.symm.trans h1
    have hkill (k : ι) (hne : μ k ≠ ν) : star (w k) ⬝ᵥ e = 0 := by
      have hsub : ((μ k : ℂ) - (ν : ℂ)) * (star (w k) ⬝ᵥ e) = 0 := by linear_combination hdot_eq k
      have hdiff : (μ k : ℂ) - (ν : ℂ) ≠ 0 := fun h0 =>
        hne (Complex.ofReal_injective (sub_eq_zero.mp h0))
      exact (mul_eq_zero.mp hsub).resolve_left hdiff
    rw [posFunc_mulVec_eigenvector]
    change f ν • e = S *ᵥ e
    rcases (hM.eigenvalues_nonneg i).eq_or_lt with hν0 | hνpos
    · rw [show ν = 0 from hν0.symm, hf0, zero_smul]; symm; dsimp only [S]; rw [Matrix.sum_mulVec]
      apply Finset.sum_eq_zero; intro k _
      rw [Matrix.smul_mulVec, mulVec_vecMulVec, hkill k (by linarith [hμ k]),
        zero_smul, smul_zero]
    · have hS : S *ᵥ e = (f ν / (ν : ℂ)) • (M *ᵥ e) := by
        dsimp only [S]
        rw [hsum, Matrix.sum_mulVec, Matrix.sum_mulVec, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [Matrix.smul_mulVec, mulVec_vecMulVec, Matrix.smul_mulVec,
          mulVec_vecMulVec, smul_smul, smul_smul, smul_smul]
        by_cases hEq : μ k = ν
        · rw [hEq]; have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hνpos.ne'
          congr 1; field_simp [hνc]
        · rw [hkill k hEq]; simp
      rw [hS, hMe, smul_smul]
      have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hνpos.ne'
      congr 1; field_simp [hνc]
  let U : Matrix n n ℂ := hM.1.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hEqU : posFunc M hM.1 f * U = S * U := by
    ext x i
    simpa only [U, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      hM.1.eigenvectorUnitary_apply] using congrFun (heig i) x
  calc
    posFunc M hM.1 f = posFunc M hM.1 f * (U * Uᴴ) := by rw [hU, Matrix.mul_one]
    _ = (posFunc M hM.1 f * U) * Uᴴ := by rw [Matrix.mul_assoc]
    _ = (S * U) * Uᴴ := by rw [hEqU]
    _ = S := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]

private lemma posFunc_supported_sum (M : Matrix n n ℂ) (hM : M.PosSemidef) (f : ℝ → ℂ)
    (hf0 : f 0 = 0) :
    posFunc M hM.1 f =
      ∑ k : {i : n // 0 < hM.1.eigenvalues i},
        f (hM.1.eigenvalues k.1) •
          vecMulVec (fun x => hM.1.eigenvectorBasis k.1 x)
            (star (fun x => hM.1.eigenvectorBasis k.1 x)) := by
  unfold posFunc; ext x y; rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    hM.1.eigenvectorUnitary_apply]
  have hsp := Fintype.sum_subtype_add_sum_subtype (fun i : n => 0 < hM.1.eigenvalues i)
    (fun i => hM.1.eigenvectorBasis i x * f (hM.1.eigenvalues i) *
      star (hM.1.eigenvectorBasis i y))
  rw [← hsp]
  have hz : (∑ i : {i : n // ¬ 0 < hM.1.eigenvalues i},
      hM.1.eigenvectorBasis i.1 x * f (hM.1.eigenvalues i.1) *
        star (hM.1.eigenvectorBasis i.1 y)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have hi0 : hM.1.eigenvalues i.1 = 0 :=
      le_antisymm (le_of_not_gt i.2) (hM.eigenvalues_nonneg i.1)
    rw [hi0, hf0, mul_zero, zero_mul]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl; intro k _; ring

private lemma posPower_mul (M : Matrix n n ℂ) (hM : M.PosSemidef) (z w : ℂ) :
    posPower M hM z * posPower M hM w = posPower M hM (z + w) := by
  unfold posPower; rw [posFunc_mul]
  exact posFunc_congr M hM fun x _ => scalarPosPower_add z w x

private lemma posPower_conjTranspose (M : Matrix n n ℂ) (hM : M.PosSemidef) (z : ℂ) :
    (posPower M hM z)ᴴ = posPower M hM (star z) := by
  unfold posPower; rw [posFunc_conjTranspose]
  exact posFunc_congr M hM fun x _ => scalarPosPower_star z x

private lemma posPower_zero (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    posPower M hM 0 = spectralSupport M := by
  unfold posPower spectralSupport
  rw [← posFunc_real_eq_cfc M hM.1]
  refine posFunc_congr M hM fun x hx => ?_
  rcases hx.eq_or_lt with rfl | hpos
  · simp [scalarPosPower]
  · simp [scalarPosPower, hpos, hpos.ne']

private lemma posPower_one (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    posPower M hM 1 = M := by
  unfold posPower
  calc
    posFunc M hM.1 (scalarPosPower 1) = posFunc M hM.1 Complex.ofReal :=
      posFunc_congr M hM fun _ hx => scalarPosPower_one_of_nonneg hx
    _ = cfc (id : ℝ → ℝ) M := posFunc_real_eq_cfc M hM.1 id
    _ = M := cfc_id' ℝ M hM.1.isSelfAdjoint

private lemma posPower_congr_matrix {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A = B) (z : ℂ) :
    posPower A hA z = posPower B hB z := by
  subst h; rfl

private lemma posPower_neg_half (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    posPower M hM (-((1 / 2 : ℝ) : ℂ)) = spectralInverseSqrt M := by
  unfold posPower spectralInverseSqrt
  rw [← posFunc_real_eq_cfc M hM.1 (fun x : ℝ => (Real.sqrt x)⁻¹)]
  refine posFunc_congr M hM fun x hx => ?_
  rcases hx.eq_or_lt with rfl | hpos
  · simp [scalarPosPower]
  · rw [scalarPosPower_of_pos hpos, mul_neg, Complex.exp_neg, ← scalarPosPower_of_pos hpos,
      scalarPosPower_half_of_nonneg hx, Complex.ofReal_inv]

private lemma posPower_half (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    posPower M hM ((1 / 2 : ℝ) : ℂ) = cfc Real.sqrt M := by
  unfold posPower; rw [← posFunc_real_eq_cfc M hM.1 Real.sqrt]
  exact posFunc_congr M hM fun _ hx => scalarPosPower_half_of_nonneg hx

private lemma posPower_real_posSemidef (M : Matrix n n ℂ) (hM : M.PosSemidef) (r : ℝ) :
    (posPower M hM (r : ℂ)).PosSemidef := by
  have h : posPower M hM (r : ℂ) =
      posPower M hM ((r / 2 : ℝ) : ℂ) * (posPower M hM ((r / 2 : ℝ) : ℂ))ᴴ := by
    rw [posPower_conjTranspose, Complex.star_def, Complex.conj_ofReal, posPower_mul]
    congr 1; push_cast; ring
  rw [h]; exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma posPower_sqrt_comp (M : Matrix n n ℂ) (hM : M.PosSemidef) (z : ℂ) :
    posPower (cfc Real.sqrt M)
      (by rw [← posPower_half M hM]; exact posPower_real_posSemidef M hM (1 / 2)) z =
      posPower M hM (z / 2) := by
  let S := cfc Real.sqrt M
  have hS : S.PosSemidef := by
    dsimp only [S]; rw [← posPower_half M hM]; exact posPower_real_posSemidef M hM (1 / 2)
  let Ipos := {i : n // 0 < hM.1.eigenvalues i}
  let w : Ipos → n → ℂ := fun i x => hM.1.eigenvectorBasis i.1 x
  have horth : ∀ j k : Ipos, star (w j) ⬝ᵥ w k = if j = k then 1 else 0 := by
    intro j k
    have hent := congrFun (congrFun (Unitary.coe_star_mul_self hM.1.eigenvectorUnitary) j.1) k.1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, hM.1.eigenvectorUnitary_apply] at hent
    by_cases hjk : j = k
    · subst hjk; simpa [w, dotProduct, Pi.star_apply] using hent
    · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
      simpa [w, dotProduct, Pi.star_apply, hjk, hne] using hent
  have hSsum : S = ∑ k : Ipos,
      (Real.sqrt (hM.1.eigenvalues k.1) : ℂ) • vecMulVec (w k) (star (w k)) := by
    dsimp only [S]; rw [← posPower_half M hM, posPower,
      posFunc_supported_sum M hM _ (scalarPosPower_zero _)]
    apply Finset.sum_congr rfl; intro k _
    rw [scalarPosPower_half_of_nonneg k.2.le]
  rw [posPower, posFunc_eq_sum_of_orthonormal S hS (scalarPosPower z) (scalarPosPower_zero z)
    (fun k => Real.sqrt (hM.1.eigenvalues k.1)) w (fun k => Real.sqrt_pos.mpr k.2) horth hSsum,
    posPower, posFunc_supported_sum M hM _ (scalarPosPower_zero _)]
  apply Finset.sum_congr rfl; intro k _
  rw [scalarPosPower_sqrt_comp z k.2.le]

private lemma posPower_transpose (M : Matrix n n ℂ) (hM : M.PosSemidef) (z : ℂ) :
    (posPower M hM z)ᵀ = posPower Mᵀ hM.transpose z := by
  let Ipos := {i : n // 0 < hM.1.eigenvalues i}
  let w : Ipos → n → ℂ := fun i x => star (hM.1.eigenvectorBasis i.1 x)
  have horth : ∀ j k : Ipos, star (w j) ⬝ᵥ w k = if j = k then 1 else 0 := by
    intro j k
    have hent := congrFun (congrFun (Unitary.coe_star_mul_self hM.1.eigenvectorUnitary) k.1) j.1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, hM.1.eigenvectorUnitary_apply] at hent
    simp only [w, dotProduct, Pi.star_apply, star_star]
    have hcomm : (∑ x : n, hM.1.eigenvectorBasis j.1 x * star (hM.1.eigenvectorBasis k.1 x)) =
        ∑ x : n, star (hM.1.eigenvectorBasis k.1 x) * hM.1.eigenvectorBasis j.1 x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hent]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k.1 ≠ j.1 := fun h => hjk (Subtype.ext h.symm)
      simp [hjk, hne]
  have htr_sum (f : ℝ → ℂ) (hf0 : f 0 = 0) :
      (posFunc M hM.1 f)ᵀ =
        ∑ k : Ipos, f (hM.1.eigenvalues k.1) • vecMulVec (w k) (star (w k)) := by
    rw [posFunc_supported_sum M hM f hf0]
    ext x y
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, star_star, smul_eq_mul, w]
    apply Finset.sum_congr rfl; intro k _; ring
  have hsum : Mᵀ = ∑ k : Ipos, (hM.1.eigenvalues k.1 : ℂ) • vecMulVec (w k) (star (w k)) := by
    have hMt : Mᵀ = (posPower M hM 1)ᵀ := by rw [posPower_one]
    rw [hMt, posPower, htr_sum _ (scalarPosPower_zero 1)]
    apply Finset.sum_congr rfl; intro k _
    rw [scalarPosPower_one_of_nonneg k.2.le]
  simp only [posPower]
  rw [posFunc_eq_sum_of_orthonormal Mᵀ hM.transpose
    (scalarPosPower z) (scalarPosPower_zero z) (fun k => hM.1.eigenvalues k.1)
    w (fun k => k.2) horth hsum, htr_sum _ (scalarPosPower_zero z)]

private lemma posPower_kronecker (A : Matrix m m ℂ) (hA : A.PosSemidef)
    (B : Matrix n n ℂ) (hB : B.PosSemidef) (z : ℂ) :
    posPower (A ⊗ₖ B) (hA.kronecker hB) z = posPower A hA z ⊗ₖ posPower B hB z := by
  let Ia := {i : m // 0 < hA.1.eigenvalues i}
  let Ib := {j : n // 0 < hB.1.eigenvalues j}
  let w : Ia × Ib → m × n → ℂ := fun p q =>
    hA.1.eigenvectorBasis p.1.1 q.1 * hB.1.eigenvectorBasis p.2.1 q.2
  have horth : ∀ p q : Ia × Ib, star (w p) ⬝ᵥ w q = if p = q then 1 else 0 := by
    intro p q
    have hUa := congrFun (congrFun (Unitary.coe_star_mul_self hA.1.eigenvectorUnitary) p.1.1) q.1.1
    have hUb := congrFun (congrFun (Unitary.coe_star_mul_self hB.1.eigenvectorUnitary) p.2.1) q.2.1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, hA.1.eigenvectorUnitary_apply, hB.1.eigenvectorUnitary_apply] at hUa hUb
    have hcalc : star (w p) ⬝ᵥ w q =
        (∑ x : m, star (hA.1.eigenvectorBasis p.1.1 x) * hA.1.eigenvectorBasis q.1.1 x) *
        (∑ y : n, star (hB.1.eigenvectorBasis p.2.1 y) * hB.1.eigenvectorBasis q.2.1 y) := by
      simp only [dotProduct, Pi.star_apply, w, star_mul', Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [hcalc, hUa, hUb]
    by_cases hpq : p = q
    · subst hpq; simp
    · by_cases h1 : p.1.1 = q.1.1
      · have h2 : p.2.1 ≠ q.2.1 := fun h => hpq (Prod.ext (Subtype.ext h1) (Subtype.ext h))
        simp [hpq, h1, h2]
      · simp [hpq, h1]
  have hmat_sum (fA fB : ℝ → ℂ) (hfA : fA 0 = 0) (hfB : fB 0 = 0) :
      posFunc A hA.1 fA ⊗ₖ posFunc B hB.1 fB =
        ∑ p : Ia × Ib, (fA (hA.1.eigenvalues p.1.1) * fB (hB.1.eigenvalues p.2.1)) •
          vecMulVec (w p) (star (w p)) := by
    rw [posFunc_supported_sum A hA fA hfA, posFunc_supported_sum B hB fB hfB]
    ext ⟨x1, y1⟩ ⟨x2, y2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, w, star_mul', Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hsum : A ⊗ₖ B =
      ∑ p : Ia × Ib, ((hA.1.eigenvalues p.1.1 * hB.1.eigenvalues p.2.1 : ℝ) : ℂ) •
        vecMulVec (w p) (star (w p)) := by
    have hAB : A ⊗ₖ B = posPower A hA 1 ⊗ₖ posPower B hB 1 := by
      rw [posPower_one, posPower_one]
    rw [hAB, posPower, posPower,
      hmat_sum _ _ (scalarPosPower_zero 1) (scalarPosPower_zero 1)]
    apply Finset.sum_congr rfl; intro p _
    rw [scalarPosPower_one_of_nonneg p.1.2.le, scalarPosPower_one_of_nonneg p.2.2.le,
      Complex.ofReal_mul]
  simp only [posPower]
  rw [posFunc_eq_sum_of_orthonormal (A ⊗ₖ B) (hA.kronecker hB)
    (scalarPosPower z) (scalarPosPower_zero z)
    (fun p => hA.1.eigenvalues p.1.1 * hB.1.eigenvalues p.2.1)
    w (fun p => mul_pos p.1.2 p.2.2) horth hsum,
    hmat_sum _ _ (scalarPosPower_zero z) (scalarPosPower_zero z)]
  apply Finset.sum_congr rfl; intro p _
  rw [scalarPosPower_mul_pos z p.1.2 p.2.2]

/-- Complementary-state spectral power transport: for any rectangular matrix `X`,
`X (Xᴴ X)^(-α) Xᴴ = (X Xᴴ)^(1 - α)`. -/
theorem gram_power_transport (X : Matrix m n ℂ) (α : ℂ) :
    X * posPower (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X) (-α) * Xᴴ =
      posPower (X * Xᴴ) (Matrix.posSemidef_self_mul_conjTranspose X) (1 - α) := by
  let Q := Xᴴ * X
  let hQ := Matrix.posSemidef_conjTranspose_mul_self X
  let R := X * Xᴴ
  let hR := Matrix.posSemidef_self_mul_conjTranspose X
  let Ipos := {k : n // 0 < hQ.1.eigenvalues k}
  let v : Ipos → n → ℂ := fun k x => hQ.1.eigenvectorBasis k.1 x
  let u : Ipos → m → ℂ := fun k => (((Real.sqrt (hQ.1.eigenvalues k.1))⁻¹ : ℝ) : ℂ) • (X *ᵥ v k)
  have hQv (k : Ipos) : Q *ᵥ v k = (hQ.1.eigenvalues k.1 : ℂ) • v k := by
    have h1 := posFunc_mulVec_eigenvector Q hQ.1 Complex.ofReal k.1
    have hQid : posFunc Q hQ.1 Complex.ofReal = Q :=
      (posFunc_real_eq_cfc Q hQ.1 id).trans (cfc_id' ℝ Q hQ.1.isSelfAdjoint)
    rw [hQid] at h1; exact h1
  have hv_orth (j k : Ipos) : star (v j) ⬝ᵥ v k = if j = k then 1 else 0 := by
    have hU := congrFun (congrFun (Unitary.coe_star_mul_self hQ.1.eigenvectorUnitary) j.1) k.1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, hQ.1.eigenvectorUnitary_apply] at hU
    by_cases hjk : j = k
    · subst hjk; simpa [v, dotProduct, Pi.star_apply] using hU
    · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
      simpa [v, dotProduct, Pi.star_apply, hjk, hne] using hU
  have hu_orth (j k : Ipos) : star (u j) ⬝ᵥ u k = if j = k then 1 else 0 := by
    dsimp only [u]
    have hstar : star (((Real.sqrt (hQ.1.eigenvalues j.1))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (hQ.1.eigenvalues j.1))⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hstar]
    have hinner : star (X *ᵥ v j) ⬝ᵥ (X *ᵥ v k) =
        (hQ.1.eigenvalues k.1 : ℂ) * (star (v j) ⬝ᵥ v k) := by
      calc
        star (X *ᵥ v j) ⬝ᵥ (X *ᵥ v k) = (star (v j) ᵥ* Xᴴ) ⬝ᵥ (X *ᵥ v k) := by
          rw [Matrix.star_mulVec]
        _ = star (v j) ⬝ᵥ (Q *ᵥ v k) := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = (hQ.1.eigenvalues k.1 : ℂ) * (star (v j) ⬝ᵥ v k) := by
          rw [hQv k, dotProduct_smul, smul_eq_mul]
    rw [hinner, hv_orth j k]
    by_cases hjk : j = k
    · subst hjk
      have hs : (Real.sqrt (hQ.1.eigenvalues j.1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr j.2).ne'
      have hsq : (Real.sqrt (hQ.1.eigenvalues j.1) : ℂ) *
          (Real.sqrt (hQ.1.eigenvalues j.1) : ℂ) = (hQ.1.eigenvalues j.1 : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt j.2.le
      simp only [ite_true, mul_one, Complex.ofReal_inv]
      rw [← hsq]; field_simp [hs]
    · simp [hjk]
  have hXker : X * spectralSupport Q = X := by
    have h1 := spectral_support_on_kraus (fun _ : Unit => Xᴴ) ()
    simp only [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose] at h1
    have hP : (spectralSupport Q)ᴴ = spectralSupport Q :=
      (cfc_predicate _ Q : IsSelfAdjoint (spectralSupport Q)).star_eq
    have h2 := congrArg Matrix.conjTranspose h1
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP, Q] using h2
  have hXpos (z : ℂ) :
      X * posPower Q hQ z * Xᴴ =
        ∑ k : Ipos, (scalarPosPower z (hQ.1.eigenvalues k.1) * (hQ.1.eigenvalues k.1 : ℂ)) •
          vecMulVec (u k) (star (u k)) := by
    rw [posPower, posFunc_supported_sum Q hQ _ (scalarPosPower_zero z),
      Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    have hterm : X * vecMulVec (v k) (star (v k)) * Xᴴ =
        (hQ.1.eigenvalues k.1 : ℂ) • vecMulVec (u k) (star (u k)) := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, u, star_smul,
        Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
      have hsq : ((Real.sqrt (hQ.1.eigenvalues k.1))⁻¹ : ℂ) *
          ((Real.sqrt (hQ.1.eigenvalues k.1))⁻¹ : ℂ) * (hQ.1.eigenvalues k.1 : ℂ) = 1 := by
        have hs : (Real.sqrt (hQ.1.eigenvalues k.1) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr k.2).ne'
        have hsq' : (Real.sqrt (hQ.1.eigenvalues k.1) : ℂ) *
            (Real.sqrt (hQ.1.eigenvalues k.1) : ℂ) = (hQ.1.eigenvalues k.1 : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt k.2.le
        rw [← hsq']; field_simp [hs]
      calc
        (∑ j : n, ∑ i : n, X x i * (v k i * star (v k j)) * star (X y j))
          = (∑ i : n, X x i * v k i) * (∑ j : n, star (X y j) * star (v k j)) := by
            rw [Finset.sum_mul]
            conv_rhs => arg 2; ext i; rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro i _; ring
        _ = (hQ.1.eigenvalues k.1 : ℂ) *
              (((Real.sqrt (hQ.1.eigenvalues k.1) : ℂ)⁻¹ * ∑ i : n, X x i * v k i) *
                ((Real.sqrt (hQ.1.eigenvalues k.1) : ℂ)⁻¹ *
                  ∑ j : n, star (X y j) * star (v k j))) := by
            linear_combination -(∑ i : n, X x i * v k i) *
              (∑ j : n, star (X y j) * star (v k j)) * hsq
        _ = _ := by
            simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              star_sum, star_mul', Complex.ofReal_inv]
    rw [Matrix.mul_smul, Matrix.smul_mul, hterm, smul_smul]
  have hRsum : R = ∑ k : Ipos, (hQ.1.eigenvalues k.1 : ℂ) • vecMulVec (u k) (star (u k)) := by
    have h0 := hXpos 0
    rw [posPower_zero Q hQ, hXker] at h0
    rw [show R = X * Xᴴ from rfl, h0]
    apply Finset.sum_congr rfl; intro k _
    rw [scalarPosPower_of_pos k.2, mul_zero, Complex.exp_zero, one_mul]
  rw [hXpos (-α), posPower,
    posFunc_eq_sum_of_orthonormal R hR (scalarPosPower (1 - α)) (scalarPosPower_zero _)
      (fun k => hQ.1.eigenvalues k.1) u (fun k => k.2) hu_orth hRsum]
  apply Finset.sum_congr rfl; intro k _
  congr 1
  rw [← scalarPosPower_one_of_nonneg k.2.le, scalarPosPower_add]
  congr 1; ring

/-- Spectral Hilbert-Schmidt Lipschitz inequality: for any positive semidefinite matrices `A, B`
and `t : ℝ`, `‖A^(1-it) - B^(1-it)‖_HS² ≤ (1 + t²) ‖A - B‖_HS²`. -/
theorem hsNormSq_posPower_one_sub_I_le (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ) :
    hsNormSq (posPower A hA ((1 : ℂ) - (t : ℂ) * Complex.I) -
        posPower B hB ((1 : ℂ) - (t : ℂ) * Complex.I)) ≤
      (1 + t ^ 2) * hsNormSq (A - B) := by
  let z : ℂ := (1 : ℂ) - (t : ℂ) * Complex.I
  let UA : Matrix n n ℂ := hA.1.eigenvectorUnitary
  let UB : Matrix n n ℂ := hB.1.eigenvectorUnitary
  have hUA1 : UAᴴ * UA = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hUA2 : UA * UAᴴ = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hUB1 : UBᴴ * UB = 1 := Unitary.coe_star_mul_self hB.1.eigenvectorUnitary
  have hUB2 : UB * UBᴴ = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
  let W : Matrix n n ℂ := UAᴴ * UB
  have hdiff (f : ℝ → ℂ) :
      UAᴴ * (posFunc A hA.1 f - posFunc B hB.1 f) * UB =
        Matrix.of fun i j => (f (hA.1.eigenvalues i) - f (hB.1.eigenvalues j)) * W i j := by
    unfold posFunc
    change UAᴴ * (UA * diagonal (fun i => f (hA.1.eigenvalues i)) * UAᴴ -
        UB * diagonal (fun j => f (hB.1.eigenvalues j)) * UBᴴ) * UB = _
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : UAᴴ * (UA * diagonal (fun i => f (hA.1.eigenvalues i)) * UAᴴ) * UB =
        diagonal (fun i => f (hA.1.eigenvalues i)) * W := by
      simp only [Matrix.mul_assoc, W]
      rw [← Matrix.mul_assoc UAᴴ UA _, hUA1, Matrix.one_mul]
    have h2 : UAᴴ * (UB * diagonal (fun j => f (hB.1.eigenvalues j)) * UBᴴ) * UB =
        W * diagonal (fun j => f (hB.1.eigenvalues j)) := by
      simp only [Matrix.mul_assoc, W]
      rw [hUB1, Matrix.mul_one]
    rw [h1, h2]; ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul]; ring
  have hLHS : hsNormSq (posPower A hA z - posPower B hB z) =
      ∑ i : n, ∑ j : n, Complex.normSq (scalarPosPower z (hA.1.eigenvalues i) -
        scalarPosPower z (hB.1.eigenvalues j)) * Complex.normSq (W i j) := by
    rw [← hsNormSq_unitary_mul UAᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hUA2),
      ← hsNormSq_mul_unitary _ UB hUB2]
    unfold posPower; rw [hdiff (scalarPosPower z)]; unfold hsNormSq
    simp only [Matrix.of_apply, map_mul]
  have hRHS : hsNormSq (A - B) =
      ∑ i : n, ∑ j : n, (hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 *
        Complex.normSq (W i j) := by
    have hAB : A - B = posPower A hA 1 - posPower B hB 1 := by
      rw [posPower_one, posPower_one]
    rw [hAB, ← hsNormSq_unitary_mul UAᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hUA2),
      ← hsNormSq_mul_unitary _ UB hUB2]
    unfold posPower; rw [hdiff (scalarPosPower 1)]; unfold hsNormSq
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.of_apply, map_mul,
      scalarPosPower_one_of_nonneg (hA.eigenvalues_nonneg i),
      scalarPosPower_one_of_nonneg (hB.eigenvalues_nonneg j),
      ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
  rw [hLHS, hRHS, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (normSq_scalarPosPower_sub_le t (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j))
    (Complex.normSq_nonneg _)

#print axioms norm_scalarPosPower_sub_le
#print axioms gram_power_transport
#print axioms hsNormSq_posPower_one_sub_I_le

end MatrixPowersAndHS

end D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
