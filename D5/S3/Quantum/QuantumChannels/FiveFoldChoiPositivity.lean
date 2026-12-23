/- GID: D5/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity.c72_posDef_and_span; premises=D5/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity.c72_scalar_gap
   digest: Two scalar second moments control fifth-power tensor perturbations and real Gram span. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
Real finite matrices with two bounded weighted second moments have a fifth-power
Kronecker sum bounded in quadratic form by `c * nu^3`. The estimate factors each
tensor into a row factor and a column factor and uses the arithmetic-geometric
inequality for their real dot product. It does not assume a Choi lower bound.

A supplied outer-product Gram decomposition therefore has full real span when
the scalar identity term is larger than this bound. The numerical application
uses the c=72 constants; the VOA origin of its moment and spectral hypotheses,
and the identification of the Gram vectors with five-fold products, are inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.QuantumChannels.FiveFoldChoiPositivity

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The real quadratic evaluation, linear in its matrix argument. -/
def quadratic {m : Type*} [Fintype m] (x : m → ℝ) : Matrix m m ℝ →ₗ[ℝ] ℝ where
  toFun M := x ⬝ᵥ (M *ᵥ x)
  map_add' M N := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' a M := by simp [Matrix.smul_mulVec, dotProduct_smul]

/-- The weighted row second moment. -/
def rowMoment (E : ι → Matrix n n ℝ) (l : ι → ℝ) : Matrix n n ℝ :=
  ∑ i, l i ^ 2 • (E i * (E i)ᵀ)

/-- The weighted column second moment. -/
def columnMoment (E : ι → Matrix n n ℝ) (l : ι → ℝ) : Matrix n n ℝ :=
  ∑ i, l i ^ 2 • ((E i)ᵀ * E i)

/-- The fifth-power perturbation, in the row-major real vectorization convention. -/
def fifthTensor (E : ι → Matrix n n ℝ) (l : ι → ℝ) :
    Matrix (n × n) (n × n) ℝ :=
  ∑ i, l i ^ 5 • (E i ⊗ₖ E i)

private theorem self_dot_nonneg {m : Type*} [Fintype m] (x : m → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

private theorem two_abs_dot_le {m : Type*} [Fintype m] (u v : m → ℝ) :
    2 * |u ⬝ᵥ v| ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hm := self_dot_nonneg (u - v)
  have hp := self_dot_nonneg (u + v)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm v u] at hm hp
  have h : |u ⬝ᵥ v| ≤ (u ⬝ᵥ u + v ⬝ᵥ v) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

omit [Fintype n] [DecidableEq n] in
private theorem transpose_tensor (A B : Matrix n n ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

private theorem quadratic_gram {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (x : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = quadratic x (Aᵀ * A) := by
  change _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x)
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec x Aᵀ (A *ᵥ x), vecMul_transpose]

private theorem tensor_factor_dot (E : Matrix n n ℝ) (x : n × n → ℝ) :
    quadratic x (E ⊗ₖ E) =
      (((E ⊗ₖ (1 : Matrix n n ℝ))ᵀ) *ᵥ x) ⬝ᵥ
        (((1 : Matrix n n ℝ) ⊗ₖ E) *ᵥ x) := by
  have h : E ⊗ₖ E =
      (E ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ E) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  change x ⬝ᵥ ((E ⊗ₖ E) *ᵥ x) = _
  rw [h, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private theorem row_energy (E : ι → Matrix n n ℝ) (l : ι → ℝ)
    (x : n × n → ℝ) :
    (∑ i, l i ^ 2 *
      ((((E i ⊗ₖ (1 : Matrix n n ℝ))ᵀ) *ᵥ x) ⬝ᵥ
        (((E i ⊗ₖ (1 : Matrix n n ℝ))ᵀ) *ᵥ x))) =
      quadratic x (rowMoment E l ⊗ₖ (1 : Matrix n n ℝ)) := by
  have h (i : ι) :
      (((E i ⊗ₖ (1 : Matrix n n ℝ))ᵀ) *ᵥ x) ⬝ᵥ
        (((E i ⊗ₖ (1 : Matrix n n ℝ))ᵀ) *ᵥ x) =
      quadratic x ((E i * (E i)ᵀ) ⊗ₖ (1 : Matrix n n ℝ)) := by
    rw [quadratic_gram, Matrix.transpose_transpose, transpose_tensor,
      Matrix.transpose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hs : rowMoment E l ⊗ₖ (1 : Matrix n n ℝ) =
      ∑ i, l i ^ 2 • ((E i * (E i)ᵀ) ⊗ₖ (1 : Matrix n n ℝ)) := by
    ext a b
    simp [rowMoment, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Finset.sum_mul, mul_assoc]
  simp only [h, hs, map_sum, map_smul, smul_eq_mul]

private theorem column_energy (E : ι → Matrix n n ℝ) (l : ι → ℝ)
    (x : n × n → ℝ) :
    (∑ i, l i ^ 2 *
      ((((1 : Matrix n n ℝ) ⊗ₖ E i) *ᵥ x) ⬝ᵥ
        (((1 : Matrix n n ℝ) ⊗ₖ E i) *ᵥ x))) =
      quadratic x ((1 : Matrix n n ℝ) ⊗ₖ columnMoment E l) := by
  have h (i : ι) :
      (((1 : Matrix n n ℝ) ⊗ₖ E i) *ᵥ x) ⬝ᵥ
        (((1 : Matrix n n ℝ) ⊗ₖ E i) *ᵥ x) =
      quadratic x ((1 : Matrix n n ℝ) ⊗ₖ ((E i)ᵀ * E i)) := by
    rw [quadratic_gram, transpose_tensor, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hs : (1 : Matrix n n ℝ) ⊗ₖ columnMoment E l =
      ∑ i, l i ^ 2 • ((1 : Matrix n n ℝ) ⊗ₖ ((E i)ᵀ * E i)) := by
    ext a b
    simp [columnMoment, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Finset.mul_sum, mul_left_comm]
  simp only [h, hs, map_sum, map_smul, smul_eq_mul]

private theorem row_moment_bound {M : Matrix n n ℝ} {c : ℝ}
    (hM : (c • (1 : Matrix n n ℝ) - M).PosSemidef) (x : n × n → ℝ) :
    quadratic x (M ⊗ₖ (1 : Matrix n n ℝ)) ≤ c * (x ⬝ᵥ x) := by
  have h := (hM.kronecker (Matrix.PosSemidef.one (n := n))).dotProduct_mulVec_nonneg x
  have hid : (c • (1 : Matrix n n ℝ) - M) ⊗ₖ (1 : Matrix n n ℝ) =
      c • (1 : Matrix (n × n) (n × n) ℝ) - M ⊗ₖ (1 : Matrix n n ℝ) := by
    calc
      _ = (c • (1 : Matrix n n ℝ)) ⊗ₖ (1 : Matrix n n ℝ) -
          M ⊗ₖ (1 : Matrix n n ℝ) := by
        ext a b
        simp [Matrix.kroneckerMap_apply, sub_mul]
      _ = _ := by rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  change 0 ≤ quadratic x _ at h
  rw [hid, map_sub] at h
  simpa [quadratic, Matrix.smul_mulVec, dotProduct_smul] using h

private theorem column_moment_bound {M : Matrix n n ℝ} {c : ℝ}
    (hM : (c • (1 : Matrix n n ℝ) - M).PosSemidef) (x : n × n → ℝ) :
    quadratic x ((1 : Matrix n n ℝ) ⊗ₖ M) ≤ c * (x ⬝ᵥ x) := by
  have h := ((Matrix.PosSemidef.one (n := n)).kronecker hM).dotProduct_mulVec_nonneg x
  have hid : (1 : Matrix n n ℝ) ⊗ₖ (c • (1 : Matrix n n ℝ) - M) =
      c • (1 : Matrix (n × n) (n × n) ℝ) - (1 : Matrix n n ℝ) ⊗ₖ M := by
    calc
      _ = (1 : Matrix n n ℝ) ⊗ₖ (c • (1 : Matrix n n ℝ)) -
          (1 : Matrix n n ℝ) ⊗ₖ M := by
        ext a b
        simp [Matrix.kroneckerMap_apply, mul_sub]
      _ = _ := by rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
  change 0 ≤ quadratic x _ at h
  rw [hid, map_sub] at h
  simpa [quadratic, Matrix.smul_mulVec, dotProduct_smul] using h

/-- The live tensor estimate from the two second moments. No symmetry of the
individual matrices or of the tensor sum is needed for this quadratic bound. -/
theorem abs_fifthTensor_quadratic_le (E : ι → Matrix n n ℝ) (l : ι → ℝ)
    {nu c : ℝ} (hnu : 0 ≤ nu) (hl : ∀ i, |l i| ≤ nu)
    (hr : (c • (1 : Matrix n n ℝ) - rowMoment E l).PosSemidef)
    (hc : (c • (1 : Matrix n n ℝ) - columnMoment E l).PosSemidef)
    (x : n × n → ℝ) :
    |quadratic x (fifthTensor E l)| ≤ c * nu ^ 3 * (x ⬝ᵥ x) := by
  let u (i : ι) := (E i ⊗ₖ (1 : Matrix n n ℝ))ᵀ *ᵥ x
  let v (i : ι) := ((1 : Matrix n n ℝ) ⊗ₖ E i) *ᵥ x
  have hpower (i : ι) : |l i| ^ 5 ≤ nu ^ 3 * l i ^ 2 := by
    calc
      |l i| ^ 5 = |l i| ^ 3 * |l i| ^ 2 := by ring
      _ ≤ nu ^ 3 * |l i| ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hl i) 3) (sq_nonneg _)
      _ = _ := by rw [sq_abs]
  have heach (i : ι) :
      2 * |l i ^ 5 * quadratic x (E i ⊗ₖ E i)| ≤
        nu ^ 3 * (l i ^ 2 * (u i ⬝ᵥ u i) + l i ^ 2 * (v i ⬝ᵥ v i)) := by
    rw [abs_mul, abs_pow, tensor_factor_dot]
    change 2 * (|l i| ^ 5 * |u i ⬝ᵥ v i|) ≤ _
    calc
      _ = |l i| ^ 5 * (2 * |u i ⬝ᵥ v i|) := by ring
      _ ≤ |l i| ^ 5 * (u i ⬝ᵥ u i + v i ⬝ᵥ v i) :=
        mul_le_mul_of_nonneg_left (two_abs_dot_le _ _) (pow_nonneg (abs_nonneg _) _)
      _ ≤ (nu ^ 3 * l i ^ 2) * (u i ⬝ᵥ u i + v i ⬝ᵥ v i) :=
        mul_le_mul_of_nonneg_right (hpower i)
          (add_nonneg (self_dot_nonneg _) (self_dot_nonneg _))
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => heach i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have habs : |quadratic x (fifthTensor E l)| ≤
      ∑ i, |l i ^ 5 * quadratic x (E i ⊗ₖ E i)| := by
    simpa only [fifthTensor, map_sum, map_smul, smul_eq_mul] using
      (Finset.abs_sum_le_sum_abs (s := Finset.univ)
        (f := fun i => l i ^ 5 * quadratic x (E i ⊗ₖ E i)))
  have hr' := row_moment_bound hr x
  have hc' := column_moment_bound hc x
  rw [← row_energy E l x] at hr'
  rw [← column_energy E l x] at hc'
  change (∑ i, l i ^ 2 * (u i ⬝ᵥ u i)) ≤ _ at hr'
  change (∑ i, l i ^ 2 * (v i ⬝ᵥ v i)) ≤ _ at hc'
  have hcombined := mul_le_mul_of_nonneg_left (add_le_add hr' hc') (pow_nonneg hnu 3)
  nlinarith

/-- A quantitative lower bound for the perturbed identity, before imposing
self-adjointness. -/
theorem fifthTensor_quadratic_lower (E : ι → Matrix n n ℝ) (l : ι → ℝ)
    {nu c B : ℝ} (hnu : 0 ≤ nu) (hl : ∀ i, |l i| ≤ nu)
    (hr : (c • (1 : Matrix n n ℝ) - rowMoment E l).PosSemidef)
    (hc : (c • (1 : Matrix n n ℝ) - columnMoment E l).PosSemidef)
    (x : n × n → ℝ) :
    (B - c * nu ^ 3) * (x ⬝ᵥ x) ≤
      quadratic x (B • (1 : Matrix (n × n) (n × n) ℝ) + fifthTensor E l) := by
  have h := (abs_le.mp (abs_fifthTensor_quadratic_le E l hnu hl hr hc x)).1
  simp only [map_add, map_smul, smul_eq_mul]
  change _ ≤ B * (x ⬝ᵥ ((1 : Matrix (n × n) (n × n) ℝ) *ᵥ x)) + _
  rw [Matrix.one_mulVec]
  nlinarith

/-- The strict scalar gap and self-adjointness give genuine matrix positive
definiteness; the lower bound is derived from the moment hypotheses. -/
theorem fifthTensor_posDef (E : ι → Matrix n n ℝ) (l : ι → ℝ)
    {nu c B : ℝ} (hnu : 0 ≤ nu) (hl : ∀ i, |l i| ≤ nu)
    (hr : (c • (1 : Matrix n n ℝ) - rowMoment E l).PosSemidef)
    (hc : (c • (1 : Matrix n n ℝ) - columnMoment E l).PosSemidef)
    (hgap : c * nu ^ 3 < B)
    (hsym : (B • (1 : Matrix (n × n) (n × n) ℝ) + fifthTensor E l).IsHermitian) :
    (B • (1 : Matrix (n × n) (n × n) ℝ) + fifthTensor E l).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hsym
  intro x hx
  have hx' : 0 < x ⬝ᵥ x := by simpa using (dotProduct_star_self_pos_iff.mpr hx)
  have h := lt_of_lt_of_le (mul_pos (sub_pos.mpr hgap) hx')
    (fifthTensor_quadratic_lower E l hnu hl hr hc x)
  simpa only [quadratic, LinearMap.coe_mk, AddHom.coe_mk, star_trivial] using h

omit [Fintype n] [DecidableEq n] in
/-- A positive definite outer-product Gram matrix forces its actual matrix
vectors to span the full real matrix space. -/
theorem span_eq_top_of_posDef_gram [Finite n] {κ : Type*} [Fintype κ]
    (W : κ → Matrix n n ℝ)
    (hG : (∑ k, Matrix.vecMulVec (fun p : n × n => W k p.1 p.2)
      (fun p : n × n => W k p.1 p.2)).PosDef) :
    Submodule.span ℝ (Set.range W) = ⊤ := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  apply top_unique
  intro X _
  obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hG.isUnit)
    (fun p : n × n => X p.1 p.2)
  have hX : X = ∑ k, ((fun p : n × n => W k p.1 p.2) ⬝ᵥ y) • W k := by
    ext a b
    have h := congrFun hy (a, b)
    simpa only [Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Matrix.smul_apply] using h.symm
  rw [hX]
  exact Submodule.sum_mem _ (fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- A supplied real Choi Gram decomposition has full span under the two moment
bounds. The decomposition itself supplies the required self-adjointness. -/
theorem fifthTensor_gram_span {κ : Type*} [Fintype κ]
    (E : ι → Matrix n n ℝ) (l : ι → ℝ) (W : κ → Matrix n n ℝ)
    {nu c B : ℝ} (hnu : 0 ≤ nu) (hl : ∀ i, |l i| ≤ nu)
    (hr : (c • (1 : Matrix n n ℝ) - rowMoment E l).PosSemidef)
    (hc : (c • (1 : Matrix n n ℝ) - columnMoment E l).PosSemidef)
    (hgap : c * nu ^ 3 < B)
    (hgram : B • (1 : Matrix (n × n) (n × n) ℝ) + fifthTensor E l =
      ∑ k, Matrix.vecMulVec (fun p : n × n => W k p.1 p.2)
        (fun p : n × n => W k p.1 p.2)) :
    (B • (1 : Matrix (n × n) (n × n) ℝ) + fifthTensor E l).PosDef ∧
      Submodule.span ℝ (Set.range W) = ⊤ := by
  have hG : (∑ k, Matrix.vecMulVec (fun p : n × n => W k p.1 p.2)
      (fun p : n × n => W k p.1 p.2)).PosSemidef := by
    exact Matrix.posSemidef_sum _ (fun k _ => by
      simpa using Matrix.posSemidef_vecMulVec_self_star (fun p : n × n => W k p.1 p.2))
  have hpos := fifthTensor_posDef E l hnu hl hr hc hgap (hgram.symm ▸ hG.isHermitian)
  exact ⟨hpos, span_eq_top_of_posDef_gram W (hgram ▸ hpos)⟩

/-- The scalar second moment before removing the identity line for the c=72 input. -/
def c72SecondMoment : ℝ :=
  (4 * (5419242 / 191 : ℝ) ^ 2 + 1136 * 5587132) /
    (2 * (5419242 / 191 : ℝ) + 5587132) ^ 2

/-- The c=72 bound on the absolute value of the nonidentity eigenvalues. -/
def c72SpectralRadius : ℝ := 2736743 / 269495174

/-- The c=72 scalar identity coefficient in the unnormalized Choi matrix. -/
def c72IdentityCoefficient : ℝ := 1 / 2593096792

/-- The exact rational gap used by the c=72 matrix application. -/
theorem c72_scalar_gap :
    (c72SecondMoment - c72IdentityCoefficient) * c72SpectralRadius ^ 3 <
      c72IdentityCoefficient := by
  norm_num [c72SecondMoment, c72IdentityCoefficient, c72SpectralRadius]

/-- The exact c=72 constants satisfy the strict finite-matrix criterion.
The spectral bounds, both moment identities and the actual Gram representation
remain explicit hypotheses; this theorem does not construct a VOA. -/
theorem c72_posDef_and_span {κ : Type*} [Fintype κ]
    (E : ι → Matrix n n ℝ) (l : ι → ℝ) (W : κ → Matrix n n ℝ)
    (hl : ∀ i, |l i| ≤ c72SpectralRadius)
    (hr : rowMoment E l = (c72SecondMoment - c72IdentityCoefficient) •
      (1 : Matrix n n ℝ))
    (hc : columnMoment E l = (c72SecondMoment - c72IdentityCoefficient) •
      (1 : Matrix n n ℝ))
    (hgram : c72IdentityCoefficient • (1 : Matrix (n × n) (n × n) ℝ) +
      fifthTensor E l = ∑ k, Matrix.vecMulVec (fun p : n × n => W k p.1 p.2)
        (fun p : n × n => W k p.1 p.2)) :
    (c72IdentityCoefficient • (1 : Matrix (n × n) (n × n) ℝ) +
      fifthTensor E l).PosDef ∧ Submodule.span ℝ (Set.range W) = ⊤ := by
  apply fifthTensor_gram_span E l W (by norm_num [c72SpectralRadius]) hl
    (c := c72SecondMoment - c72IdentityCoefficient)
  · rw [hr, sub_self]
    exact Matrix.PosSemidef.zero
  · rw [hc, sub_self]
    exact Matrix.PosSemidef.zero
  · exact c72_scalar_gap
  · exact hgram

end D5.S3.Quantum.QuantumChannels.FiveFoldChoiPositivity
