/- GID: D5/S3/Quantum/PureState/CubeAntipodeInstruments
   generality: I
   mirror-B: D5/B/S3/Quantum/PureState/CubeAntipodeInstruments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.CStarAlgebra.CStarMatrix]
   utility: none
   digest: Four copies admit a heralded orthogonal-state preparation on the cube rays and five copies admit a deterministic channel. -/

import D5.S3.Quantum.Foundation.FiniteKrausChannel

namespace D5.S3.Quantum.PureState.CubeAntipodeInstruments

open scoped ComplexConjugate
open Matrix D5.S3.Quantum.Foundation.FiniteKrausChannel
noncomputable section
set_option autoImplicit false

namespace Four
/-- The two success outcomes before the classical flags are forgotten. -/
def success : Fin 2 → Matrix (Fin 2) (Fin 5) ℂ :=
 ![!![1/2,0,0,0,1/2; 0,-1,0,0,0], !![0,0,0,-1,0; 1/2,0,0,0,1/2]]
/-- The three complementary outcomes complete the instrument. -/
def failure : Fin 3 → Matrix (Fin 1) (Fin 5) ℂ :=
 ![!![1/2,0,0,0,-1/2], !![1/2,0,0,0,-1/2], !![0,0,1,0,0]]

private theorem complete : (∑ r, (success r).conjTranspose * success r) +
    (∑ r, (failure r).conjTranspose * failure r) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, success, failure,
    Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat]

/-- The four-copy Dicke spinor before division by the squared single-copy norm. -/
def dicke (z : ℂ) : Fin 5 → ℂ := ![1, 2*z, Real.sqrt 6 * z^2, 2*z^3,z^4]

private theorem vecs (z u : ℂ) (hA : 1+z^4 = 4*u) (hB : z^3 = u * conj z)
    (hz : conj z * z = u) (r : Fin 2) :
    (success r).mulVec (dicke z) =
      (![(-2*z), 2*u] r) • ![-conj z,1] := by
  funext j
  fin_cases r <;> fin_cases j <;>
    norm_num [success, dicke, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first | linear_combination hA/2 - 2*hz | linear_combination 2*hB | linear_combination hA/2

private def pure {n : Type*} (v : n → ℂ) := vecMulVec v (star v)

private theorem actual (z u : ℂ) (hA : 1+z^4 = 4*u) (hB : z^3 = u * conj z)
    (hz : conj z * z = u) (hu : conj u = u) :
    (∑ r : Fin 2, success r * pure (dicke z) * (success r).conjTranspose) =
      (4*u+4*u^2) • pure ![-conj z,1] := by
  ext i j
  simp only [pure, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecs z u hA hB hz,
    Matrix.sum_apply, Fin.sum_univ_two, vecMulVec_apply, Matrix.smul_apply,
    Pi.star_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    map_mul, map_neg, map_ofNat, hu]
  linear_combination (norm := ring_nf) (4 * ![-conj z,1] i * conj (![-conj z,1] j))*hz


/-- Unit-trace input when u is the squared modulus of z. -/
def input (z : ℂ) (u : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  ((1 + (u : ℂ)) ^ 4)⁻¹ • pure (dicke z)

/-- The normalized qubit projector onto the line orthogonal to (1,z). -/
def target (z : ℂ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 + (u : ℂ))⁻¹ • pure ![-conj z,1]

/-- A complete instrument whose successful four-copy outcome is exactly
two thirds of the orthogonal-state projector on the cube promise. -/
theorem four_copy_instrument :
    (∑ r, (success r).conjTranspose * success r) +
      (∑ r, (failure r).conjTranspose * failure r) = 1 ∧
      ∀ (z : ℂ) (u : ℝ) (_ : 0 < u) (_ : conj z * z = (u : ℂ))
        (_ : z^4 = (u : ℂ)^2) (_ : 1 + u^2 = 4*u),
        PhyslibLeaf.MatrixMap.of_kraus success success (input z u) = (2/3 : ℂ) • target z u := by
  refine ⟨complete, ?_⟩
  intro z u hu hz h4 hlat
  have hA : 1 + z^4 = 4*(u : ℂ) := by rw [h4]; exact_mod_cast hlat
  have nz : z ≠ 0 := by
    intro h
    rw [h,mul_zero] at hz
    exact (Complex.ofReal_ne_zero.mpr hu.ne') hz.symm
  have hB : z^3 = (u : ℂ) * conj z := by
    apply mul_right_cancel₀ nz
    linear_combination h4 - (u : ℂ) * hz
  have hn : 1 + (u : ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ) + u ≠ 0 by linarith)
  have ratio : ((1+(u:ℂ))^4)⁻¹ * (4*u+4*(u:ℂ)^2) = (2/3) * (1+(u:ℂ))⁻¹ := by
    have hc : 1+(u:ℂ)^2=4*u := by exact_mod_cast hlat
    field_simp [hn]
    linear_combination -2 * hc
  rw [input, map_smul]
  simp only [PhyslibLeaf.MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [actual z u hA hB hz (Complex.conj_ofReal _), target, smul_smul, smul_smul, ratio]

end Four

namespace Five
/-- Matrix of monomial coefficients before Dicke normalization. -/
private def a : Matrix (Fin 2) (Fin 6) ℤ :=
  !![1,0,0,0,1,0; 0,-4,0,0,0,0]
private def b : Matrix (Fin 2) (Fin 6) ℤ :=
  !![0,0,0,-4,0,0; 1,0,0,0,1,0]
private def za : Matrix (Fin 2) (Fin 6) ℤ :=
  !![0,1,0,0,0,1; 0,0,-4,0,0,0]
private def zb : Matrix (Fin 2) (Fin 6) ℤ :=
  !![0,0,0,0,-4,0; 0,1,0,0,0,1]
private def rows : Fin 7 → Matrix (Fin 2) (Fin 6) ℤ :=
  ![2 • (a + zb), a + zb, a - zb, 3 • b, b, 3 • za, za]

set_option maxRecDepth 3000 in
private theorem gram :
    ∀ i j : Fin 6, (∑ r : Fin 7, ∑ x : Fin 2, rows r x i * rows r x j) =
    if i = j then 16 * (Nat.choose 5 i : ℤ) else 0 := by decide +kernel

private def weight (i : Fin 6) : ℂ := Real.sqrt (Nat.choose 5 i)
private theorem wpos (i : Fin 6) : 0 < (Nat.choose 5 i : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega : i.val ≤ 5)
private theorem wne (i : Fin 6) : weight i ≠ 0 := by
  unfold weight
  exact_mod_cast (Real.sqrt_pos.2 (wpos i)).ne'
private theorem wsquare (i : Fin 6) : weight i ^ 2 = Nat.choose 5 i := by
  unfold weight
  exact_mod_cast (Real.sq_sqrt (wpos i).le)

/-- The five-copy binomial embedding of the unnormalized qubit spinor (1,z). -/
def dicke (z : ℂ) (j : Fin 6) : ℂ := weight j * z ^ j.val
def kraus (r : Fin 7) : Matrix (Fin 2) (Fin 6) ℂ := fun x j => rows r x j / (4 * weight j)

private theorem gramC (i j : Fin 6) :
    (∑ r : Fin 7, ∑ x : Fin 2, (rows r x i : ℂ) * rows r x j) =
      if i = j then 16 * (Nat.choose 5 i : ℂ) else 0 := by
  exact_mod_cast gram i j

private theorem complete : (∑ r, (kraus r).conjTranspose * kraus r) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, kraus]
  simp only [star_div₀, star_mul', star_ofNat, weight, Complex.star_def,
    Complex.conj_ofReal, map_intCast]
  change (∑ r : Fin 7, ∑ x : Fin 2,
    (rows r x i : ℂ) / (4 * weight i) * ((rows r x j : ℂ) / (4 * weight j))) = _
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  rw [gramC]
  by_cases h : i = j
  · subst j
    simp only [ite_true, Matrix.one_apply_eq]
    field_simp [wne]
    linear_combination -16 * wsquare i
  · simp [h]

/-- Each output amplitude vector has zero overlap with the promised qubit. -/
private theorem orthogonal (z : ℂ) (hA : 1 + z^4 = 4 * (conj z * z))
    (hB : (conj z) * (1 + z^4) = 4*z^3) (r : Fin 7) :
    ((kraus r).mulVec (dicke z)) 0 + conj z * ((kraus r).mulVec (dicke z)) 1 = 0 := by
  have term (x : Fin 2) (i : Fin 6) :
      kraus r x i * dicke z i = (rows r x i : ℂ) * z ^ i.val / 4 := by
    simp [kraus, dicke, div_eq_mul_inv, wne, mul_comm, mul_left_comm]
  simp only [Matrix.mulVec, dotProduct, term]
  fin_cases r <;> norm_num [Fin.sum_univ_succ, rows, a, b, za, zb, Matrix.of_apply]
  · linear_combination (hA + z * hB) / 2
  · linear_combination (hA + z * hB) / 4
  · linear_combination (hA - z * hB) / 4
  · linear_combination 3*hB/4
  · linear_combination hB/4
  · linear_combination 3*z*hA/4
  · linear_combination z*hA/4
open D5.S3.Quantum.Foundation.FiniteStateChannel

private theorem promise (z : ℂ) (u : ℝ) (hu : 0 < u)
    (radius : conj z * z = (u : ℂ)) (fourth : z^4 = (u : ℂ)^2)
    (latitude : 1 + u^2 = 4*u) :
    1 + z^4 = 4 * (conj z * z) ∧ conj z * (1 + z^4) = 4*z^3 := by
  have hA : 1 + z^4 = 4 * (conj z * z) := by rw [radius, fourth]; exact_mod_cast latitude
  refine ⟨hA, ?_⟩
  have hn : z ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at radius
    exact (Complex.ofReal_ne_zero.mpr hu.ne') radius.symm
  apply mul_right_cancel₀ hn
  linear_combination 4 * ((conj z * z + (u : ℂ)) * radius - fourth) + (conj z * z) * hA

/-- Matrix action of the five-copy channel. -/
def action (X : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ r, kraus r * X * (kraus r).conjTranspose

/-- The single trace-preserving channel sends each promised five-copy input into
the orthogonal qubit ray. Arbitrary scaling of the input spinor includes its
normalized Dicke vector. -/
theorem five_copy_channel :
    ∃ channel : QuantumChannel (Fin 6) (Fin 2),
      (∀ X : Matrix (Fin 6) (Fin 6) ℂ, CStarMatrix.ofMatrix.symm
        (channel.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) = action X) ∧
      ∀ (z : ℂ) (u : ℝ) (_ : 0 < u) (_ : conj z * z = (u : ℂ))
        (_ : z^4 = (u : ℂ)^2) (_ : 1 + u^2 = 4*u) (c : ℂ),
        let v := c • dicke z
        (CStarMatrix.ofMatrix.symm
          (channel.toCompletelyPositiveMap (CStarMatrix.ofMatrix (vecMulVec v (star v))))).mulVec
            ![1,z] = 0 := by
  obtain ⟨channel, h⟩ := finite_kraus_quantum_channel kraus complete
  refine ⟨channel, h, ?_⟩
  intro z u hu hz hz4 hlat c v
  rw [h]
  have hp := promise z u hu hz hz4 hlat
  have annihilate (r : Fin 7) :
      ((kraus r * vecMulVec v (star v) * (kraus r).conjTranspose).mulVec ![1,z]) = 0 := by
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_mulVec]
    have dot : star ((kraus r).mulVec v) ⬝ᵥ ![1,z] = 0 := by
      have hor := congrArg conj (orthogonal z hp.1 hp.2 r)
      simp only [map_add, map_mul, RingHomCompTriple.comp_apply, map_zero] at hor
      simp [v, Matrix.mulVec_smul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, mul_assoc]
      linear_combination (conj c) * hor
    rw [dot]
    simp
  classical
  apply funext
  intro x
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ => congrFun (annihilate r) x


end Five

end
end D5.S3.Quantum.PureState.CubeAntipodeInstruments
