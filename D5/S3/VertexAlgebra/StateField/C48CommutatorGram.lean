/- GID: D5/S3/VertexAlgebra/StateField/C48CommutatorGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CommutatorGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the primary commutator Gram by reshuffling the squared matrix channel. -/

module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The coordinate Gram identity uses ordered pairs of output indices. The exterior
metric transported to skew matrices is half the Frobenius pairing. -/

public section

open Matrix
open scoped Kronecker

namespace D5.S3.VertexAlgebra.StateField.C48CommutatorGram

variable {n q : Type*}

/-- Reshuffling in the column-major convention of `Matrix.vec`. -/
@[expose] def reshuffle :
    Matrix (n × n) (n × n) ℝ →ₗ[ℝ] Matrix (n × n) (n × n) ℝ where
  toFun A := of fun p r => A (r.2, p.2) (r.1, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reshuffle_apply (A : Matrix (n × n) (n × n) ℝ) (p r : n × n) :
    reshuffle A p r = A (r.2, p.2) (r.1, p.1) := rfl

/-- (A_i \otimes A_i) represents (X \mapsto A_i X A_i^{\mathsf T}). -/
@[expose] noncomputable def channel [Fintype q] (A : q → Matrix n n ℝ) :
    Matrix (n × n) (n × n) ℝ :=
  ∑ i, A i ⊗ₖ A i

/-- The indexed Frobenius pairing. -/
@[expose] noncomputable def frobenius [Fintype n] (X Y : Matrix n n ℝ) : ℝ :=
  vec X ⬝ᵥ vec Y

/-- The image of (x \wedge y) in skew matrices. -/
@[expose] def wedgeMatrix (x y : n → ℝ) : Matrix n n ℝ :=
  vecMulVec y x - vecMulVec x y

/-- The commutator coordinates with the sign of the primary wedge map. -/
@[expose] noncomputable def commutatorCoordinates [Fintype n]
    (A : q → Matrix n n ℝ) (c : ℝ) (X : Matrix n n ℝ) : Matrix q q ℝ :=
  of fun i j => -(c / 2) * frobenius X (A i * A j - A j * A i)

/-- The orthogonal skew projection, in vectorized coordinates. -/
@[expose] noncomputable def skewPart (v : n × n → ℝ) : n × n → ℝ :=
  (1 / 2 : ℝ) • (v - v ∘ Prod.swap)

private theorem skew_dotProduct_transpose [Fintype n] {X : Matrix n n ℝ}
    (hX : Xᵀ = -X) (Y : Matrix n n ℝ) :
    vec X ⬝ᵥ (vec Y ∘ Prod.swap) = -(vec X ⬝ᵥ vec Y) := by
  rw [← vec_transpose, vec_dotProduct_vec, vec_dotProduct_vec,
    ← trace_transpose (Xᵀ * Yᵀ), transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm Y X, hX, Matrix.neg_mul, trace_neg, neg_neg]

private theorem skew_dotProduct_skewPart [Fintype n] {X : Matrix n n ℝ}
    (hX : Xᵀ = -X) (v : n × n → ℝ) :
    vec X ⬝ᵥ skewPart v = vec X ⬝ᵥ v := by
  obtain ⟨Y, rfl⟩ := vec_bijective.surjective v
  rw [skewPart, dotProduct_smul, dotProduct_sub, skew_dotProduct_transpose hX]
  simp only [smul_eq_mul]
  ring

private theorem skewPart_vec {Y : Matrix n n ℝ} (hY : Yᵀ = -Y) :
    skewPart (vec Y) = vec Y := by
  rw [skewPart, ← vec_transpose, hY, vec_neg]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  ring

private theorem reshuffle_channel [Fintype q] (A : q → Matrix n n ℝ) :
    reshuffle (channel A) = ∑ i, vecMulVec (vec (A i)) (vec (A i)) := by
  ext ⟨j, i⟩ ⟨l, k⟩
  simp only [reshuffle_apply, channel, Matrix.sum_apply, kronecker_apply, vecMulVec_apply, vec]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem reshuffle_channel_sq [Fintype n] [DecidableEq n] [Fintype q]
    (A : q → Matrix n n ℝ) :
    reshuffle (channel A ^ 2) =
      ∑ a, ∑ b, vecMulVec (vec (A a * A b)) (vec (A a * A b)) := by
  have h : channel A ^ 2 = channel (fun p : q × q => A p.1 * A p.2) := by
    simp only [pow_two, channel, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul,
      ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_comm
  rw [h, reshuffle_channel, ← Finset.univ_product_univ, Finset.sum_product]

private theorem reshuffle_sq_pairing [Fintype n] [DecidableEq n] [Fintype q]
    (A : q → Matrix n n ℝ) (X Y : Matrix n n ℝ) :
    vec X ⬝ᵥ (reshuffle (channel A ^ 2) *ᵥ vec Y) =
      ∑ a, ∑ b, frobenius X (A a * A b) * frobenius Y (A a * A b) := by
  rw [reshuffle_channel_sq]
  simp only [Matrix.sum_mulVec, dotProduct_sum, vecMulVec_mulVec, dotProduct_smul,
    op_smul_eq_mul, frobenius]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dotProduct_comm (vec (A a * A b)) (vec Y)]

/-- For a family with common transpose parity, the commutator Gram in the
exterior normalization is twice the skew compression of the reshuffled squared
channel, scaled by (c^2). Both skew inputs are in the coordinates of `wedgeMatrix`. -/
theorem commutator_gram_eq [Fintype n] [DecidableEq n] [Fintype q]
    (A : q → Matrix n n ℝ) (c ε : ℝ) (hε : ε ^ 2 = 1)
    (hA : ∀ a, (A a)ᵀ = ε • A a)
    (X Y : Matrix n n ℝ) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    frobenius (commutatorCoordinates A c X) (commutatorCoordinates A c Y) =
      2 * c ^ 2 * ((1 / 2) * (vec X ⬝ᵥ
        skewPart (reshuffle (channel A ^ 2) *ᵥ skewPart (vec Y)))) := by
  have entry (Z : Matrix n n ℝ) (hZ : Zᵀ = -Z) (a b : q) :
      commutatorCoordinates A c Z a b = -c * frobenius Z (A a * A b) := by
    have htranspose : (A a * A b)ᵀ = A b * A a := by
      rw [transpose_mul, hA a, hA b, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two,
        hε, one_smul]
    have hpair := skew_dotProduct_transpose hZ (A a * A b)
    rw [← vec_transpose, htranspose] at hpair
    unfold commutatorCoordinates frobenius
    rw [of_apply, vec_sub, dotProduct_sub, hpair]
    ring
  rw [skewPart_vec hY, skew_dotProduct_skewPart hX, reshuffle_sq_pairing]
  change (∑ p : q × q, commutatorCoordinates A c X p.2 p.1 *
      commutatorCoordinates A c Y p.2 p.1) = _
  simp only [← Finset.univ_product_univ, Finset.sum_product, entry _ hX, entry _ hY,
    Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  ring

private theorem vec_wedgeMatrix_single [DecidableEq n] (i j : n) :
    vec (wedgeMatrix (Pi.single i 1) (Pi.single j 1)) =
      Pi.single (i, j) 1 - Pi.single (j, i) 1 := by
  ext ⟨k, l⟩
  by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;>
    simp [vec, wedgeMatrix, Matrix.sub_apply, vecMulVec_apply, Pi.single_apply,
      Prod.ext_iff, eq_comm, hik, hil, hjk, hjl]

/-- If the commutators of the skew coordinates come from a self-adjoint map
\(T\) on wedges, the skew compression of the reshuffled channel square is
\(T^2\). The relation to \(T\) is checked on the ordered wedges of coordinate vectors. -/
theorem skew_channel_sq_eq [Fintype n] [DecidableEq n] (b : n → Matrix n n ℝ)
    (hb : ∀ i, (b i)ᵀ = -b i) (T : Matrix (n × n) (n × n) ℝ) (hT : Tᵀ = T)
    (hcomm : ∀ i j, vec (b i * b j - b j * b i) =
      T *ᵥ vec (wedgeMatrix (Pi.single i 1) (Pi.single j 1)))
    (X Y : Matrix n n ℝ) (hX : Xᵀ = -X) (hY : Yᵀ = -Y)
    (hTX : (T *ᵥ vec X) ∘ Prod.swap = -(T *ᵥ vec X))
    (hTY : (T *ᵥ vec Y) ∘ Prod.swap = -(T *ᵥ vec Y)) :
    vec X ⬝ᵥ skewPart (reshuffle (channel b ^ 2) *ᵥ skewPart (vec Y)) =
      vec X ⬝ᵥ (T ^ 2 *ᵥ vec Y) := by
  have commute (v w : n × n → ℝ) : v ⬝ᵥ (T *ᵥ w) = (T *ᵥ v) ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT]
  have entry (Z : Matrix n n ℝ) (hTZ : (T *ᵥ vec Z) ∘ Prod.swap = -(T *ᵥ vec Z))
      (i j : n) : commutatorCoordinates b 1 Z i j = -(T *ᵥ vec Z) (i, j) := by
    have hswap : (T *ᵥ vec Z) (j, i) = -(T *ᵥ vec Z) (i, j) :=
      congrFun hTZ (i, j)
    unfold commutatorCoordinates frobenius
    rw [of_apply, hcomm, commute, vec_wedgeMatrix_single, dotProduct_sub,
      dotProduct_single_one, dotProduct_single_one, hswap]
    ring
  have hgram := commutator_gram_eq b 1 (-1) (by norm_num)
    (fun i => by simpa using hb i) X Y hX hY
  have href : frobenius (commutatorCoordinates b 1 X) (commutatorCoordinates b 1 Y) =
      (T *ᵥ vec X) ⬝ᵥ (T *ᵥ vec Y) := by
    change (∑ p : n × n, commutatorCoordinates b 1 X p.2 p.1 *
      commutatorCoordinates b 1 Y p.2 p.1) = _
    simp only [dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      entry _ hTX, entry _ hTY, neg_mul_neg]
    exact Finset.sum_comm
  rw [href] at hgram
  rw [pow_two T, ← mulVec_mulVec, commute]
  convert hgram.symm using 1
  ring


private theorem reshuffle_reshuffle (A : Matrix (n × n) (n × n) ℝ) :
    reshuffle (reshuffle A) = A := by
  ext ⟨j, i⟩ ⟨l, k⟩
  rfl

private theorem reshuffle_one_pairing [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℝ) (hX : Xᵀ = -X) :
    vec X ⬝ᵥ (reshuffle 1 *ᵥ vec Y) = 0 := by
  have h : reshuffle (1 : Matrix (n × n) (n × n) ℝ) =
      vecMulVec (vec (1 : Matrix n n ℝ)) (vec (1 : Matrix n n ℝ)) := by
    ext ⟨j, i⟩ ⟨l, k⟩
    by_cases hij : i = j <;> by_cases hkl : k = l <;>
      simp [reshuffle_apply, vecMulVec_apply, Prod.ext_iff, hij, hkl]
  have hzero := skew_dotProduct_transpose hX (1 : Matrix n n ℝ)
  rw [← vec_transpose, transpose_one] at hzero
  have htrace : vec X ⬝ᵥ vec (1 : Matrix n n ℝ) = 0 := by
    linear_combination (1 / 2 : ℝ) * hzero
  rw [h, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, htrace, zero_mul]

/-- Exact conditional c=48 specialization on each of the three skew blocks.
The squared Ward crossing and the compressed projector readouts are matrix
hypotheses. The three block parameters are the eigenvalues of \(T,G_B,G_D\). -/
theorem c48_commutator_gram_on_block [Fintype n] [DecidableEq n] [Fintype q]
    (J : q → Matrix n n ℝ) (hJ : ∀ a, (J a)ᵀ = J a)
    (b : n → Matrix n n ℝ) (hb : ∀ i, (b i)ᵀ = -b i)
    (T P₀ Pskew P_B P_D : Matrix (n × n) (n × n) ℝ) (hT : Tᵀ = T)
    (hcomm : ∀ i j, vec (b i * b j - b j * b i) =
      T *ᵥ vec (wedgeMatrix (Pi.single i 1) (Pi.single j 1)))
    (X Y : Matrix n n ℝ) (hX : Xᵀ = -X) (hY : Yᵀ = -Y)
    (hTX : (T *ᵥ vec X) ∘ Prod.swap = -(T *ᵥ vec X))
    (t g d μ : ℝ) (hTY : T *ᵥ vec Y = t • vec Y)
    (hBlock : (t = 8375 / 8 ∧ g = 104725 / 8 ∧ d = 0 ∧ μ = 41595000) ∨
      (t = 325 / 8 ∧ g = 0 ∧ d = 41 ∧ μ = 2874375 / 4) ∨
      (t = -3 / 8 ∧ g = 0 ∧ d = 0 ∧ μ = 98766)) :
    let k : ℝ := 75 / 2096
    let lambda : ℝ := 104725 / 8
    let δ (s z : ℝ) := (z + s / 2 - k) ^ 2 - (-3 * s / 2 - k) ^ 2
    (1593 ^ 2 : ℝ) • (channel J ^ 2) =
        (1593 ^ 2 - 3 * 1593 * (5707 / 24) - 2 * 1593 * k) • reshuffle (channel J) +
        (9 / 4 : ℝ) • (channel b ^ 2) + (3 * k) • channel b + (k ^ 2) • 1 +
        ((k * (42987519 - 1) - 3 * lambda) ^ 2 - (3 * lambda + k) ^ 2) • P₀ +
        δ (-3 / 8) 0 • Pskew + (δ (8375 / 8) lambda - δ (-3 / 8) 0) • P_B +
        (δ (325 / 8) 0 - δ (-3 / 8) 0) • P_D →
    channel J *ᵥ vec Y = (1 / 1593 * (g + t / 2 - k)) • vec Y →
    reshuffle (channel b) *ᵥ vec Y = (2 * g) • vec Y →
    reshuffle P₀ *ᵥ vec Y = (1 / 42987519 : ℝ) • vec Y →
    reshuffle Pskew *ᵥ vec Y = (1 / 2 : ℝ) • vec Y →
    reshuffle P_B *ᵥ vec Y = (t / (2 * lambda)) • vec Y →
    reshuffle P_D *ᵥ vec Y = ((23 * t / 50 + 3 / 16 + (23 * g / 25 + 3 / 8 - d)) / 41) • vec Y →
    frobenius (commutatorCoordinates J 1593 X) (commutatorCoordinates J 1593 Y) =
      μ * ((1 / 2) * frobenius X Y) := by
  dsimp only
  intro hSq hF hB h₀ hSkew hPB hPD
  have hTYskew : (T *ᵥ vec Y) ∘ Prod.swap = -(T *ᵥ vec Y) := by
    rw [hTY]
    have hswap : vec Y ∘ Prod.swap = -(vec Y) := by
      rw [← vec_transpose, hY, vec_neg]
    funext p
    change t * (vec Y ∘ Prod.swap) p = -(t * vec Y p)
    rw [hswap, Pi.neg_apply, mul_neg]
  have hH₂ := skew_channel_sq_eq b hb T hT hcomm X Y hX hY hTX hTYskew
  rw [skewPart_vec hY, skew_dotProduct_skewPart hX, pow_two T, ← mulVec_mulVec,
    hTY, mulVec_smul, hTY, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hH₂
  have h := congrArg (fun M => vec X ⬝ᵥ (reshuffle M *ᵥ vec Y)) hSq
  simp only [map_add, map_smul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, reshuffle_reshuffle, hF, hB, h₀, hSkew, hPB, hPD, reshuffle_one_pairing X Y hX,
    hH₂, mul_zero, add_zero] at h
  rw [commutator_gram_eq J 1593 1 (by norm_num) (fun i => by simpa using hJ i) X Y hX hY,
    skewPart_vec hY, skew_dotProduct_skewPart hX]
  change _ = μ * (1 / 2 * (vec X ⬝ᵥ vec Y))
  rcases hBlock with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals linear_combination h

end D5.S3.VertexAlgebra.StateField.C48CommutatorGram
