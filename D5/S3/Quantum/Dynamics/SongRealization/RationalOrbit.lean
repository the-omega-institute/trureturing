/- GID: D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/SongRealization/RationalOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational cosine data give orthonormal marked points on a finite rational skew orbit. -/

import D5.S3.Quantum.Dynamics.SongRealization.CosineWeights
import D5.S3.Quantum.Entanglement.Marginals.RationalQubitMixedEndpoint
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Rational orthonormal points on one skew orbit

This realizes Song's rotation blocks and rational initial vector in Theorem 5.5
and its proof. The rational four-square representation gives the squared
norm required for each block.
-/

namespace D5.S3.Quantum.Dynamics.SongRealization

open D5.S3.Quantum.Entanglement.Marginals.RationalQubitMixedEndpoint (four_rational_squares)
open Matrix Real NormedSpace
open scoped Matrix
noncomputable section

public abbrev OrbitBlock := Fin 4 ⊕ Fin 4

private def quaternionMatrix (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a,-b,-c,-d; b,a,-d,c; c,d,a,-b; d,-c,b,a]

private theorem quaternionGram (a b c d : ℚ) :
    let M := quaternionMatrix a b c d
    let s := a^2 + b^2 + c^2 + d^2
    M * Mᵀ = s • 1 ∧ Mᵀ * M = s • 1 := by
  dsimp only
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private def imaginaryQuaternionMatrix (a b c d : ℚ) : Matrix OrbitBlock OrbitBlock ℚ :=
  fromBlocks 0 (-quaternionMatrix a b c d) (quaternionMatrix a b c d)ᵀ 0

private theorem rationalSkewSquare (d : ℚ) (hd : 0 ≤ d) :
    ∃ A : Matrix OrbitBlock OrbitBlock ℚ, Aᵀ = -A ∧ A * A = (-d) • 1 := by
  obtain ⟨a,b,c,e,he⟩ := four_rational_squares d hd
  obtain ⟨h₁,h₂⟩ := quaternionGram a b c e
  rw [he] at h₁ h₂
  refine ⟨imaginaryQuaternionMatrix a b c e, ?_, ?_⟩
  · rw [imaginaryQuaternionMatrix, fromBlocks_transpose, fromBlocks_neg]
    simp
  · simp only [imaginaryQuaternionMatrix, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, h₁, h₂]
    rw [neg_zero, ← fromBlocks_one (l := Fin 4) (m := Fin 4), fromBlocks_smul]
    simp

private def paddedVector (a b c d : ℚ) : OrbitBlock → ℚ :=
  Sum.elim ![a,b,c,d] 0

private theorem rationalBlockNorm (q : ℚ) (hq : 0 ≤ q) :
    ∃ v : OrbitBlock → ℚ, v ⬝ᵥ v = q := by
  obtain ⟨a,b,c,d,h⟩ := four_rational_squares q hq
  refine ⟨paddedVector a b c d, ?_⟩
  simpa [paddedVector, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, pow_two, add_assoc] using h

open scoped Matrix.Norms.Operator in
private theorem exp_square_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (hJ : J * J = -1) (r : ℝ) :
    exp (r • J) = Real.cos r • (1 : Matrix n n ℝ) + Real.sin r • J := by
  let φ := Complex.liftAux J hJ
  have hφ : Continuous φ := by
    have hfun : (φ : ℂ → Matrix n n ℝ) = fun z => z.re • (1 : Matrix n n ℝ) + z.im • J := by
      funext z
      simp [φ, Algebra.algebraMap_eq_smul_one]
    rw [hfun]
    exact (Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)
  have he := NormedSpace.map_exp φ hφ ((r : ℂ) * Complex.I)
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_ofReal_mul_I] at he
  simp [φ, Algebra.algebraMap_eq_smul_one, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im] at he
  exact he.symm

open scoped Matrix.Norms.Operator in
private theorem exp_rationalSkewSquare {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d : ℝ) (hd : 0 < d) (hA : A * A = (-d) • 1) (t : ℝ) :
    exp (t • A) = cos (√d * t) • (1 : Matrix n n ℝ) +
      (sin (√d * t) / √d) • A := by
  have hs : √d ≠ 0 := (sqrt_pos.2 hd).ne'
  have hsq : √d * √d = d := mul_self_sqrt hd.le
  let J := (√d)⁻¹ • A
  have hJ : J * J = -1 := by
    dsimp [J]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hA, smul_smul,
      show (√d)⁻¹ * (√d)⁻¹ * -d = -1 by field_simp; nlinarith only [hsq]]
    simp
  have ht : (√d * t) • J = t • A := by
    dsimp [J]
    rw [smul_smul, show √d * t * (√d)⁻¹ = t by field_simp]
  rw [← ht, exp_square_neg_one J hJ]
  dsimp [J]
  rw [smul_smul]
  congr 1

variable {n : Type*} [Fintype n] [DecidableEq n]

public abbrev realMatrix (A : Matrix n n ℚ) : Matrix n n ℝ := A.map (Rat.castHom ℝ)
public abbrev realVector (v : n → ℚ) : n → ℝ := fun i => (v i : ℝ)

omit [DecidableEq n] in
theorem realVector_dot (v w : n → ℚ) :
    realVector v ⬝ᵥ realVector w = ((v ⬝ᵥ w : ℚ) : ℝ) :=
  (RingHom.map_dotProduct (Rat.castHom ℝ) v w).symm

omit [Fintype n] [DecidableEq n] in
private theorem realMatrix_skew (A : Matrix n n ℚ) (hA : Aᵀ = -A) :
    (realMatrix A)ᵀ = -realMatrix A := by
  ext i j
  have h := congrFun (congrFun hA i) j
  simpa using congrArg (fun q : ℚ => (q : ℝ)) h

private theorem realMatrix_square (A : Matrix n n ℚ) (d : ℚ) (hA : A * A = (-d) • 1) :
    realMatrix A * realMatrix A = (-(d : ℝ)) • 1 := by
  rw [← Matrix.map_mul, hA]
  ext i j
  by_cases h : i = j <;> simp [h]

omit [DecidableEq n] in
private theorem skewQuadratic (A : Matrix n n ℝ) (hA : Aᵀ = -A) (v : n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h := dotProduct_transpose_mulVec A v v
  rw [hA, neg_mulVec, dotProduct_neg] at h
  linarith

private theorem exp_skew_pair (A : Matrix n n ℝ) (hA : Aᵀ = -A)
    (v : n → ℝ) (s t : ℝ) :
    (exp (s • A) *ᵥ v) ⬝ᵥ (exp (t • A) *ᵥ v) =
      v ⬝ᵥ (exp ((t - s) • A) *ᵥ v) := by
  have htrans : (exp (s • A))ᵀ = exp ((-s) • A) := by
    rw [← Matrix.exp_transpose, transpose_smul, hA, smul_neg, neg_smul]
  rw [dotProduct_comm (exp (s • A) *ᵥ v), ← dotProduct_transpose_mulVec (exp (s • A)) v, mulVec_mulVec, htrans, ← Matrix.exp_add_of_commute]
  · rw [← add_smul, neg_add_eq_sub]
  · exact (Commute.refl A).smul_left (-s) |>.smul_right t

variable {o : Type*} [Fintype o] [DecidableEq o]

omit [DecidableEq n] in
private theorem blockDiagonal_mulVec_at (B : o → Matrix n n ℝ) (v : n × o → ℝ) (i : n) (k : o) :
    (blockDiagonal B *ᵥ v) (i,k) = (B k *ᵥ fun j => v (j,k)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

omit [DecidableEq n] in
private theorem blockDiagonal_dot (B : o → Matrix n n ℝ) (v : n × o → ℝ) :
    v ⬝ᵥ (blockDiagonal B *ᵥ v) =
      ∑ k : o, (fun i => v (i,k)) ⬝ᵥ (B k *ᵥ fun i => v (i,k)) := by
  simp only [dotProduct, Fintype.sum_prod_type, blockDiagonal_mulVec_at]
  exact Finset.sum_comm

private theorem blockExp (A : Matrix n n ℝ) (d : ℝ) (hd : 0 < d)
    (hA : A * A = (-d) • 1) (m : ℕ) (t : ℝ) :
    exp (t • ((m : ℝ) • A)) =
      cos ((m : ℝ) * (√d * t)) • (1 : Matrix n n ℝ) +
        (sin ((m : ℝ) * (√d * t)) / √d) • A := by
  rw [smul_smul, exp_rationalSkewSquare A d hd hA]
  rw [show √d * (t * (m : ℝ)) = (m : ℝ) * (√d * t) by ring]

public abbrev OrbitIndex (b : CosWeights) := OrbitBlock × ↥b.support

private def orbitGenerator (b : CosWeights) (A : Matrix OrbitBlock OrbitBlock ℚ) :
    Matrix (OrbitIndex b) (OrbitIndex b) ℚ :=
  blockDiagonal fun m => (m.val : ℚ) • A

private theorem orbitGenerator_skew (b : CosWeights) (A : Matrix OrbitBlock OrbitBlock ℚ)
    (hA : Aᵀ = -A) : (orbitGenerator b A)ᵀ = -orbitGenerator b A := by
  rw [orbitGenerator, blockDiagonal_transpose, ← blockDiagonal_neg]
  congr 1
  funext m
  rw [transpose_smul, hA, smul_neg]
  rfl

open scoped Matrix.Norms.Operator in
private theorem orbitGenerator_exp (b : CosWeights) (A : Matrix OrbitBlock OrbitBlock ℚ)
    (d : ℚ) (hd : 0 < d) (hA : A * A = (-d) • 1) (t : ℝ) :
    exp (t • realMatrix (orbitGenerator b A)) =
      blockDiagonal (fun m : b.support =>
        cos ((m.val : ℝ) * (√(d : ℝ) * t)) • (1 : Matrix OrbitBlock OrbitBlock ℝ) +
        (sin ((m.val : ℝ) * (√(d : ℝ) * t)) / √(d : ℝ)) • realMatrix A) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcast : realMatrix (orbitGenerator b A) =
      blockDiagonal (fun m : b.support => (m.val : ℝ) • realMatrix A) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k = l <;> simp [orbitGenerator, blockDiagonal_apply, h, Rat.cast_mul]
  rw [hcast, ← blockDiagonal_smul, Matrix.exp_blockDiagonal]
  congr 1
  funext m
  have he := Pi.coe_exp (𝔸 := fun _ : b.support => Matrix OrbitBlock OrbitBlock ℝ)
    (t • fun m : b.support => (m.val : ℝ) • realMatrix A) m
  exact he.trans (blockExp (realMatrix A) d hdR (realMatrix_square A d hA) m.val t)

private theorem orbitAmplitude (b : CosWeights) (A : Matrix OrbitBlock OrbitBlock ℚ)
    (d : ℚ) (hd : 0 < d) (hskew : Aᵀ = -A) (hA : A * A = (-d) • 1)
    (v : b.support → OrbitBlock → ℚ) (hv : ∀ m, v m ⬝ᵥ v m = b m.val)
    (t : ℝ) :
    realVector (fun p : OrbitIndex b => v p.2 p.1) ⬝ᵥ
      (exp (t • realMatrix (orbitGenerator b A)) *ᵥ
        realVector (fun p : OrbitIndex b => v p.2 p.1)) =
        cosEval (√(d : ℝ) * t) b := by
  rw [orbitGenerator_exp b A d hd hA t, blockDiagonal_dot, cosEval_eq_sum]
  rw [← Finset.sum_coe_sort b.support]
  apply Finset.sum_congr rfl
  intro m _
  change realVector (v m) ⬝ᵥ
      ((cos ((m.val : ℝ) * (√(d : ℝ) * t)) • (1 : Matrix OrbitBlock OrbitBlock ℝ) +
        (sin ((m.val : ℝ) * (√(d : ℝ) * t)) / √(d : ℝ)) • realMatrix A) *ᵥ realVector (v m)) = _
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, skewQuadratic (realMatrix A) (realMatrix_skew A hskew),
      smul_zero, add_zero]
  have hm : realVector (v m) ⬝ᵥ realVector (v m) = (b m.val : ℝ) := by
    rw [realVector_dot, hv]
  rw [hm, smul_eq_mul, mul_comm]

private theorem rationalOrbitAt (b : CosWeights) (A : Matrix OrbitBlock OrbitBlock ℚ)
    (d : ℚ) (hd : 0 < d) (hA : A * A = (-d) • 1)
    (u : OrbitIndex b → ℚ) (α : ℝ)
    (htrig : ∀ m : ℕ, ∃ c s : ℚ, (c : ℝ) = cos ((m : ℝ) * α) ∧
      (s : ℝ) = sin ((m : ℝ) * α) / √(d : ℝ)) :
    ∃ w : OrbitIndex b → ℚ,
      realVector w = exp ((α / √(d : ℝ)) • realMatrix (orbitGenerator b A)) *ᵥ
        realVector u := by
  classical
  choose c s hc hs using htrig
  let B := blockDiagonal (fun m : b.support =>
    c m.val • (1 : Matrix OrbitBlock OrbitBlock ℚ) + s m.val • A)
  refine ⟨B *ᵥ u, ?_⟩
  have hsqrt : √(d : ℝ) ≠ 0 := (sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have hangle : √(d : ℝ) * (α / √(d : ℝ)) = α := by field_simp
  have hB : realMatrix B = exp ((α / √(d : ℝ)) • realMatrix (orbitGenerator b A)) := by
    rw [orbitGenerator_exp b A d hd hA, hangle]
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k = l
    · subst l
      by_cases hij : i = j <;>
        simp [B, blockDiagonal_apply, hij, ← hc k.val, ← hs k.val, Rat.cast_mul]
    · simp [B, blockDiagonal_apply, h]
  rw [← hB]
  funext i
  exact RingHom.map_mulVec (Rat.castHom ℝ) B u i

/-- The finite rational orbit, with its full Gram kernel and all shifted marked amplitudes. -/
private theorem rationalOrbit {ι : Type*} [DecidableEq ι] (α : ι → ℝ) (b : CosWeights)
    (hb : ∀ m, 0 ≤ b m) (hmass : (∑ m ∈ b.support, b m) = 1)
    (hzero : ∀ i j, i ≠ j → cosEval (α i - α j) b = 0)
    (d : ℚ) (hd : 0 < d)
    (htrig : ∀ (i : ι) (m : ℕ), ∃ c s : ℚ, (c : ℝ) = cos ((m : ℝ) * α i) ∧
      (s : ℝ) = sin ((m : ℝ) * α i) / √(d : ℝ)) :
    ∃ (A₀ : Matrix (OrbitIndex b) (OrbitIndex b) ℚ) (u : OrbitIndex b → ℚ)
      (w : ι → OrbitIndex b → ℚ),
      A₀ᵀ = -A₀ ∧ u ⬝ᵥ u = 1 ∧
      (∀ i, realVector (w i) = exp ((α i / √(d : ℝ)) • realMatrix A₀) *ᵥ realVector u) ∧
      (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
      (∀ s t, (exp (s • realMatrix A₀) *ᵥ realVector u) ⬝ᵥ
        (exp (t • realMatrix A₀) *ᵥ realVector u) = cosEval (√(d : ℝ) * (t - s)) b) ∧
      (∀ i t, realVector (w i) ⬝ᵥ (exp (t • realMatrix A₀) *ᵥ realVector u) =
        cosEval (√(d : ℝ) * t - α i) b) := by
  classical
  obtain ⟨A,hskew,hA⟩ := rationalSkewSquare d hd.le
  choose v hv using fun m : b.support => rationalBlockNorm (b m.val) (hb m.val)
  let A₀ := orbitGenerator b A
  let u : OrbitIndex b → ℚ := fun p => v p.2 p.1
  have hskew₀ := orbitGenerator_skew b A hskew
  have hamp (t : ℝ) := orbitAmplitude b A d hd hskew hA v hv t
  choose w hw using fun i => rationalOrbitAt b A d hd hA u (α i) (htrig i)
  have hmassR : (∑ m ∈ b.support, (b m : ℝ)) = 1 := by exact_mod_cast hmass
  have hunit : cosEval 0 b = 1 := by
    rw [cosEval_eq_sum]
    simpa using hmassR
  have hun : u ⬝ᵥ u = 1 := by
    have hr : realVector u ⬝ᵥ realVector u = 1 := by
      simpa [A₀, u, hunit] using hamp 0
    rw [realVector_dot] at hr
    exact_mod_cast hr
  have hpair (s t : ℝ) :
      (exp (s • realMatrix A₀) *ᵥ realVector u) ⬝ᵥ
        (exp (t • realMatrix A₀) *ᵥ realVector u) = cosEval (√(d : ℝ) * (t - s)) b :=
    (exp_skew_pair (realMatrix A₀) (realMatrix_skew A₀ hskew₀) _ s t).trans (hamp (t - s))
  have hsqrt : √(d : ℝ) ≠ 0 := (sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have hang (x : ℝ) : √(d : ℝ) * (x / √(d : ℝ)) = x := by field_simp
  refine ⟨A₀,u,w,hskew₀,hun,hw,?_,hpair,?_⟩
  · intro i j
    have hreal : realVector (w i) ⬝ᵥ realVector (w j) =
        cosEval (α j - α i) b := by
      rw [hw i, hw j, hpair, mul_sub, hang, hang]
    rw [realVector_dot] at hreal
    by_cases hij : i = j
    · subst j
      rw [sub_self, hunit] at hreal
      simpa using (show w i ⬝ᵥ w i = 1 by exact_mod_cast hreal)
    · rw [hzero j i (Ne.symm hij)] at hreal
      simpa [hij] using (show w i ⬝ᵥ w j = 0 by exact_mod_cast hreal)
  · intro i t
    rw [hw i, hpair, mul_sub, hang]

omit [DecidableEq n] in
theorem rationalFrameGram {ι : Type*} [DecidableEq ι]
    (w : ι → n → ℚ) (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) :
    (Matrix.of fun k i => w i k : Matrix n ι ℚ)ᵀ *
      (Matrix.of fun k i => w i k : Matrix n ι ℚ) = 1 := by
  ext i j
  change w i ⬝ᵥ w j = _
  rw [hw, Matrix.one_apply]

/-- Exact specialization to the rational pairwise-cosine hypothesis, including the phase-one
marked amplitude locus for the period scale 2π/√d. -/
theorem songRationalOrbit {Λ : Set (AddCircle (1 : ℝ))}
    (hfinite : Λ.Finite) (hzero : 0 ∈ Λ)
    (hcos : ∀ x y : ℝ, (x : AddCircle (1 : ℝ)) ∈ Λ →
      (y : AddCircle (1 : ℝ)) ∈ Λ →
      ∃ q : ℚ, cos (2 * π * (x - y)) = (q : ℝ)) :
    ∃ (x : Λ → ℝ) (d : ℚ) (b : CosWeights),
      (∀ i, (x i : AddCircle (1 : ℝ)) = i.val) ∧ x ⟨0,hzero⟩ = 0 ∧
      0 < d ∧ (∀ m, 0 ≤ b m) ∧ 0 < b 0 ∧ 0 < b 1 ∧
      (∑ m ∈ b.support, b m) = 1 ∧
      ∃ (A₀ : Matrix (OrbitIndex b) (OrbitIndex b) ℚ) (u : OrbitIndex b → ℚ)
        (w : Λ → OrbitIndex b → ℚ),
        A₀ᵀ = -A₀ ∧ u ⬝ᵥ u = 1 ∧ w ⟨0,hzero⟩ = u ∧
        (∀ i, realVector (w i) =
          exp ((2 * π * x i / √(d : ℝ)) • realMatrix A₀) *ᵥ realVector u) ∧
        (∀ i, w i ⬝ᵥ w i = 1) ∧ (∀ i j, i ≠ j → w i ⬝ᵥ w j = 0) ∧
        (∀ s t, (exp (s • realMatrix A₀) *ᵥ realVector u) ⬝ᵥ
          (exp (t • realMatrix A₀) *ᵥ realVector u) = cosEval (√(d : ℝ) * (t - s)) b) ∧
        (∀ i t, realVector (w i) ⬝ᵥ (exp (t • realMatrix A₀) *ᵥ realVector u) =
          cosEval (√(d : ℝ) * t - 2 * π * x i) b) ∧
        (∀ i t, let a := realVector (w i) ⬝ᵥ (exp (t • realMatrix A₀) *ᵥ realVector u)
                let P := 2 * π / √(d : ℝ)
                (|a| = 1 ↔ ((t / P : ℝ) : AddCircle (1 : ℝ)) = i.val) ∧
                  (((t / P : ℝ) : AddCircle (1 : ℝ)) = i.val → a = 1)) := by
  classical
  obtain ⟨x,hx,hx0,d,hd,htrig,b,hb,hb0,hb1,hmass,hzeros,_⟩ :=
    songArithmeticAndWeights hfinite hzero hcos
  obtain ⟨A₀,u,w,hskew,hunit,hw,hgram,hpair,hamp⟩ :=
    rationalOrbit (fun i => 2 * π * x i) b hb hmass
      (fun i j hij => by simpa only [mul_sub] using hzeros i j hij) d hd htrig
  have hanchor : w ⟨0,hzero⟩ = u := by
    have hh := hw ⟨0,hzero⟩
    simp only [hx0, mul_zero, zero_div, zero_smul, NormedSpace.exp_zero, one_mulVec] at hh
    funext k
    have hk := congrFun hh k
    exact_mod_cast hk
  refine ⟨x,d,b,hx,hx0,hd,hb,hb0,hb1,hmass,A₀,u,w,hskew,hunit,hanchor,hw,
    fun i => by simpa using hgram i i, fun i j hij => by simpa [hij] using hgram i j,
    hpair,hamp,?_⟩
  intro i t
  dsimp only
  rw [hamp]
  have hs : √(d : ℝ) ≠ 0 := (sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have hπ : 2 * π ≠ 0 := by positivity
  have ht : √(d : ℝ) * t - 2 * π * x i =
      2 * π * (t / (2 * π / √(d : ℝ)) - x i) := by
    field_simp
  rw [ht, ← hx i]
  exact cosEval_normalized_shift b hb hb0 hb1 hmass _ _

open scoped Matrix.Norms.Operator in
theorem mapMatrix_real_exp (A : Matrix n n ℝ) :
    (exp A).map Complex.ofRealHom = exp (A.map Complex.ofRealHom) := by
  let f : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := by
    change Continuous (fun B : Matrix n n ℝ => B.map Complex.ofRealHom)
    exact continuous_id.matrix_map Complex.continuous_ofReal
  exact NormedSpace.map_exp f hf A

end
end D5.S3.Quantum.Dynamics.SongRealization
