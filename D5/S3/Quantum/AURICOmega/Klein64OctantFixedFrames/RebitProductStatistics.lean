/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitProductStatistics
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitProductStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real product statistics determine paired matrix entries and bound the purity of positive matrices. -/

import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
/-- Computational words obtained by prepending one real two-level site at a time. -/
abbrev Word : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin 2 × Word n

instance wordFintype (n : ℕ) : Fintype (Word n) :=
  match n with
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := wordFintype n; inferInstanceAs (Fintype (Fin 2 × Word n))

instance wordDecidableEq (n : ℕ) : DecidableEq (Word n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => letI := wordDecidableEq n; inferInstanceAs (DecidableEq (Fin 2 × Word n))

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Fin 2 × Word n) = 2 ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']
 
private def phase : (n : ℕ) → Word n → ℝ × ℝ
  | 0, _ => (1, 0)
  | n + 1, (b, w) =>
    let q := phase n w
    if b = 0 then q else (-q.2, q.1)

private theorem phase_norm (n : ℕ) (w : Word n) :
    (phase n w).1 ^ 2 + (phase n w).2 ^ 2 = 1 := by
  induction n with
  | zero => norm_num [phase]
  | succ n ih =>
    obtain ⟨b, u⟩ := w
    by_cases h : b = 0
    · simpa [phase,h] using ih u
    · simpa [phase,h,add_comm] using ih u

private def phaseColumns (n : ℕ) : Matrix (Word n) (Fin 2) ℝ :=
  fun w b => if b = 0 then (phase n w).1 else (phase n w).2

private theorem phase_columns_dot (n : ℕ) (a b : Fin 2) :
    (∑ w : Word (n + 1), phaseColumns (n + 1) w a * phaseColumns (n + 1) w b) =
      if a = b then (2 : ℝ) ^ n else 0 := by
  classical
  change (∑ w : Fin 2 × Word n, phaseColumns (n + 1) w a * phaseColumns (n + 1) w b) = _
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  fin_cases a <;> fin_cases b <;>
    simp only [phaseColumns, phase, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceEq, ite_true, ite_false]
  · simp_rw [← sq, neg_sq, phase_norm]
    simp [card_word]
  · simp [mul_comm]
  · simp [mul_comm]
  · simp_rw [← sq, add_comm, phase_norm]
    simp [card_word]

private theorem phase_gram (n : ℕ) :
    (phaseColumns (n + 1))ᴴ * phaseColumns (n + 1) = (2 : ℝ) ^ n • 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [phase_columns_dot]
  by_cases h : a = b <;> simp [h]

/-- The real Gram matrix of the two phase columns, with unit trace. -/
noncomputable def phaseDensity (n : ℕ) : Matrix (Word n) (Word n) ℝ :=
  ((2 : ℝ) ^ n)⁻¹ • (phaseColumns n * (phaseColumns n)ᴴ)

theorem phase_density_posSemidef (n : ℕ) : (phaseDensity n).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

theorem phase_density_diag (n : ℕ) (w : Word n) :
    phaseDensity n w w = ((2 : ℝ) ^ n)⁻¹ := by
  simp only [phaseDensity, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial, smul_eq_mul, Fin.sum_univ_two, phaseColumns]
  rw [show (0 : Fin 2) = 0 from rfl, ite_true]
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  simp only [← sq, phase_norm, mul_one]

theorem phase_density_trace (n : ℕ) : (phaseDensity n).trace = 1 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, phase_density_diag, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_word, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

theorem phase_density_sq (n : ℕ) :
    phaseDensity (n + 1) * phaseDensity (n + 1) = (1 / 2 : ℝ) • phaseDensity (n + 1) := by
  classical
  let Q := phaseColumns (n + 1)
  have hQ : Qᴴ * Q = (2 : ℝ) ^ n • 1 := phase_gram n
  have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
  change ((2 : ℝ) ^ (n+1))⁻¹ • (Q * Qᴴ) * (((2 : ℝ) ^ (n+1))⁻¹ • (Q * Qᴴ)) = _
  rw [Matrix.smul_mul, Matrix.mul_smul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q Qᴴ, hQ, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  change _ = (1 / 2 : ℝ) • (((2 : ℝ) ^ (n+1))⁻¹ • (Q * Qᴴ))
  simp only [smul_smul]
  congr 1
  rw [pow_succ]
  field_simp

/-- A product vector in computational coordinates. -/
def productVector : (n : ℕ) → (Fin n → Fin 2 → ℝ) → Word n → ℝ
  | 0, _, _ => 1
  | n + 1, siteVec, (b, w) => siteVec 0 b * productVector n (fun j => siteVec j.succ) w

private theorem phase_product_vector (n : ℕ) (u : Fin n → Fin 2 → ℝ) :
    ((∑ w, productVector n u w * (phase n w).1) ^ 2 +
      (∑ w, productVector n u w * (phase n w).2) ^ 2) =
      ∏ j, ((u j 0) ^ 2 + (u j 1) ^ 2) := by
  classical
  induction n with
  | zero => simp [productVector, phase]
  | succ n ih =>
    let v := fun j : Fin n => u j.succ
    let x := ∑ w, productVector n v w * (phase n w).1
    let y := ∑ w, productVector n v w * (phase n w).2
    have hx : (∑ w, productVector (n+1) u w * (phase (n+1) w).1) =
        u 0 0 * x - u 0 1 * y := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [productVector, phase, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false]
      simp only [x, y, v, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : (∑ w, productVector (n+1) u w * (phase (n+1) w).2) =
        u 0 0 * y + u 0 1 * x := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [productVector, phase, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false]
      simp only [x, y, v, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hx, hy, Fin.prod_univ_succ]
    calc
      _ = (u 0 0 ^ 2 + u 0 1 ^ 2) * (x ^ 2 + y ^ 2) := by ring
      _ = _ := by rw [show x ^ 2 + y ^ 2 = ∏ j, (v j 0 ^ 2 + v j 1 ^ 2) from ih v]

/-- The Wootters mixed state has the same product-vector quadratic form as the uniform state. -/
theorem phase_density_product (n : ℕ) (u : Fin n → Fin 2 → ℝ) :
    (productVector n u) ⬝ᵥ (phaseDensity n *ᵥ (productVector n u)) =
      ((2 : ℝ) ^ n)⁻¹ * ∏ j, ((u j 0) ^ 2 + (u j 1) ^ 2) := by
  classical
  let v := productVector n u
  let Q := phaseColumns n
  change v ⬝ᵥ ((((2 : ℝ) ^ n)⁻¹ • (Q * Qᴴ)) *ᵥ v) = _
  rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
  congr 1
  have hv (b : Fin 2) : (Qᴴ *ᵥ v) b = (v ᵥ* Q) b := by
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change (v ᵥ* Q) ⬝ᵥ (Qᴴ *ᵥ v) = _
  simp only [dotProduct, hv, Fin.sum_univ_two, Matrix.vecMul]
  simpa [Q, v, dotProduct, phaseColumns, pow_two] using phase_product_vector n u

theorem word_nonempty (n : ℕ) : Nonempty (Word n) := by
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih => exact ⟨(0, Classical.choice ih)⟩

/-- Equality with the uniform state on all real rank-one product tests.
The local vectors need no normalization. -/
def Flat (n : ℕ) (A : Matrix (Word n) (Word n) ℝ) : Prop :=
  ∀ u : Fin n → Fin 2 → ℝ,
    productVector n u ⬝ᵥ (A *ᵥ productVector n u) =
      ((2 : ℝ) ^ n)⁻¹ * ∏ j, (u j 0 ^ 2 + u j 1 ^ 2)

private def basisSites : (n : ℕ) → Word n → Fin n → Fin 2 → ℝ
  | 0, _ => Fin.elim0
  | n + 1, (b, w) => Fin.cons (Pi.single b 1) (basisSites n w)

private theorem productVector_cons (n : ℕ) (u : Fin 2 → ℝ) (v : Fin n → Fin 2 → ℝ)
    (b : Fin 2) (w : Word n) :
    productVector (n + 1) (Fin.cons u v) (b, w) = u b * productVector n v w := by
  simp only [productVector, Fin.cons_zero, Fin.cons_succ]

private theorem productNorm_cons (n : ℕ) (u : Fin 2 → ℝ) (v : Fin n → Fin 2 → ℝ) :
    let sites : Fin (n + 1) → Fin 2 → ℝ := Fin.cons u v
    (∏ j, (sites j 0 ^ 2 + sites j 1 ^ 2)) =
      (u 0 ^ 2 + u 1 ^ 2) * ∏ j, (v j 0 ^ 2 + v j 1 ^ 2) := by
  dsimp only
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem singleNorm (b : Fin 2) :
    let u : Fin 2 → ℝ := Pi.single b 1
    u 0 ^ 2 + u 1 ^ 2 = 1 := by
  fin_cases b <;> norm_num [Pi.single_apply]

private theorem productVector_basis (n : ℕ) (w : Word n) :
    productVector n (basisSites n w) = Pi.single w 1 := by
  induction n with
  | zero =>
    funext v
    cases w
    cases v
    simp [productVector]
  | succ n ih =>
    obtain ⟨b, w⟩ := w
    funext v
    obtain ⟨d, v⟩ := v
    rw [basisSites, productVector_cons, ih]
    by_cases h : b = d <;> by_cases h' : w = v <;>
      simp [Prod.mk.injEq, h, h']

private theorem productNorm_basis (n : ℕ) (w : Word n) :
    (∏ j, (basisSites n w j 0 ^ 2 + basisSites n w j 1 ^ 2)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, w⟩ := w
    rw [basisSites, productNorm_cons, singleNorm, ih w, mul_one]

theorem Flat.diag {n : ℕ} {A : Matrix (Word n) (Word n) ℝ}
    (hA : Flat n A) (w : Word n) :
    A w w = ((2 : ℝ) ^ n)⁻¹ := by
  have h := hA (basisSites n w)
  rwa [productVector_basis, productNorm_basis, mul_one, Matrix.mulVec_single,
    single_dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Matrix.col_apply, mul_one, one_mul] at h

private theorem productVector_pair (n : ℕ) (b : Fin 2) (w : Word n) :
    productVector (n + 2) (Fin.cons (Pi.single b 1) (Fin.cons (fun _ => 1) (basisSites n w))) =
      Pi.single (b, (0, w)) 1 + Pi.single (b, (1, w)) 1 := by
  funext x
  obtain ⟨d, e, v⟩ := x
  rw [productVector_cons, productVector_cons, productVector_basis, one_mul]
  by_cases h : b = d <;> by_cases h' : w = v <;> fin_cases e <;>
    norm_num [Pi.single_apply, Prod.mk.injEq, h, h']

theorem Flat.paired_zero {n : ℕ} {A : Matrix (Word (n + 2)) (Word (n + 2)) ℝ}
    (hA : Flat (n + 2) A) (hPSD : A.PosSemidef) (b : Fin 2) (w : Word n) :
    A (b, (0, w)) (b, (1, w)) = 0 := by
  have h := hA (Fin.cons (Pi.single b 1) (Fin.cons (fun _ => 1) (basisSites n w)))
  rw [productVector_pair, productNorm_cons, productNorm_cons, singleNorm,
    productNorm_basis] at h
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single,
    single_dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Matrix.col_apply, mul_one, one_mul, one_pow] at h
  have hsym : A (b, (1, w)) (b, (0, w)) = A (b, (0, w)) (b, (1, w)) := by
    simpa using hPSD.isHermitian.apply (b, (0, w)) (b, (1, w))
  rw [hA.diag, hA.diag, hsym] at h
  linarith

/-- First-site action in computational coordinates. -/
noncomputable def localLift (n : ℕ) (O : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Word (n + 1)) (Word (n + 1)) ℝ := by
  classical
  exact O ⊗ₖ (1 : Matrix (Word n) (Word n) ℝ)

theorem localLift_transpose (n : ℕ) (O : Matrix (Fin 2) (Fin 2) ℝ) :
    (localLift n O)ᵀ = localLift n Oᵀ := by
  classical
  unfold localLift
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

private theorem localLift_productVector (n : ℕ) (O : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin (n + 1) → Fin 2 → ℝ) :
    localLift n O *ᵥ productVector (n + 1) u =
      productVector (n + 1) (Fin.cons (O *ᵥ u 0) (fun j => u j.succ)) := by
  classical
  funext x
  obtain ⟨b, w⟩ := x
  let v : Word n → ℝ := productVector n (fun j => u j.succ)
  rw [productVector_cons]
  change (∑ y : Fin 2 × Word n, localLift n O (b, w) y * productVector (n + 1) u y) =
    (O *ᵥ u 0) b * v w
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single w]
  · simp [localLift, productVector, v, mul_assoc]
  · intro v' _ hne
    simp [localLift, Ne.symm hne]
  · simp

private theorem transpose_preserves_norm (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1)
    (u : Fin 2 → ℝ) :
    ((Oᵀ *ᵥ u) 0) ^ 2 + ((Oᵀ *ᵥ u) 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h : (Oᵀ *ᵥ u) ⬝ᵥ (Oᵀ *ᵥ u) = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  simpa only [dotProduct, Fin.sum_univ_two, ← pow_two] using h

theorem Flat.local_conj {n : ℕ} {A : Matrix (Word (n + 1)) (Word (n + 1)) ℝ}
    (hA : Flat (n + 1) A) (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    Flat (n + 1) (localLift n O * A * (localLift n O)ᵀ) := by
  intro u
  let v := productVector (n + 1) u
  let L := localLift n O
  let u' : Fin (n + 1) → Fin 2 → ℝ := Fin.cons (Oᵀ *ᵥ u 0) (fun j => u j.succ)
  have hprod : Lᵀ *ᵥ v = productVector (n + 1) u' := by
    rw [show Lᵀ = localLift n Oᵀ from localLift_transpose n O]
    exact localLift_productVector n Oᵀ u
  change v ⬝ᵥ ((L * A * Lᵀ) *ᵥ v) = _
  calc
    _ = (Lᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Lᵀ *ᵥ v)) := by
      simp only [← Matrix.mulVec_mulVec]
      simpa only [Matrix.transpose_transpose, dotProduct_comm]
        using Matrix.dotProduct_transpose_mulVec Lᵀ v (A *ᵥ (Lᵀ *ᵥ v))
    _ = _ := by
      rw [hprod, hA u']
      dsimp only [u']
      rw [productNorm_cons, Fin.prod_univ_succ, transpose_preserves_norm O hO]

theorem Flat.trace_eq_one {n : ℕ} {A : Matrix (Word n) (Word n) ℝ}
    (hA : Flat n A) : A.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, hA.diag, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_word, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

private theorem localLift_mul_transpose_classical (n : ℕ)
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    (by classical exact localLift n O * (localLift n O)ᵀ = 1) := by
  classical
  rw [localLift_transpose]
  unfold localLift
  rw [← Matrix.mul_kronecker_mul, hO, Matrix.mul_one, Matrix.one_kronecker_one]

theorem localLift_mul_transpose (n : ℕ) [DecidableEq (Word n)]
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    localLift n O * (localLift n O)ᵀ = 1 := by
  refine (localLift_mul_transpose_classical n O hO).trans ?_
  ext i j
  simp only [Matrix.one_apply]
  split_ifs <;> rfl

theorem Flat.local_conj_density {n : ℕ} {A : Matrix (Word (n + 1)) (Word (n + 1)) ℝ}
    (hA : Flat (n + 1) A) (hPSD : A.PosSemidef)
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    let B := localLift n O * A * (localLift n O)ᵀ
    Flat (n + 1) B ∧ B.PosSemidef ∧ B.trace = 1 := by
  have h := hA.local_conj O hO
  refine ⟨h, ?_, h.trace_eq_one⟩
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hPSD.mul_mul_conjTranspose_same (localLift n O)

private theorem pair_square_bound {n : Type*} [Fintype n]
    (B : Matrix n n ℝ) (hB : B.PosSemidef) {a : ℝ} (ha : 0 < a)
    (hdiag : ∀ x, B x x = a) (x u v : n) (horth : B u v = 0) :
    B x u ^ 2 + B x v ^ 2 ≤ a ^ 2 := by
  classical
  have hsym (i j : n) : B j i = B i j := by
    simpa using hB.isHermitian.apply i j
  have horth' : B v u = 0 := (hsym u v).trans horth
  have hp := hB.dotProduct_mulVec_nonneg
    (Pi.single x a - Pi.single u (B x u) - Pi.single v (B x v))
  rw [star_trivial] at hp
  simp only [Matrix.mulVec_sub, Matrix.mulVec_single, sub_dotProduct, dotProduct_sub,
    single_dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Matrix.col_apply, hdiag, horth, horth', hsym x u, hsym x v,
    mul_zero, zero_mul, sub_zero] at hp
  have hq : 0 ≤ a * (a ^ 2 - (B x u ^ 2 + B x v ^ 2)) := by
    convert hp using 1
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hq ha)

private theorem trace_mul_self_le_half_trace_sq_of_pos {n : Type*} [Fintype n]
    (B : Matrix (Fin 2 × n) (Fin 2 × n) ℝ) (hB : B.PosSemidef)
    {a : ℝ} (ha : 0 < a) (hdiag : ∀ x, B x x = a)
    (hpair : ∀ y, B (0, y) (1, y) = 0) :
    (B * B).trace ≤ B.trace ^ 2 / 2 := by
  classical
  have hsym (i j : Fin 2 × n) : B j i = B i j := by
    simpa using hB.isHermitian.apply i j
  have hrow (x : Fin 2 × n) :
      ∑ y, B x y * B y x ≤ (Fintype.card n : ℝ) * a ^ 2 := by
    simp_rw [hsym x]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    calc
      _ = ∑ y : n, (B x (0, y) ^ 2 + B x (1, y) ^ 2) := by
        simp only [pow_two]
      _ ≤ ∑ _ : n, a ^ 2 := Finset.sum_le_sum fun y _ =>
        pair_square_bound B hB ha hdiag x (0, y) (1, y) (hpair y)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (B * B).trace = ∑ x, ∑ y, B x y * B y x := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ ≤ ∑ _ : Fin 2 × n, (Fintype.card n : ℝ) * a ^ 2 :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = B.trace ^ 2 / 2 := by
      simp [Matrix.trace, Matrix.diag_apply, hdiag, nsmul_eq_mul, Fintype.card_prod]
      ring

/-- For a positive semidefinite matrix with equal diagonal and vanishing entries on
paired coordinates, the trace of its square is at most half its squared trace. -/
theorem trace_mul_self_le_half_trace_sq {n : Type*} [Fintype n]
    (B : Matrix (Fin 2 × n) (Fin 2 × n) ℝ) (hB : B.PosSemidef)
    {a : ℝ} (hdiag : ∀ x, B x x = a)
    (hpair : ∀ y, B (0, y) (1, y) = 0) :
    (B * B).trace ≤ B.trace ^ 2 / 2 := by
  by_cases hz : B.trace = 0
  · simp [hB.trace_eq_zero_iff.mp hz]
  · have htrace : B.trace = (Fintype.card (Fin 2 × n) : ℝ) * a := by
      simp [Matrix.trace, Matrix.diag_apply, hdiag, nsmul_eq_mul]
    have hpos : 0 < B.trace := lt_of_le_of_ne hB.trace_nonneg (Ne.symm hz)
    rw [htrace] at hpos
    exact trace_mul_self_le_half_trace_sq_of_pos B hB
      (pos_of_mul_pos_right hpos (Nat.cast_nonneg _)) hdiag hpair

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
