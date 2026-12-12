/- GID: D5/S3/Quantum/QuantumChannels/ReferenceFullSupport
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/ReferenceFullSupport
   mirror-E: none(waiver:content-registration-pending)
   anchors: []
   utility: none
   digest: Three zero wrong-sign weights on a full-support preparation factor the reference channel. -/

import D5.S3.Quantum.Foundation.FiniteKrausChannel
import D5.S3.Quantum.QuantumChannels.SparseProbeCoercivity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Full-support reference calibration

The three absolute wrong-sign trace weights of a fixed selected Kraus family
identify identity transport on the reference qubit. The proof diagonalizes
the spectator preparation, applies qubit-block rigidity, and reconstructs
the canonical matrix map.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators ComplexConjugate ComplexOrder Kronecker
open Matrix
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

noncomputable section

namespace D5.S3.Quantum.QuantumChannels.ReferenceFullSupport

private def projector {a : Type*} (v : a → ℂ) : Matrix a a ℂ :=
  vecMulVec v (star v)

private theorem trace_projector_mul_projector {b : Type*} [Fintype b] (y x : b → ℂ) :
    trace (projector y * projector x) = (Complex.normSq (star y ⬝ᵥ x) : ℂ) := by
  rw [projector, projector, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul,
    trace_vecMulVec, dotProduct_star, dotProduct_comm x (star y), smul_eq_mul]
  exact Complex.mul_conj _

private theorem kraus_projector {a b : Type*} [Fintype a]
    (K : Matrix b a ℂ) (x : a → ℂ) :
    K * projector x * K.conjTranspose = projector (K *ᵥ x) := by
  simp only [projector, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

private theorem trace_loss_of_ensemble
    {a b κ ι ο : Type*} [Fintype a] [Fintype b] [Fintype κ] [Fintype ι] [Fintype ο]
    [DecidableEq a] (K : κ → Matrix b a ℂ) (p : ι → ℝ) (x : ι → a → ℂ)
    (y : ο → b → ℂ) :
    (trace ((∑ o, projector (y o)) * MatrixMap.of_kraus K K
      (∑ i, (p i : ℂ) • projector (x i)))).re =
      ∑ j, ∑ i, ∑ o, p i * Complex.normSq (star (y o) ⬝ᵥ (K j *ᵥ x i)) := by
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum, trace_smul,
    Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, smul_eq_mul, kraus_projector, trace_projector_mul_projector]

private def inSlice {a r : Type*} [DecidableEq a] (i : a) (v : r → ℂ) :
    a × r → ℂ := fun s => if s.1 = i then v s.2 else 0

private theorem diagonal_kron_projector
    {a r : Type*} [Fintype a] [DecidableEq a] (p : a → ℂ) (v : r → ℂ) :
    diagonal p ⊗ₖ projector v = ∑ i, p i • projector (inSlice i v) := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [kronecker_apply, diagonal_apply, projector, vecMulVec_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, inSlice, Pi.star_apply, apply_ite, star_zero]
  by_cases h : a = b
  · subst b
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [show a ≠ i from Ne.symm hi]
    · simp
  · rw [ite_eq_right h, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases ha : a = i
    · simp [ha, show b ≠ i from fun hb => h (ha.trans hb.symm)]
    · simp [ha]

private theorem effect_kron_projector
    {b r : Type*} [Fintype b] [DecidableEq b] (w : r → ℂ) :
    (1 : Matrix b b ℂ) ⊗ₖ projector w = ∑ o, projector (inSlice o w) := by
  rw [← diagonal_one]
  simpa only [one_smul] using (diagonal_kron_projector (fun _ : b => (1 : ℂ)) w)

private abbrev block {a b r : Type*}
    (K : Matrix (b × r) (a × r) ℂ) (i : a) (o : b) : Matrix r r ℂ :=
  K.submatrix (fun u => (o, u)) (fun s => (i, s))

private theorem slice_amplitude
    {a b r : Type*} [Fintype a] [Fintype b] [Fintype r] [DecidableEq a] [DecidableEq b]
    (K : Matrix (b × r) (a × r) ℂ) (i : a) (o : b) (v w : r → ℂ) :
    star (inSlice o w) ⬝ᵥ (K *ᵥ inSlice i v) = star w ⬝ᵥ (block K i o *ᵥ v) := by
  have h (o' : b) (u : r) : (K *ᵥ inSlice i v) (o', u) = (block K i o' *ᵥ v) u := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, inSlice, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, block, submatrix_apply]
  simp only [dotProduct, Fintype.sum_prod_type, h, Pi.star_apply, inSlice, apply_ite, star_zero,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The absolute wrong-sign weight in input spectral coordinates. -/
private theorem trace_wrong_sign_eq_sum
    {a b r κ : Type*} [Fintype a] [Fintype b] [Fintype r] [Fintype κ]
    [DecidableEq a] [DecidableEq b] [DecidableEq r] (K : κ → Matrix (b × r) (a × r) ℂ)
    (p : a → ℝ) (v w : r → ℂ) :
    (trace (((1 : Matrix b b ℂ) ⊗ₖ projector w) *
      MatrixMap.of_kraus K K (diagonal (fun i => (p i : ℂ)) ⊗ₖ projector v))).re =
      ∑ j, ∑ i, ∑ o, p i * Complex.normSq (star w ⬝ᵥ (block (K j) i o *ᵥ v)) := by
  rw [diagonal_kron_projector, effect_kron_projector, trace_loss_of_ensemble]
  simp only [slice_amplitude]

private theorem trace_wrong_sign_eq_sum_of_basis
    {a b r κ : Type*} [Fintype a] [Fintype b] [Fintype r] [Fintype κ]
    [DecidableEq a] [DecidableEq b] [DecidableEq r] (K : κ → Matrix (b × r) (a × r) ℂ)
    (σ U : Matrix a a ℂ) (p : a → ℝ)
    (hσ : σ = U * diagonal (fun i => (p i : ℂ)) * U.conjTranspose) (v w : r → ℂ) :
    (trace (((1 : Matrix b b ℂ) ⊗ₖ projector w) *
      MatrixMap.of_kraus K K (σ ⊗ₖ projector v))).re =
      ∑ j, ∑ i, ∑ o, p i * Complex.normSq
        (star w ⬝ᵥ (block (K j * (U ⊗ₖ (1 : Matrix r r ℂ))) i o *ᵥ v)) := by
  let V := U ⊗ₖ (1 : Matrix r r ℂ)
  let D := diagonal (fun i => (p i : ℂ)) ⊗ₖ projector v
  have hinput : σ ⊗ₖ projector v = V * D * V.conjTranspose := by
    rw [hσ]
    dsimp only [V, D]
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, one_mul, mul_one]
  have hmap : MatrixMap.of_kraus K K (σ ⊗ₖ projector v) =
      MatrixMap.of_kraus (fun j => K j * V) (fun j => K j * V) D := by
    rw [hinput]
    simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
      conjTranspose_mul, Matrix.mul_assoc]
  rw [hmap]
  exact trace_wrong_sign_eq_sum (fun j => K j * V) p v w

/-- The positive spectral weights and rotated blocks for a full-support spectator. -/
private theorem trace_wrong_sign_eq_sum_of_posDef
    {a b r κ : Type*} [Fintype a] [Fintype b] [Fintype r] [Fintype κ]
    [DecidableEq a] [DecidableEq b] [DecidableEq r] (K : κ → Matrix (b × r) (a × r) ℂ)
    {σ : Matrix a a ℂ} (hσ : σ.PosDef) (v w : r → ℂ) :
    (trace (((1 : Matrix b b ℂ) ⊗ₖ projector w) *
      MatrixMap.of_kraus K K (σ ⊗ₖ projector v))).re =
      ∑ j, ∑ i, ∑ o, hσ.isHermitian.eigenvalues i * Complex.normSq
        (star w ⬝ᵥ (block (K j * ((hσ.isHermitian.eigenvectorUnitary : Matrix a a ℂ) ⊗ₖ
          (1 : Matrix r r ℂ))) i o *ᵥ v)) := by
  apply trace_wrong_sign_eq_sum_of_basis
  have hs := hσ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  exact hs



open D5.S3.Quantum.QuantumChannels.SparseProbeCoercivity
open Complex (normSq)

private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def plusProbe : Fin 2 → ℂ :=
  fun _ => (Real.sqrt (1 / 2 : ℝ) : ℂ)

private def wrong (C : QubitMatrix) : Fin 3 → ℂ :=
  ![C 1 0, C 0 1, (C 0 0 + C 0 1 - (C 1 0 + C 1 1)) / 2]

private theorem probeLoss_eq_sum_wrong (C : QubitMatrix) :
    probeLoss C plusProbe = ∑ r, normSq (wrong C r) := by
  let t : ℝ := Real.sqrt (1 / 2 : ℝ)
  have ht : t * t = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have htC : (t : ℂ) * t = 1 / 2 := by
    rw [← Complex.ofReal_mul, ht, Complex.ofReal_div]
    norm_num
  have htn : normSq (t : ℂ) = 1 / 2 := by simpa [Complex.normSq_apply] using ht
  have hv : ∑ i, normSq (plusProbe i) = 1 := by
    change ∑ _i : Fin 2, normSq (t : ℂ) = 1
    norm_num [Fin.sum_univ_two, htn]
  let x := C 0 0 + C 0 1
  let y := C 1 0 + C 1 1
  have hrow (i : Fin 2) : C.mulVec plusProbe i = (C i 0 + C i 1) * t := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, plusProbe, t, add_mul]
  have hinner : (∑ i, conj (plusProbe i) * C.mulVec plusProbe i) = (x + y) / 2 := by
    simp only [Fin.sum_univ_two, hrow, plusProbe, Complex.conj_ofReal]
    change (t : ℂ) * (x * t) + t * (y * t) = _
    calc
      _ = (x + y) * ((t : ℂ) * t) := by ring
      _ = _ := by simp [htC, div_eq_mul_inv]
  have hres := residual_identity (C.mulVec plusProbe) plusProbe hv
  change (∑ i, normSq (C.mulVec plusProbe i -
    (∑ j, conj (plusProbe j) * C.mulVec plusProbe j) * plusProbe i)) =
    survivalLoss C plusProbe at hres
  have hplus : survivalLoss C plusProbe = normSq ((x - y) / 2) := by
    rw [← hres, hinner, Fin.sum_univ_two, hrow 0, hrow 1]
    change normSq (x * t - (x + y) / 2 * t) + normSq (y * t - (x + y) / 2 * t) = _
    have hx : x * t - (x + y) / 2 * t = ((x - y) / 2) * t := by ring
    have hy : y * t - (x + y) / 2 * t = -((x - y) / 2) * t := by ring
    rw [hx, hy]
    simp [htn]
    ring
  rw [probeLoss, hplus]
  simp [offSq, wrong, Fin.sum_univ_succ, x, y, add_comm, add_left_comm, add_assoc]

private theorem kraus_kronecker_of_full_support_zero_loss
    {a b κ : Type*} [Fintype a] [Fintype b] [Fintype κ]
    (K : κ → Matrix (b × Fin 2) (a × Fin 2) ℂ)
    (p : a → ℝ) (hp : ∀ i, 0 < p i)
    (hzero : (∑ j : κ, ∑ i : a, ∑ o : b,
      p i * probeLoss
        ((K j).submatrix (fun r : Fin 2 => (o, r)) (fun s : Fin 2 => (i, s)))
        (fun _ : Fin 2 => (Real.sqrt (1 / 2 : ℝ) : ℂ))) = 0) :
    ∃ A : κ → Matrix b a ℂ, ∀ j, K j = A j ⊗ₖ (1 : QubitMatrix) := by
  let C (j : κ) (i : a) (o : b) : QubitMatrix :=
    (K j).submatrix (fun r => (o, r)) (fun s => (i, s))
  change (∑ j, ∑ i, ∑ o, p i * probeLoss (C j i o) plusProbe) = 0 at hzero
  simp only [probeLoss_eq_sum_wrong, Finset.mul_sum] at hzero
  have hnonneg (j : κ) (i : a) (o : b) (r : Fin 3) :
      0 ≤ p i * normSq (wrong (C j i o) r) :=
    mul_nonneg (hp i).le (Complex.normSq_nonneg _)
  have hwrong (j : κ) (i : a) (o : b) (r : Fin 3) : wrong (C j i o) r = 0 := by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun o _ =>
        Finset.sum_nonneg fun r _ => hnonneg j i o r)).mp hzero j (Finset.mem_univ j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun r _ => hnonneg j i o r)).mp
        hj i (Finset.mem_univ i)
    have ho := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ =>
      Finset.sum_nonneg fun r _ => hnonneg j i o r)).mp hi o (Finset.mem_univ o)
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hnonneg j i o r)).mp
      ho r (Finset.mem_univ r)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (hp i).ne')
  let A (j : κ) : Matrix b a ℂ := Matrix.of (fun o i => C j i o 0 0)
  refine ⟨A, fun j => Matrix.ext ?_⟩
  rintro ⟨o, r⟩ ⟨i, s⟩
  rw [Matrix.kronecker_apply (A j) (1 : QubitMatrix)]
  change C j i o r s = C j i o 0 0 * (1 : QubitMatrix) r s
  have h10 : C j i o 1 0 = 0 := hwrong j i o 0
  have h01 : C j i o 0 1 = 0 := hwrong j i o 1
  have hX : (C j i o 0 0 + C j i o 0 1 - (C j i o 1 0 + C j i o 1 1)) / 2 = 0 :=
    hwrong j i o 2
  have h11 : C j i o 1 1 = C j i o 0 0 := by
    simp only [h10, h01, add_zero, zero_add] at hX
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hX).resolve_right (by norm_num))).symm
  fin_cases r <;> fin_cases s <;> simp [h10, h01, h11]

private def ket0 : Fin 2 → ℂ := ![1, 0]
private def ket1 : Fin 2 → ℂ := ![0, 1]
private def minusProbe : Fin 2 → ℂ :=
  ![(Real.sqrt (1 / 2 : ℝ) : ℂ), -(Real.sqrt (1 / 2 : ℝ) : ℂ)]

private theorem amp0 (C : QubitMatrix) :
    star ket1 ⬝ᵥ (C *ᵥ ket0) = C 1 0 := by
  simp [ket0, ket1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private theorem amp1 (C : QubitMatrix) :
    star ket0 ⬝ᵥ (C *ᵥ ket1) = C 0 1 := by
  simp [ket0, ket1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private theorem ampX (C : QubitMatrix) :
    star minusProbe ⬝ᵥ (C *ᵥ plusProbe) =
      (C 0 0 + C 0 1 - (C 1 0 + C 1 1)) / 2 := by
  let t := Real.sqrt (1 / 2 : ℝ)
  have ht : t * t = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have htC : (t : ℂ) * t = 1 / 2 := by
    rw [← Complex.ofReal_mul, ht, Complex.ofReal_div]
    norm_num
  simp only [minusProbe, plusProbe, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_neg, Complex.conj_ofReal]
  change (t : ℂ) * (C 0 0 * t + C 0 1 * t) + -((t : ℂ)) * (C 1 0 * t + C 1 1 * t) = _
  calc
    _ = (C 0 0 + C 0 1 - (C 1 0 + C 1 1)) * ((t : ℂ) * t) := by ring
    _ = _ := by rw [htC]; ring

/-- Sum of the three joint selected/wrong readouts in the aligned output frame. -/
def threeWrongSignWeights
    {a b κ : Type*} [Fintype a] [Fintype b] [Fintype κ] [DecidableEq a] [DecidableEq b]
    (K : κ → Matrix (b × Fin 2) (a × Fin 2) ℂ) (σ : Matrix a a ℂ) : ℝ :=
  let readout (v w : Fin 2 → ℂ) :=
    (Matrix.trace (((1 : Matrix b b ℂ) ⊗ₖ projector w) *
      MatrixMap.of_kraus K K (σ ⊗ₖ projector v))).re
  readout ket0 ket1 + readout ket1 ket0 + readout plusProbe minusProbe

/-- The three trace readouts supply precisely the weighted sum of the qubit block losses. -/
private theorem threeWrongSignWeights_eq_weighted_probeLoss
    {a b κ : Type*} [Fintype a] [Fintype b] [Fintype κ] [DecidableEq a] [DecidableEq b]
    (K : κ → Matrix (b × Fin 2) (a × Fin 2) ℂ) {σ : Matrix a a ℂ} (hσ : σ.PosDef) :
    threeWrongSignWeights K σ =
      ∑ j, ∑ i, ∑ o, hσ.isHermitian.eigenvalues i * probeLoss
        (block (K j * ((hσ.isHermitian.eigenvectorUnitary : Matrix a a ℂ) ⊗ₖ
          (1 : QubitMatrix))) i o) plusProbe := by
  simp only [threeWrongSignWeights, trace_wrong_sign_eq_sum_of_posDef K hσ,
    amp0, amp1, ampX, probeLoss_eq_sum_wrong, ← Finset.sum_add_distrib, ← mul_add]
  simp [Fin.sum_univ_succ, wrong, add_assoc]

/-- Full support and zero observable loss force spectator-only Kraus operators. -/
private theorem kraus_kronecker_of_zero_wrong_sign
    {a b κ : Type*} [Fintype a] [Fintype b] [Fintype κ] [DecidableEq a] [DecidableEq b]
    (K : κ → Matrix (b × Fin 2) (a × Fin 2) ℂ) {σ : Matrix a a ℂ} (hσ : σ.PosDef)
    (hzero : threeWrongSignWeights K σ = 0) :
    ∃ A : κ → Matrix b a ℂ, ∀ j, K j = A j ⊗ₖ (1 : QubitMatrix) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let V := (U : Matrix a a ℂ) ⊗ₖ (1 : QubitMatrix)
  rw [threeWrongSignWeights_eq_weighted_probeLoss K hσ] at hzero
  obtain ⟨A, hA⟩ := kraus_kronecker_of_full_support_zero_loss
    (fun j => K j * V) hσ.isHermitian.eigenvalues hσ.eigenvalues_pos hzero
  have hU : (U : Matrix a a ℂ) * (U : Matrix a a ℂ).conjTranspose = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have hV : V * V.conjTranspose = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.mul_one, Matrix.one_kronecker_one]
  refine ⟨fun j => A j * (U : Matrix a a ℂ).conjTranspose, fun j => ?_⟩
  calc
    K j = (K j * V) * V.conjTranspose := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = (A j * (U : Matrix a a ℂ).conjTranspose) ⊗ₖ (1 : QubitMatrix) := by
      rw [hA j]
      dsimp only [V]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]


section Tensor
variable {a b r κ : Type*} [Fintype a] [DecidableEq a] [Fintype b]
  [Fintype r] [DecidableEq r] [Fintype κ]

omit [DecidableEq a] [Fintype b] in
private theorem of_kraus_kron_one_apply_kronecker
    (A : κ → Matrix b a ℂ) (X : Matrix a a ℂ) (Y : Matrix r r ℂ) :
    MatrixMap.of_kraus (fun j => A j ⊗ₖ (1 : Matrix r r ℂ))
      (fun j => A j ⊗ₖ (1 : Matrix r r ℂ)) (X ⊗ₖ Y) =
        MatrixMap.of_kraus A A X ⊗ₖ Y := by
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact (map_sum ((Matrix.kroneckerBilinear (R := ℂ)).flip Y) _ _).symm

private theorem kron_id_apply_single
    (f : MatrixMap a b ℂ) (i j : a) (s t : r) :
    MatrixMap.kron f (LinearMap.id : MatrixMap r r ℂ)
      (Matrix.single (i, s) (j, t) 1) =
        f (Matrix.single i j 1) ⊗ₖ Matrix.single s t 1 := by
  ext ⟨o, u⟩ ⟨p, v⟩
  rw [MatrixMap.kron_def, Matrix.kronecker_apply]
  simp [Matrix.single, Prod.mk.injEq, ite_and, mul_ite]

private theorem of_kraus_kron_one_eq_kron_id (A : κ → Matrix b a ℂ) :
    MatrixMap.of_kraus (fun j => A j ⊗ₖ (1 : Matrix r r ℂ))
      (fun j => A j ⊗ₖ (1 : Matrix r r ℂ)) =
      MatrixMap.kron (MatrixMap.of_kraus A A) (LinearMap.id : MatrixMap r r ℂ) := by
  apply (Matrix.stdBasis ℂ (a × r) (a × r)).ext
  rintro ⟨⟨i, s⟩, ⟨j, t⟩⟩
  rw [Matrix.stdBasis_eq_single, kron_id_apply_single]
  rw [← show Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single s t 1 =
      Matrix.single (i, s) (j, t) 1 by simp [Matrix.single_kronecker_single]]
  exact of_kraus_kron_one_apply_kronecker A _ _

end Tensor

/-- In a fixed aligned Kraus branch, zero selected wrong-sign weight on a
full-support spectator preparation forces identity transport on the qubit. -/
theorem reference_factorization_of_zero_wrong_sign
    {a b κ : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype κ]
    (K : κ → Matrix (b × Fin 2) (a × Fin 2) ℂ) {σ : Matrix a a ℂ} (hσ : σ.PosDef)
    (hzero : threeWrongSignWeights K σ = 0) :
    ∃ A : κ → Matrix b a ℂ,
      MatrixMap.of_kraus K K =
        MatrixMap.kron (MatrixMap.of_kraus A A) (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ) ∧
      (MatrixMap.of_kraus A A).IsCompletelyPositive ∧
      ((∀ Z, Z.PosSemidef → (MatrixMap.of_kraus K K Z).trace.re ≤ Z.trace.re) →
        ∀ X, X.PosSemidef → (MatrixMap.of_kraus A A X).trace.re ≤ X.trace.re) := by
  obtain ⟨A, hA⟩ := kraus_kronecker_of_zero_wrong_sign K hσ hzero
  have hK : K = fun j => A j ⊗ₖ (1 : QubitMatrix) := funext hA
  refine ⟨A, ?_, MatrixMap.of_kraus_isCompletelyPositive A, ?_⟩
  · rw [hK]
    exact of_kraus_kron_one_eq_kron_id A
  · intro htrace X hX
    have h := htrace (X ⊗ₖ (1 : QubitMatrix)) (hX.kronecker Matrix.PosSemidef.one)
    rw [hK, of_kraus_kron_one_apply_kronecker, Matrix.trace_kronecker,
      Matrix.trace_kronecker, Matrix.trace_one] at h
    norm_num [Complex.mul_re] at h
    linarith

end D5.S3.Quantum.QuantumChannels.ReferenceFullSupport
