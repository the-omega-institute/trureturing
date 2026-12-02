/- GID: D5/S3/Quantum/ProcessReconstruction/CoherentDelayOrderObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/ProcessReconstruction/CoherentDelayOrderObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A stationary two-qubit delay separates product and coherent test orders. -/

import D5.S3.Resource.CompositeConeProperness
import D5.S3.Weil.ZetaLinear.RankTrace

/-!
# A two-qubit swap delay with a coherent order obstruction

Finite-dimensional witness for the failure class in Conjecture IX.1 of
arXiv:2611.23809v3. The first memory qubit is exposed at each slot, then the
two memory qubits are exchanged.

The process-level bridge uses the same swap step in every window with `rho`
at the initial seam. A selected measure-and-prepare outcome on each of two
consecutive slots replaces both original registers. Even with a history
reference, the outgoing memory is the tensor product of the two prescribed
preparations, with the unnormalized reference carrying the history. An informationally
complete measure-and-prepare menu gives the causal-break interpretation.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker BigOperators MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Resource.CompositeConeProperness (swapMatrix antisymmetricVector hswap_trace)

namespace D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction

noncomputable section

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev PairIndex := Fin 2 × Fin 2
abbrev TwoQubit := Matrix PairIndex PairIndex ℂ

private def halfOuter {n : Type} (v : n → ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℝ) • vecMulVec v (star v)

private theorem halfOuter_psd {n : Type} [Finite n] (v : n → ℂ) : (halfOuter v).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private theorem halfOuter_sq {n : Type} [Fintype n] (v : n → ℂ)
    (hv : star v ⬝ᵥ v = 2) : halfOuter v * halfOuter v = halfOuter v := by
  have hscale : vecMulVec v ((2 : ℂ) • star v) =
      (2 : ℝ) • vecMulVec v (star v) := by
    apply Matrix.ext
    intro i j
    simp [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] <;>
      ring
  simp only [halfOuter, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul_vecMulVec, hv, hscale, smul_smul]
  exact congrArg (fun c : ℝ => c • vecMulVec v (star v)) (by norm_num)

private theorem halfOuter_trace {n : Type} [Fintype n] (v : n → ℂ)
    (hv : star v ⬝ᵥ v = 2) : trace (halfOuter v) = 1 := by
  rw [halfOuter, trace_smul, trace_vecMulVec, dotProduct_comm v (star v), hv]
  norm_num [Complex.real_smul]

private theorem complement_psd {n : Type} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) :
    (1 - P).PosSemidef := by
  have hc : (1 - P)ᴴ = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, show Pᴴ = P from hP]
  have hs : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have h := posSemidef_conjTranspose_mul_self (1 - P)
  rwa [hc, hs] at h

private def symmetricBellVector : PairIndex → ℂ :=
  fun p => if p.1 = p.2 then 0 else 1

/-- The projector on the singlet line spanned by `|01⟩ - |10⟩`. -/
def Pminus : TwoQubit := halfOuter antisymmetricVector

/-- The projector on the symmetric Bell line spanned by `|01⟩ + |10⟩`. -/
def Pplus : TwoQubit := halfOuter symmetricBellVector

/-- The memory state at a stationary seam. -/
def rho : TwoQubit := (1 / 3 : ℝ) • (1 - Pminus)

/-- The memory state obtained from the deterministic local Pauli Z history. -/
def sigma : TwoQubit := (1 / 3 : ℝ) • (1 - Pplus)

/-- The real Born pairing of the seam state with an effect. -/
def readout (X E : TwoQubit) : ℝ := (trace (X * E)).re

private theorem singlet_norm_sq : star antisymmetricVector ⬝ᵥ antisymmetricVector = (2 : ℂ) := by
  norm_num [antisymmetricVector, Pi.star_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem bellPlus_norm_sq :
    star symmetricBellVector ⬝ᵥ symmetricBellVector = (2 : ℂ) := by
  norm_num [symmetricBellVector, Pi.star_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem Pminus_eq_half_id_sub_swap : Pminus = (1 / 2 : ℝ) • (1 - swapMatrix) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Pminus, halfOuter, antisymmetricVector, swapMatrix, vecMulVec_apply,
      Pi.star_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]

private theorem stationary_density : rho.PosSemidef ∧ trace rho = 1 := by
  refine ⟨(complement_psd (halfOuter_psd antisymmetricVector).isHermitian
    (halfOuter_sq antisymmetricVector singlet_norm_sq)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 3), ?_⟩
  rw [rho, trace_smul, trace_sub, show trace Pminus = 1 from halfOuter_trace _ singlet_norm_sq]
  norm_num [Matrix.trace_one, Fintype.card_prod, Complex.real_smul]

private theorem reachable_density : sigma.PosSemidef ∧ trace sigma = 1 := by
  refine ⟨(complement_psd (halfOuter_psd symmetricBellVector).isHermitian
    (halfOuter_sq symmetricBellVector bellPlus_norm_sq)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 3), ?_⟩
  rw [sigma, trace_smul, trace_sub, show trace Pplus = 1 from halfOuter_trace _ bellPlus_norm_sq]
  norm_num [Matrix.trace_one, Fintype.card_prod, Complex.real_smul]

private theorem readout_complement (P E : TwoQubit) :
    readout ((1 / 3 : ℝ) • (1 - P)) E = (E.trace.re - readout P E) / 3 := by
  simp only [readout, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, trace_smul,
    trace_sub, Complex.smul_re, smul_eq_mul, Complex.sub_re]
  ring

private theorem singlet_product_readout (F G : Qubit) :
    readout Pminus (F ⊗ₖ G) =
      ((trace (F ⊗ₖ G)).re - (trace (F * G)).re) / 2 := by
  simp only [readout, Pminus_eq_half_id_sub_swap, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.one_mul, trace_smul, trace_sub, hswap_trace, Complex.smul_re, smul_eq_mul, Complex.sub_re]
  ring

/-- The homogeneous product-test order bound also covers zero-probability tests. -/
private theorem product_readout_domination (F G : Qubit) (hF : F.PosSemidef) (hG : G.PosSemidef) :
    readout sigma (F ⊗ₖ G) ≤ 2 * readout rho (F ⊗ₖ G) := by
  have hlocal : 0 ≤ (trace (F * G)).re := RHLinalg.trace_mul_nonneg_of_posSemidef hF hG
  have hbell : 0 ≤ readout Pplus (F ⊗ₖ G) :=
    RHLinalg.trace_mul_nonneg_of_posSemidef (halfOuter_psd symmetricBellVector) (hF.kronecker hG)
  simp only [rho, sigma, readout_complement, singlet_product_readout]
  linarith

/-- The rank-one effect of the local state `|+⟩`. -/
def xPlus : Qubit := halfOuter (![1, 1] : Fin 2 → ℂ)

/-- The rank-one effect of the local state `|−⟩`. -/
def xMinus : Qubit := halfOuter (![1, -1] : Fin 2 → ℂ)

/-- The two explicit local effects attain the product bound with positive denominator. -/
private theorem product_readout_attains_two :
    xPlus.PosSemidef ∧ (1 - xPlus).PosSemidef ∧
      xMinus.PosSemidef ∧ (1 - xMinus).PosSemidef ∧
      readout rho (xPlus ⊗ₖ xMinus) = 1 / 6 ∧ readout sigma (xPlus ⊗ₖ xMinus) = 1 / 3 := by
  have hplusNorm : star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ (![1, 1] : Fin 2 → ℂ) = 2 := by
    norm_num [Pi.star_apply, dotProduct, Fin.sum_univ_two]
  have hminusNorm : star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ (![1, -1] : Fin 2 → ℂ) = 2 := by
    norm_num [Pi.star_apply, dotProduct, Fin.sum_univ_two]
  have hplus : trace xPlus = 1 := halfOuter_trace _ hplusNorm
  have hminus : trace xMinus = 1 := halfOuter_trace _ hminusNorm
  have hplusPSD : xPlus.PosSemidef := halfOuter_psd ![1, 1]
  have hminusPSD : xMinus.PosSemidef := halfOuter_psd ![1, -1]
  have hX : trace (xPlus ⊗ₖ xMinus) = 1 := by rw [trace_kronecker, hplus, hminus, mul_one]
  have hOrth : xPlus * xMinus = 0 := by
    unfold xPlus xMinus halfOuter
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec]
    have h : star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ (![1, -1] : Fin 2 → ℂ) = 0 := by
      norm_num [Pi.star_apply, dotProduct, Fin.sum_univ_two]
    simp [h]
  have hxPlus : xPlus = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
    apply Matrix.ext
    intro i j
    simp only [xPlus, halfOuter, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Complex.real_smul]
  have hxMinus : xMinus = !![1 / 2, -1 / 2; -1 / 2, 1 / 2] := by
    apply Matrix.ext
    intro i j
    simp only [xMinus, halfOuter, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Complex.real_smul]
  have hBellTrace : trace (Pplus * (xPlus ⊗ₖ xMinus)) = 0 := by
    rw [hxPlus, hxMinus]
    norm_num [trace, diag, Pplus, halfOuter, symmetricBellVector, Matrix.mul_apply,
      Matrix.smul_apply, vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul, Complex.ofReal_div]
  have hBell : readout Pplus (xPlus ⊗ₖ xMinus) = 0 := by
    simp only [readout, hBellTrace, Complex.zero_re]
  refine ⟨hplusPSD, complement_psd hplusPSD.isHermitian (halfOuter_sq _ hplusNorm),
    hminusPSD, complement_psd hminusPSD.isHermitian (halfOuter_sq _ hminusNorm), ?_, ?_⟩
  · rw [rho, readout_complement, singlet_product_readout, hX, hOrth, trace_zero]
    norm_num
  · rw [sigma, readout_complement, hX, hBell]
    norm_num

/-- Conjugation by exchange, applied after each local intervention. -/
def swapStep (X : TwoQubit) : TwoQubit := swapMatrix * X * swapMatrix

private theorem swapStep_eq_submatrix (X : TwoQubit) : swapStep X = X.submatrix Prod.swap Prod.swap := by
  have hLeft : swapMatrix = (1 : TwoQubit).submatrix Prod.swap id := by
    apply Matrix.ext
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp [swapMatrix, Matrix.submatrix_apply, Matrix.one_apply, Prod.mk.injEq, and_comm, eq_comm]
  have hRight : swapMatrix = (1 : TwoQubit).submatrix id Prod.swap := by
    exact Matrix.ext (fun _ _ => rfl)
  have mulLeft : swapMatrix * X = X.submatrix Prod.swap id := by
    rw [hLeft]
    exact Matrix.one_submatrix_mul Prod.swap (Equiv.refl PairIndex) X
  have mulRight (Y : TwoQubit) : Y * swapMatrix = Y.submatrix id Prod.swap := by
    rw [hRight]
    exact Matrix.mul_submatrix_one (Equiv.refl PairIndex) Prod.swap Y
  simp only [swapStep, mulRight, mulLeft] <;> rfl

private theorem rho_swap_invariant : swapStep rho = rho := by
  rw [swapStep_eq_submatrix]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [rho, Pminus, halfOuter, antisymmetricVector, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply]

private theorem sigma_swap_invariant : swapStep sigma = sigma := by
  rw [swapStep_eq_submatrix]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [sigma, Pplus, halfOuter, symmetricBellVector, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply]

/-- The local history operation, expressed on the exposed qubit. -/
def pauliZ : Qubit := diagonal (![1, -1] : Fin 2 → ℂ)

private theorem pauliZ_adjoint : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliZ, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

private theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliZ, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]

local notation "Z₁" => (pauliZ ⊗ₖ (1 : Qubit))

private theorem pauliZ_exchanges_bell_projectors : Z₁ * Pminus * Z₁ᴴ = Pplus := by
  have hdiag : Z₁ = diagonal (fun p : PairIndex => (![1, -1] : Fin 2 → ℂ) p.1) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [pauliZ, Matrix.diagonal_apply, Matrix.one_apply, Matrix.kroneckerMap_apply]
  rw [conjTranspose_kronecker, pauliZ_adjoint, conjTranspose_one, hdiag]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_diagonal, Matrix.diagonal_mul, Pminus, Pplus, halfOuter,
      antisymmetricVector, symmetricBellVector, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, Complex.real_smul]

/-- One deterministic Pauli Z intervention, followed by the delay swap, reaches `sigma`. -/
private theorem pauliZ_history_reaches_sigma : swapStep (Z₁ * rho * Z₁ᴴ) = sigma := by
  have hZZ : Z₁ * Z₁ᴴ = 1 := by
    rw [conjTranspose_kronecker, pauliZ_adjoint, conjTranspose_one, ← mul_kronecker_mul,
      pauliZ_sq, Matrix.mul_one, one_kronecker_one]
  have hreach : Z₁ * rho * Z₁ᴴ = sigma := by
    rw [rho, sigma]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hZZ, pauliZ_exchanges_bell_projectors]
  rw [hreach, sigma_swap_invariant]

private theorem swapStep_mul (X Y : TwoQubit) : swapStep (X * Y) = swapStep X * swapStep Y := by
  simp only [swapStep_eq_submatrix]
  exact Matrix.submatrix_mul X Y Prod.swap Prod.swap Prod.swap
    (Equiv.prodComm (Fin 2) (Fin 2)).bijective

private theorem swapStep_adjoint (X : TwoQubit) : swapStep Xᴴ = (swapStep X)ᴴ := by
  simp only [swapStep_eq_submatrix, Matrix.conjTranspose_submatrix]

private theorem swapStep_twice (X : TwoQubit) : swapStep (swapStep X) = X := by
  simpa only [swapStep_eq_submatrix] using
    (show (X.submatrix Prod.swap Prod.swap).submatrix Prod.swap Prod.swap = X from
      Matrix.ext (by
        rintro ⟨a, b⟩ ⟨c, d⟩
        rfl))

private theorem swapStep_kronecker (A B : Qubit) : swapStep (A ⊗ₖ B) = B ⊗ₖ A := by
  rw [swapStep_eq_submatrix]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]

private theorem two_swap_steps_single_kraus (X : TwoQubit) (A B : Qubit) :
    swapStep ((B ⊗ₖ (1 : Qubit)) *
      swapStep ((A ⊗ₖ (1 : Qubit)) * X * (A ⊗ₖ (1 : Qubit))ᴴ) *
      (B ⊗ₖ (1 : Qubit))ᴴ) = (A ⊗ₖ B) * X * (A ⊗ₖ B)ᴴ := by
  have hAB : ((1 : Qubit) ⊗ₖ B) * (A ⊗ₖ (1 : Qubit)) = A ⊗ₖ B := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = (((1 : Qubit) ⊗ₖ B) * ((A ⊗ₖ (1 : Qubit)) * X *
        (A ⊗ₖ (1 : Qubit))ᴴ)) * ((1 : Qubit) ⊗ₖ B)ᴴ := by
      rw [swapStep_mul, swapStep_mul, swapStep_kronecker, swapStep_twice,
        swapStep_adjoint, swapStep_kronecker]
    _ = _ := by
      rw [← hAB, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- A selected local CP operation given by its Kraus family, followed by exchange. -/
def delayStep {ι : Type*} [Fintype ι] (K : ι → Qubit) (X : TwoQubit) : TwoQubit :=
  ∑ i, swapStep ((K i ⊗ₖ (1 : Qubit)) * X * (K i ⊗ₖ (1 : Qubit))ᴴ)

private theorem swapStep_sum {ι : Type*} [Fintype ι] (Y : ι → TwoQubit) :
    swapStep (∑ i, Y i) = ∑ i, swapStep (Y i) := by
  simp [swapStep, Matrix.mul_sum, Matrix.sum_mul]

private theorem trace_kraus_pair (X : TwoQubit) (A B : Qubit) :
    trace ((A ⊗ₖ B) * X * (A ⊗ₖ B)ᴴ) =
      trace (X * ((Aᴴ * A) ⊗ₖ (Bᴴ * B))) := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) X,
    conjTranspose_kronecker, ← mul_kronecker_mul]

/-- The two-slot trace for arbitrary finite Kraus families factors through their local effects. -/
private theorem two_delay_steps_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Qubit) (B : κ → Qubit) (X : TwoQubit) :
    trace (delayStep B (delayStep A X)) =
      trace (X * ((∑ i, (A i)ᴴ * A i) ⊗ₖ (∑ j, (B j)ᴴ * B j))) := by
  have heffects :
      ((∑ i, (A i)ᴴ * A i) ⊗ₖ (∑ j, (B j)ᴴ * B j)) =
        ∑ j, ∑ i, (((A i)ᴴ * A i) ⊗ₖ ((B j)ᴴ * B j)) := by
    apply Matrix.ext
    intro p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply]
    rw [Finset.mul_sum]
    simp only [Finset.sum_mul]
  rw [heffects]
  simp only [delayStep, Matrix.mul_sum, Matrix.sum_mul, swapStep_sum, trace_sum,
    two_swap_steps_single_kraus, trace_kraus_pair]

/-- Pull a product effect back through one selected local CP delay step. -/
private theorem delayStep_product_trace {ι : Type*} [Fintype ι]
    (K : ι → Qubit) (X : TwoQubit) (F G : Qubit) :
    trace (delayStep K X * (F ⊗ₖ G)) =
      trace (X * ((∑ i, (K i)ᴴ * G * K i) ⊗ₖ F)) := by
  have htrace (Y : TwoQubit) : trace (swapStep Y) = trace Y := by
    simp only [swapStep_eq_submatrix, Matrix.trace, Matrix.diag_apply,
      Matrix.submatrix_apply, Fintype.sum_prod_type, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
  have hsingle (A : Qubit) :
      trace (swapStep ((A ⊗ₖ (1 : Qubit)) * X * (A ⊗ₖ (1 : Qubit))ᴴ) *
        (F ⊗ₖ G)) = trace (X * ((Aᴴ * G * A) ⊗ₖ F)) := by
    let L : TwoQubit := A ⊗ₖ (1 : Qubit)
    change trace (swapStep (L * X * Lᴴ) * (F ⊗ₖ G)) = _
    calc
      _ = trace (swapStep ((L * X * Lᴴ) * (G ⊗ₖ F))) := by
        rw [swapStep_mul (L * X * Lᴴ) (G ⊗ₖ F), swapStep_kronecker]
      _ = trace ((L * X * Lᴴ) * (G ⊗ₖ F)) := htrace _
      _ = trace (X * (Lᴴ * (G ⊗ₖ F) * L)) := by
        rw [Matrix.mul_assoc (L * X) Lᴴ (G ⊗ₖ F),
          Matrix.trace_mul_cycle L X (Lᴴ * (G ⊗ₖ F)),
          Matrix.trace_mul_comm (Lᴴ * (G ⊗ₖ F) * L) X]
      _ = _ := by
        dsimp only [L]
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have heffects :
      ((∑ i, (K i)ᴴ * G * K i) ⊗ₖ F) =
        ∑ i, (((K i)ᴴ * G * K i) ⊗ₖ F) := by
    apply Matrix.ext
    intro p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [heffects]
  simp only [delayStep, Matrix.sum_mul, Matrix.mul_sum, trace_sum, hsingle]

/-- Apply a finite word of selected local Kraus families in chronological order,
retaining its unnormalized output. -/
def delayWordOutput : List (Σ n : ℕ, Fin n → Qubit) → TwoQubit → TwoQubit
  | [], X => X
  | K :: w, X => delayWordOutput w (delayStep K.2 X)

/-- Each separate intervention word has a positive product effect at the seam.
The same two local effects work for every seam matrix. -/
private theorem delayWord_trace_product (w : List (Σ n : ℕ, Fin n → Qubit)) :
    ∃ F G : Qubit, F.PosSemidef ∧ G.PosSemidef ∧
      ∀ X : TwoQubit, trace (delayWordOutput w X) = trace (X * (F ⊗ₖ G)) := by
  induction w with
  | nil =>
    refine ⟨1, 1, Matrix.PosSemidef.one, Matrix.PosSemidef.one, ?_⟩
    intro X
    simp only [delayWordOutput, one_kronecker_one, Matrix.mul_one]
  | cons K w ih =>
    obtain ⟨F, G, hF, hG, htrace⟩ := ih
    refine ⟨(∑ i, (K.2 i)ᴴ * G * K.2 i), F, ?_, hF, ?_⟩
    · exact Matrix.posSemidef_sum Finset.univ
        (fun i _ => hG.conjTranspose_mul_mul_same (K.2 i))
    · intro X
      change trace (delayWordOutput w (delayStep K.2 X)) = _
      rw [htrace]
      exact delayStep_product_trace K.2 X F G

/-- The homogeneous domination bound for all finite separate intervention words. -/
private theorem delayWord_domination (w : List (Σ n : ℕ, Fin n → Qubit)) :
    (trace (delayWordOutput w sigma)).re ≤
      2 * (trace (delayWordOutput w rho)).re := by
  obtain ⟨F, G, hF, hG, htrace⟩ := delayWord_trace_product w
  rw [htrace sigma, htrace rho]
  exact product_readout_domination F G hF hG

/-- A two-slot word of single-Kraus projective outcomes attains the bound. -/
private theorem delayWord_attains_two :
    ∃ w : List (Σ n : ℕ, Fin n → Qubit),
      (trace (delayWordOutput w rho)).re = 1 / 6 ∧
      (trace (delayWordOutput w sigma)).re = 1 / 3 := by
  obtain ⟨hplusPSD, _, hminusPSD, _, hρ, hσ⟩ := product_readout_attains_two
  have hplus : xPlusᴴ * xPlus = xPlus := by
    rw [show xPlusᴴ = xPlus from hplusPSD.isHermitian]
    exact halfOuter_sq (![1, 1] : Fin 2 → ℂ)
      (by norm_num [Pi.star_apply, dotProduct, Fin.sum_univ_two])
  have hminus : xMinusᴴ * xMinus = xMinus := by
    rw [show xMinusᴴ = xMinus from hminusPSD.isHermitian]
    exact halfOuter_sq (![1, -1] : Fin 2 → ℂ)
      (by norm_num [Pi.star_apply, dotProduct, Fin.sum_univ_two])
  let w : List (Σ n : ℕ, Fin n → Qubit) :=
    [⟨1, fun _ => xPlus⟩, ⟨1, fun _ => xMinus⟩]
  have htrace (X : TwoQubit) :
      trace (delayWordOutput w X) = trace (X * (xPlus ⊗ₖ xMinus)) := by
    change trace (delayStep (fun _ : Fin 1 => xMinus)
      (delayStep (fun _ : Fin 1 => xPlus) X)) = _
    rw [two_delay_steps_trace]
    simp only [Fin.sum_univ_one, hplus, hminus]
  refine ⟨w, ?_, ?_⟩
  · rw [htrace]
    exact hρ
  · rw [htrace]
    exact hσ

/-- The stationary future bounds every Hermitian seam on all separate words. -/
private theorem delayWord_order_unit (X : TwoQubit) (hX : X.IsHermitian) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w : List (Σ n : ℕ, Fin n → Qubit),
      |(trace (delayWordOutput w X)).re| ≤ c * (trace (delayWordOutput w rho)).re := by
  let r : ℝ := ‖X‖
  have hr : 0 ≤ r := norm_nonneg X
  have hupper : (r • (1 : TwoQubit) - X).PosSemidef := by
    have h := Matrix.le_iff.mp (IsSelfAdjoint.le_algebraMap_norm_self X hX.isSelfAdjoint)
    simpa only [r, Algebra.algebraMap_eq_smul_one] using h
  have hlower : (r • (1 : TwoQubit) + X).PosSemidef := by
    have h := Matrix.le_iff.mp (IsSelfAdjoint.neg_algebraMap_norm_le_self X hX.isSelfAdjoint)
    simpa only [r, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add, add_comm] using h
  refine ⟨6 * r, by positivity, ?_⟩
  intro w
  obtain ⟨F, G, hF, hG, htrace⟩ := delayWord_trace_product w
  rw [htrace X, htrace rho]
  let E : TwoQubit := F ⊗ₖ G
  change |readout X E| ≤ 6 * r * readout rho E
  have hE : E.PosSemidef := hF.kronecker hG
  have hu : 0 ≤ (trace ((r • (1 : TwoQubit) - X) * E)).re :=
    RHLinalg.trace_mul_nonneg_of_posSemidef hupper hE
  have hl : 0 ≤ (trace ((r • (1 : TwoQubit) + X) * E)).re :=
    RHLinalg.trace_mul_nonneg_of_posSemidef hlower hE
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub,
    trace_add, trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul] at hu hl
  have hρ : E.trace.re ≤ 6 * readout rho E := by
    change (trace (F ⊗ₖ G)).re ≤ 6 * readout rho (F ⊗ₖ G)
    have hFG : 0 ≤ (trace (F * G)).re :=
      RHLinalg.trace_mul_nonneg_of_posSemidef hF hG
    simp only [rho, readout_complement, singlet_product_readout]
    linarith only [hFG]
  have hcap : r * E.trace.re ≤ 6 * r * readout rho E := by
    nlinarith only [mul_le_mul_of_nonneg_left hρ hr]
  unfold readout at hcap ⊢
  exact abs_le.mpr ⟨by linarith only [hl, hcap], by linarith only [hu, hcap]⟩

private theorem singlet_bell_orthogonal : Pplus * Pminus = 0 := by
  unfold Pplus Pminus halfOuter
  rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec]
  have h : star symmetricBellVector ⬝ᵥ antisymmetricVector = 0 := by
    norm_num [Pi.star_apply, symmetricBellVector, antisymmetricVector, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [h]

/-- The coherent binary effect and the two exact singlet probabilities. -/
private theorem singlet_binary_readout :
    Pminus.PosSemidef ∧ (1 - Pminus).PosSemidef ∧ Pminus + (1 - Pminus) = 1 ∧
      readout rho Pminus = 0 ∧ readout sigma Pminus = 1 / 3 := by
  have hP : Pminus.PosSemidef := halfOuter_psd antisymmetricVector
  have hPP : Pminus * Pminus = Pminus := halfOuter_sq _ singlet_norm_sq
  have htrace : trace Pminus = 1 := halfOuter_trace _ singlet_norm_sq
  refine ⟨hP, complement_psd hP.isHermitian hPP, by abel, ?_, ?_⟩
  · rw [rho, readout_complement]
    simp [readout, hPP]
  · rw [sigma, readout_complement]
    simp [readout, singlet_bell_orthogonal, htrace]

/-- One selected measure-and-prepare outcome and exchange, extended by an arbitrary reference.
The local effect contracts the old exposed input while the preparation occupies the other port
at the next seam. -/
private def breakDelay {R : Type*} (F τ : Qubit)
    (X : Matrix (PairIndex × R) (PairIndex × R) ℂ) :
    Matrix (PairIndex × R) (PairIndex × R) ℂ :=
  fun p q => τ p.1.2 q.1.2 * ∑ i : Fin 2, ∑ j : Fin 2,
    F j i * X ((i, p.1.1), p.2) ((j, q.1.1), q.2)

/-- The unnormalized history reference after the two causal-break outcomes. -/
private def breakHistoryWeight {R : Type*} (F G : Qubit)
    (X : Matrix (PairIndex × R) (PairIndex × R) ℂ) : Matrix R R ℂ :=
  fun r s => ∑ k : Fin 2, ∑ l : Fin 2, G l k * ∑ i : Fin 2, ∑ j : Fin 2,
    F j i * X ((i, k), r) ((j, l), s)

/- The prepared factors are independent of every joint input carrying a history reference.
This is the operator factorization for two specified break outcomes. -/
private theorem two_breaks_factorize {R : Type*} (F G τ η : Qubit)
    (X : Matrix (PairIndex × R) (PairIndex × R) ℂ) :
    breakDelay G η (breakDelay F τ X) = (τ ⊗ₖ η) ⊗ₖ breakHistoryWeight F G X := by
  ext p q
  rcases p with ⟨⟨a, b⟩, r⟩
  rcases q with ⟨⟨c, d⟩, s⟩
  simp only [breakDelay, breakHistoryWeight, Matrix.kroneckerMap_apply]
  have h (k l : Fin 2) :
      G l k * (τ a c * ∑ i : Fin 2, ∑ j : Fin 2, F j i * X ((i, k), r) ((j, l), s)) =
        τ a c * (G l k * ∑ i : Fin 2, ∑ j : Fin 2, F j i * X ((i, k), r) ((j, l), s)) := by
    ac_rfl
  simp_rw [h, ← Finset.mul_sum]
  ring

abbrev StoreIndex := PairIndex × Fin 2

private def blankQubit : Qubit := diagonal (![1, 0] : Fin 2 → ℂ)

/--
The tester swaps the first exposed qubit into its blank private register.
The delay then swaps the two system registers. The output order here is
(private register, second incoming qubit, returned blank qubit).
-/
def storeAndDelay (X : TwoQubit) : Matrix StoreIndex StoreIndex ℂ :=
  let store : StoreIndex → StoreIndex := fun p => ((p.2, p.1.2), p.1.1)
  let delay : StoreIndex → StoreIndex := fun p => ((p.1.2, p.1.1), p.2)
  let readOrder : StoreIndex → StoreIndex := fun p => ((p.1.2, p.2), p.1.1)
  let input := X ⊗ₖ blankQubit
  let stored := input.submatrix store store
  let delayed := stored.submatrix delay delay
  delayed.submatrix readOrder readOrder

/-- The joint effect is applied at the second slot, after storing the first input. -/
def coherentReadout (X E : TwoQubit) : ℝ :=
  (trace (storeAndDelay X * (E ⊗ₖ (1 : Qubit)))).re

private theorem coherent_readout_eq_seam_pairing (X E : TwoQubit) :
    coherentReadout X E = readout X E := by
  have hstore : storeAndDelay X = X ⊗ₖ blankQubit := by
    apply Matrix.ext
    rintro ⟨⟨a, b⟩, c⟩ ⟨⟨d, e⟩, f⟩
    rfl
  have hblank : trace blankQubit = 1 := by
    norm_num [blankQubit, trace_diagonal, Fin.sum_univ_two]
  simp only [coherentReadout, readout, hstore, ← mul_kronecker_mul, Matrix.mul_one,
    trace_kronecker, hblank, mul_one]

/-- The causal singlet outcome forbids every finite coherent domination coefficient. -/
private theorem no_coherent_domination (c : ℝ) :
    ¬ (∀ E : TwoQubit, E.PosSemidef → (1 - E).PosSemidef →
      coherentReadout sigma E ≤ c * coherentReadout rho E) := by
  intro h
  obtain ⟨hP, hPc, _, hzero, hthird⟩ := singlet_binary_readout
  have hs := h Pminus hP hPc
  rw [coherent_readout_eq_seam_pairing, coherent_readout_eq_seam_pairing,
    hzero, hthird, mul_zero] at hs
  norm_num at hs

/-- A stationary delay with a reachable history whose product-test domination constant is two,
but whose coherent domination has no finite constant. Two specified causal-break outcomes
factor the outgoing memory from every finite history reference. -/
theorem delay_order_separation :
    (rho.PosSemidef ∧ trace rho = 1 ∧ swapStep rho = rho) ∧
    (sigma.PosSemidef ∧ trace sigma = 1 ∧ swapStep (Z₁ * rho * Z₁ᴴ) = sigma) ∧
    (∀ X : TwoQubit, X.IsHermitian → ∃ c : ℝ, 0 ≤ c ∧
      ∀ w : List (Σ n : ℕ, Fin n → Qubit),
        |(trace (delayWordOutput w X)).re| ≤ c * (trace (delayWordOutput w rho)).re) ∧
    (∀ w : List (Σ n : ℕ, Fin n → Qubit),
      (trace (delayWordOutput w sigma)).re ≤ 2 * (trace (delayWordOutput w rho)).re) ∧
    (∃ w : List (Σ n : ℕ, Fin n → Qubit),
      (trace (delayWordOutput w rho)).re = 1 / 6 ∧
      (trace (delayWordOutput w sigma)).re = 1 / 3) ∧
    (Pminus.PosSemidef ∧ (1 - Pminus).PosSemidef ∧
      coherentReadout rho Pminus = 0 ∧ coherentReadout sigma Pminus = 1 / 3) ∧
    (∀ c : ℝ, ¬ (∀ E : TwoQubit, E.PosSemidef → (1 - E).PosSemidef →
      coherentReadout sigma E ≤ c * coherentReadout rho E)) ∧
    (∀ R : Type, ∀ (F G τ η : Qubit) (X : Matrix (PairIndex × R) (PairIndex × R) ℂ),
      breakDelay G η (breakDelay F τ X) = (τ ⊗ₖ η) ⊗ₖ breakHistoryWeight F G X) := by
  obtain ⟨hρ, hρTrace⟩ := stationary_density
  obtain ⟨hσ, hσTrace⟩ := reachable_density
  obtain ⟨hP, hPc, _, hzero, hthird⟩ := singlet_binary_readout
  refine ⟨⟨hρ, hρTrace, rho_swap_invariant⟩,
    ⟨hσ, hσTrace, pauliZ_history_reaches_sigma⟩, delayWord_order_unit,
    delayWord_domination, delayWord_attains_two,
    ⟨hP, hPc, ?_, ?_⟩, no_coherent_domination,
    fun _ F G τ η X => two_breaks_factorize F G τ η X⟩
  · rw [coherent_readout_eq_seam_pairing, hzero]
  · rw [coherent_readout_eq_seam_pairing, hthird]

end

end D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction
