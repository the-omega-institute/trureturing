/- GID: D5/S3/Quantum/Measurement/WuGibbsSingletCompression
   generality: G
   mirror-B: none(waiver:finite-operator-transfer)
   mirror-E: none(waiver:finite-operator-transfer)
   anchors: []
   utility: none
   digest: A local singlet transfers a scaled Helstrom loss through an isometric reducing block. -/

import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import D5.S3.Quantum.Reduction.IsometricCompression
import D5.S3.Weil.ZetaLinear.RankTrace
import OmegaBuild.Commands

/-!
# Local singlet transfer of Helstrom loss

Real local compression preserves both outcomes of a binary PPT measurement.
An unrestricted effect can be substituted on a reducing block independently of
the effect on its orthogonal complement. For two qubit hypotheses with the same
positive determinant, inserting a normalized singlet on either side gives such
a block. This is the transfer used in Wu Gibbs four-copy PPT, Section 5.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace D5.S3.Quantum.Measurement.WuGibbsSingletCompression

open _root_.Matrix
open scoped BigOperators ComplexOrder Kronecker
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Reduction.IsometricCompression (compress support)

variable {n k A B a b : Type*}
  [Fintype n] [Fintype k] [Fintype A] [Fintype B] [Fintype a] [Fintype b]

/-- The two positive outcomes of a binary measurement. -/
def IsEffect [DecidableEq n] (F : Matrix n n ℂ) : Prop :=
  F.PosSemidef ∧ (1 - F).PosSemidef

/-- Both binary outcomes are positive before and after second-party transpose. -/
def IsPPTEffect [DecidableEq A] [DecidableEq B] (F : Matrix (A × B) (A × B) ℂ) : Prop :=
  IsEffect F ∧ IsEffect (partialTranspose F)

/-- Either party can be transposed in the PPT test. -/
theorem ppt_iff_firstTranspose [DecidableEq A] [DecidableEq B]
    (F : Matrix (A × B) (A × B) ℂ) :
    IsPPTEffect F ↔ IsEffect F ∧ IsEffect (partialTranspose Fᵀ) := by
  change IsEffect F ∧ IsEffect (partialTranspose F) ↔
    IsEffect F ∧ IsEffect (partialTranspose F)ᵀ
  unfold IsEffect
  have h : 1 - (partialTranspose F)ᵀ = (1 - partialTranspose F)ᵀ := by simp
  simp only [h, Matrix.posSemidef_transpose_iff]

/-- The decision payoff of the first outcome. -/
def payoff (D F : Matrix n n ℂ) : ℝ := (F * D).trace.re

private theorem compress_one_sub [DecidableEq n] [DecidableEq k]
    (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1) (F : Matrix n n ℂ) :
    compress J (1 - F) = 1 - compress J F := by
  simp only [compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hJ]

theorem compress_effect [DecidableEq n] [DecidableEq k]
    (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1) {F : Matrix n n ℂ} (hF : IsEffect F) :
    IsEffect (compress J F) := by
  constructor
  · exact hF.1.conjTranspose_mul_mul_same J
  · rw [← compress_one_sub J hJ F]
    exact hF.2.conjTranspose_mul_mul_same J

/-- The second-party frame can pass through the second-party transpose
when its coefficients are real. -/
theorem partialTranspose_compress (U : Matrix A a ℂ) (V : Matrix B b ℂ)
    (hV : ∀ i j, star (V i j) = V i j) (F : Matrix (A × B) (A × B) ℂ) :
    partialTranspose (compress (U ⊗ₖ V) F) =
      compress (U ⊗ₖ V) (partialTranspose F) := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  simp only [partialTranspose, compress, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Matrix.kronecker_apply, star_mul', hV]
  let f (x' : A) (y' : B) (x : A) (y : B) : ℂ :=
    (star (U x i) * V y j' * F (x, y) (x', y')) * (U x' i' * V y' j)
  refine Finset.sum_congr rfl fun x' _ => ?_
  calc
    (∑ y', ∑ x, ∑ y, f x' y' x y) = ∑ x, ∑ y', ∑ y, f x' y' x y := Finset.sum_comm
    _ = ∑ x, ∑ y', ∑ y, f x' y x y' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y', ∑ x, ∑ y, f x' y x y' := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_
      dsimp [f]
      ring

private theorem kronecker_isometry [DecidableEq a] [DecidableEq b]
    (U : Matrix A a ℂ) (V : Matrix B b ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hU, hV, Matrix.one_kronecker_one]

/-- Real party-local isometric compression preserves the entire binary PPT measurement. -/
theorem compress_ppt [DecidableEq A] [DecidableEq B] [DecidableEq a] [DecidableEq b]
    (U : Matrix A a ℂ) (V : Matrix B b ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hreal : ∀ i j, star (V i j) = V i j)
    {F : Matrix (A × B) (A × B) ℂ} (hF : IsPPTEffect F) :
    IsPPTEffect (compress (U ⊗ₖ V) F) := by
  have hJ := kronecker_isometry U V hU hV
  refine ⟨compress_effect _ hJ hF.1, ?_⟩
  rw [partialTranspose_compress U V hreal]
  exact compress_effect _ hJ hF.2

private theorem complement_adjoint [DecidableEq n] (J : Matrix n k ℂ) :
    (1 - support J)ᴴ = 1 - support J := by
  simp [support, Matrix.conjTranspose_mul]

private theorem complement_square [DecidableEq n] [DecidableEq k]
    (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1) :
    (1 - support J) * (1 - support J) = 1 - support J := by
  have hP : support J * support J = support J := by
    calc
      (J * Jᴴ) * (J * Jᴴ) = J * ((Jᴴ * J) * Jᴴ) := by simp only [Matrix.mul_assoc]
      _ = J * Jᴴ := by rw [hJ, Matrix.one_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP, sub_self, sub_zero]

/-- Replace the supported block by G and retain the complementary block of F. -/
def replaceBlock [DecidableEq n] (J : Matrix n k ℂ) (F : Matrix n n ℂ) (G : Matrix k k ℂ) :
    Matrix n n ℂ :=
  J * G * Jᴴ + (1 - support J) * F * (1 - support J)

theorem replaceBlock_effect [DecidableEq n] [DecidableEq k]
    (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1) {F : Matrix n n ℂ} {G : Matrix k k ℂ}
    (hF : IsEffect F) (hG : IsEffect G) :
    IsEffect (replaceBlock J F G) := by
  let Q : Matrix n n ℂ := 1 - support J
  have hQ : Qᴴ = Q := complement_adjoint J
  have hQ2 : Q * Q = Q := complement_square J hJ
  have hrest (X : Matrix n n ℂ) (hX : X.PosSemidef) : (Q * X * Q).PosSemidef := by
    simpa only [hQ] using hX.mul_mul_conjTranspose_same Q
  change (J * G * Jᴴ + Q * F * Q).PosSemidef ∧
    (1 - (J * G * Jᴴ + Q * F * Q)).PosSemidef
  refine ⟨(hG.1.mul_mul_conjTranspose_same J).add (hrest F hF.1), ?_⟩
  have hidentity : support J + Q = 1 := by dsimp [Q]; abel
  have he : J * (1 - G) * Jᴴ + Q * (1 - F) * Q = 1 - (J * G * Jᴴ + Q * F * Q) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hQ2]
    change (support J - J * G * Jᴴ) + (Q - Q * F * Q) =
      1 - (J * G * Jᴴ + Q * F * Q)
    rw [← hidentity]
    abel
  rw [← he]
  exact (hG.2.mul_mul_conjTranspose_same J).add (hrest (1 - F) hF.2)

private theorem trace_lift (J : Matrix n k ℂ) (G : Matrix k k ℂ) (D : Matrix n n ℂ) :
    (J * G * Jᴴ * D).trace = (G * compress J D).trace := by
  calc
    _ = (J * (G * (Jᴴ * D))).trace := by simp only [Matrix.mul_assoc]
    _ = ((G * (Jᴴ * D)) * J).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [compress, Matrix.mul_assoc]

private theorem compress_hermitian (J : Matrix n k ℂ) {D : Matrix n n ℂ}
    (hD : D.IsHermitian) : (compress J D).IsHermitian := by
  change (compress J D)ᴴ = compress J D
  simp only [compress, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hD.eq, Matrix.mul_assoc]

/-- A reducing block can be replaced at exactly its scaled gain in decision payoff. -/
theorem replaceBlock_gain [DecidableEq n] [DecidableEq k]
    (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1)
    (D F : Matrix n n ℂ) (D₀ G : Matrix k k ℂ) (c : ℝ)
    (hD : D.IsHermitian) (hred : D * J = J * compress J D)
    (hblock : compress J D = c • D₀) :
    payoff D (replaceBlock J F G) - payoff D F =
      c * (payoff D₀ G - payoff D₀ (compress J F)) := by
  let Q : Matrix n n ℂ := 1 - support J
  have hJD : Jᴴ * D = compress J D * Jᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD.eq, (compress_hermitian J hD).eq] using congrArg Matrix.conjTranspose hred
  have hDP : D * support J = J * compress J D * Jᴴ := by
    rw [support, ← Matrix.mul_assoc, hred]
  have hPD : support J * D = J * compress J D * Jᴴ := by
    rw [support, Matrix.mul_assoc, hJD, ← Matrix.mul_assoc]
  have hQD : Q * D = D * Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hDP, hPD]
  have hQ2 : Q * Q = Q := complement_square J hJ
  have hQadj : Qᴴ = Q := complement_adjoint J
  have hQDQ : Q * D * Q = D - J * compress J D * Jᴴ := by
    rw [hQD, Matrix.mul_assoc, hQ2]
    simp only [Q, Matrix.mul_sub, Matrix.mul_one, hDP]
  have hQtrace : (Q * F * Q * D).trace = (F * (Q * D * Q)).trace := by
    simpa only [compress, hQadj] using trace_lift Q F D
  have hJtrace : (F * (J * compress J D * Jᴴ)).trace =
      (compress J F * compress J D).trace := by
    rw [Matrix.trace_mul_comm F, trace_lift, Matrix.trace_mul_comm]
  have he : (replaceBlock J F G * D).trace = (F * D).trace +
      ((G - compress J F) * compress J D).trace := by
    change ((J * G * Jᴴ + Q * F * Q) * D).trace = _
    rw [Matrix.add_mul, Matrix.trace_add, trace_lift, hQtrace, hQDQ, Matrix.mul_sub,
      Matrix.trace_sub, hJtrace, Matrix.sub_mul, Matrix.trace_sub]
    ring
  simp only [payoff, he, Complex.add_re, add_sub_cancel_left, hblock,
    Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re, smul_eq_mul]

private def effectPayoffs [DecidableEq n] (D : Matrix n n ℂ) : Set ℝ :=
  {r | ∃ F : Matrix n n ℂ, IsEffect F ∧ payoff D F = r}

private theorem effectPayoffs_nonempty [DecidableEq n] (D : Matrix n n ℂ) :
    (effectPayoffs D).Nonempty :=
  ⟨payoff D 0, 0, ⟨Matrix.PosSemidef.zero, by simpa using
    (Matrix.PosSemidef.one : (1 : Matrix n n ℂ).PosSemidef)⟩, rfl⟩

/-- A finite Hermitian decision matrix gives a bounded set of effect payoffs. -/
private theorem effectPayoffs_bddAbove [DecidableEq n] {D : Matrix n n ℂ}
    (hD : D.IsHermitian) : BddAbove (effectPayoffs D) := by
  let P := RHLinalg.hermPosPart hD
  let N := RHLinalg.hermNegPart hD
  have hP : P.PosSemidef := RHLinalg.hermPosPart_posSemidef hD
  have hN : N.PosSemidef := RHLinalg.hermNegPart_posSemidef hD
  have hPN : P - N = D := RHLinalg.hermPosPart_sub_hermNegPart hD
  refine ⟨P.trace.re, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  have h₁ : 0 ≤ ((1 - F) * P).trace.re := RHLinalg.trace_mul_nonneg_of_posSemidef hF.2 hP
  have h₂ : 0 ≤ (F * N).trace.re := RHLinalg.trace_mul_nonneg_of_posSemidef hF.1 hN
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h₁
  rw [payoff, ← hPN, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- Unrestricted Helstrom value in the decision-payoff convention. -/
def helstromValue [DecidableEq n] (D : Matrix n n ℂ) : ℝ := sSup (effectPayoffs D)

/-- The loss relative to the unrestricted Helstrom value. -/
def helstromLoss [DecidableEq n] (D F : Matrix n n ℂ) : ℝ := helstromValue D - payoff D F

theorem payoff_le_helstromValue [DecidableEq n] {D F : Matrix n n ℂ}
    (hD : D.IsHermitian) (hF : IsEffect F) : payoff D F ≤ helstromValue D :=
  le_csSup (effectPayoffs_bddAbove hD) ⟨F, hF, rfl⟩

/-- The full loss dominates the scaled loss on the reducing block.
The proof compares against every unrestricted replacement effect. -/
theorem helstromLoss_compress_le [DecidableEq n] [DecidableEq k]
    (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1)
    {D F : Matrix n n ℂ} {D₀ : Matrix k k ℂ} {c : ℝ} (hc : 0 < c)
    (hD : D.IsHermitian) (hred : D * J = J * compress J D)
    (hblock : compress J D = c • D₀) (hF : IsEffect F) :
    c * helstromLoss D₀ (compress J F) ≤ helstromLoss D F := by
  have hsup : helstromValue D₀ ≤ payoff D₀ (compress J F) + helstromLoss D F / c := by
    refine csSup_le (effectPayoffs_nonempty D₀) ?_
    rintro _ ⟨G, hG, rfl⟩
    have hupper := payoff_le_helstromValue hD (replaceBlock_effect J hJ hF hG)
    have hgain := replaceBlock_gain J hJ D F D₀ G c hD hred hblock
    have hdiv : payoff D₀ G - payoff D₀ (compress J F) ≤ helstromLoss D F / c := by
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm, ← hgain]
      exact sub_le_sub_right hupper _
    linarith
  have h := (le_div_iff₀ hc).mp (show helstromLoss D₀ (compress J F) ≤
    helstromLoss D F / c by unfold helstromLoss at *; linarith)
  simpa only [mul_comm c] using h

/-- A real local reducing isometry simultaneously transports PPT feasibility and loss. -/
theorem ppt_helstromLoss_transfer [DecidableEq A] [DecidableEq B] [DecidableEq a] [DecidableEq b]
    (U : Matrix A a ℂ) (V : Matrix B b ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hreal : ∀ i j, star (V i j) = V i j)
    {D F : Matrix (A × B) (A × B) ℂ} {D₀ : Matrix (a × b) (a × b) ℂ} {c : ℝ}
    (hc : 0 < c) (hD : D.IsHermitian)
    (hred : D * (U ⊗ₖ V) = (U ⊗ₖ V) * (c • D₀)) (hF : IsPPTEffect F) :
    IsPPTEffect (compress (U ⊗ₖ V) F) ∧
      c * helstromLoss D₀ (compress (U ⊗ₖ V) F) ≤ helstromLoss D F := by
  have hJ := kronecker_isometry U V hU hV
  have hblock : compress (U ⊗ₖ V) D = c • D₀ := by
    rw [compress, Matrix.mul_assoc, hred, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  exact ⟨compress_ppt U V hU hV hreal hF,
    helstromLoss_compress_le _ hJ hc hD (by rw [hblock]; exact hred) hblock hF.1⟩

abbrev Qubit := Fin 2
abbrev QubitPair := Qubit × Qubit

/-- The normalized singlet column in the physical computational basis. -/
def singlet : Matrix QubitPair Unit ℂ := fun p _ =>
  if p = (0, 1) then (↑(Real.sqrt 2 / 2) : ℂ)
  else if p = (1, 0) then -(↑(Real.sqrt 2 / 2) : ℂ) else 0

theorem singlet_isometry : singletᴴ * singlet = 1 := by
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  have hreal : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h : (↑(Real.sqrt 2 / 2) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hreal, Complex.ofReal_div]
    norm_num
  have hstar : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    simpa only [starRingEnd_apply] using (star_ofNat (R := ℂ) 2)
  norm_num [singlet, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.one_apply] at h ⊢
  rw [hstar]
  linear_combination 2 * h

/-- The exterior-square action of an arbitrary qubit operator on the physical singlet. -/
theorem singlet_det_action (M : Matrix Qubit Qubit ℂ) :
    (M ⊗ₖ M) * singlet = M.det • singlet := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [singlet, Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Append the fixed singlet within a party, after its retained local register. -/
def appendSinglet [DecidableEq A] : Matrix (A × QubitPair) A ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ singlet).submatrix id (Equiv.prodUnique A Unit).symm

private theorem appendSinglet_real [DecidableEq A] (i : A × QubitPair) (j : A) :
    star ((appendSinglet : Matrix (A × QubitPair) A ℂ) i j) = appendSinglet i j := by
  change star ((1 : Matrix A A ℂ) i.1 j * singlet i.2 ()) =
    (1 : Matrix A A ℂ) i.1 j * singlet i.2 ()
  by_cases hij : i.1 = j <;>
    by_cases hs : i.2 = (0, 1) <;> by_cases ht : i.2 = (1, 0) <;>
    simp [Matrix.one_apply, hij, singlet, hs, ht]

theorem appendSinglet_isometry [DecidableEq A] :
    (appendSinglet (A := A))ᴴ * appendSinglet (A := A) = (1 : Matrix A A ℂ) := by
  let e := (Equiv.prodUnique A Unit).symm
  let S : Matrix (A × QubitPair) (A × Unit) ℂ := (1 : Matrix A A ℂ) ⊗ₖ singlet
  have hS : Sᴴ * S = 1 := by
    dsimp only [S]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, singlet_isometry, Matrix.one_kronecker_one]
  calc
    _ = (Sᴴ * S).submatrix e e :=
      Matrix.submatrix_mul_equiv Sᴴ S e (Equiv.refl _) e
    _ = _ := by rw [hS, Matrix.submatrix_one_equiv]

/-- A paired qubit hypothesis acts on the appended singlet by its determinant. -/
theorem appendSinglet_action [DecidableEq A] (H : Matrix A A ℂ)
    (M : Matrix Qubit Qubit ℂ) :
    (H ⊗ₖ (M ⊗ₖ M)) * appendSinglet = M.det • (appendSinglet * H) := by
  let e := (Equiv.prodUnique A Unit).symm
  have hH : (H ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix e e = H := by
    apply Matrix.ext
    intro i j
    change H i j * (1 : Matrix Unit Unit ℂ) () () = H i j
    simp
  let S : Matrix (A × QubitPair) (A × Unit) ℂ := (1 : Matrix A A ℂ) ⊗ₖ singlet
  let T : Matrix (A × Unit) (A × Unit) ℂ := H ⊗ₖ (1 : Matrix Unit Unit ℂ)
  have hright : (appendSinglet (A := A)) * H = (H ⊗ₖ singlet).submatrix id e := by
    calc
      _ = (S.submatrix id e) * (T.submatrix e e) :=
        congrArg (fun H' : Matrix A A ℂ => (appendSinglet (A := A)) * H') hH.symm
      _ = (S * T).submatrix id e := Matrix.submatrix_mul_equiv S T id e e
      _ = _ := by
        dsimp only [S, T]
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = ((H ⊗ₖ (M ⊗ₖ M)) * ((1 : Matrix A A ℂ) ⊗ₖ singlet)).submatrix id e :=
      Matrix.submatrix_mul_equiv _ _ id (Equiv.refl _) e
    _ = M.det • (H ⊗ₖ singlet).submatrix id e := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, singlet_det_action, Matrix.kronecker_smul]
      rfl
    _ = _ := congrArg (fun X : Matrix (A × QubitPair) A ℂ => M.det • X) hright.symm

/-- The decision difference for two hypotheses with a product across the cut. -/
def productDifference (Lplus Lminus : Matrix A A ℂ) (Rplus Rminus : Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Lplus ⊗ₖ Rplus - Lminus ⊗ₖ Rminus

private theorem productDifference_hermitian
    {Lplus Lminus : Matrix A A ℂ} {Rplus Rminus : Matrix B B ℂ}
    (hLplus : Lplus.IsHermitian) (hLminus : Lminus.IsHermitian)
    (hRplus : Rplus.IsHermitian) (hRminus : Rminus.IsHermitian) :
    (productDifference Lplus Lminus Rplus Rminus).IsHermitian := by
  change (productDifference Lplus Lminus Rplus Rminus)ᴴ = _
  simp only [productDifference, Matrix.conjTranspose_sub, Matrix.conjTranspose_kronecker,
    hLplus.eq, hLminus.eq, hRplus.eq, hRminus.eq]

private theorem appendPair_hermitian {H : Matrix A A ℂ} {M : Matrix Qubit Qubit ℂ}
    (hH : H.IsHermitian) (hM : M.IsHermitian) :
    (H ⊗ₖ (M ⊗ₖ M)).IsHermitian := by
  change (H ⊗ₖ (M ⊗ₖ M))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hH.eq, hM.eq]

/-- Add a physical pair to the left party and compress it to its singlet.
The common qubit determinant multiplies the loss on the retained core. -/
theorem left_singlet_transfer [DecidableEq A] [DecidableEq B]
    (Lplus Lminus : Matrix A A ℂ) (Rplus Rminus : Matrix B B ℂ) (Mplus Mminus : Matrix Qubit Qubit ℂ)
    (hLplus : Lplus.IsHermitian) (hLminus : Lminus.IsHermitian)
    (hRplus : Rplus.IsHermitian) (hRminus : Rminus.IsHermitian)
    (hMplus : Mplus.IsHermitian) (hMminus : Mminus.IsHermitian)
    {δ : ℝ} (hδ : 0 < δ) (hdetplus : Mplus.det = (δ : ℂ)) (hdetminus : Mminus.det = (δ : ℂ))
    (F : Matrix ((A × QubitPair) × B) ((A × QubitPair) × B) ℂ)
    (hF : IsPPTEffect F) :
    let D := productDifference (Lplus ⊗ₖ (Mplus ⊗ₖ Mplus)) (Lminus ⊗ₖ (Mminus ⊗ₖ Mminus)) Rplus Rminus
    let D₀ := productDifference Lplus Lminus Rplus Rminus
    let J := appendSinglet ⊗ₖ (1 : Matrix B B ℂ)
    IsPPTEffect (compress J F) ∧ δ * helstromLoss D₀ (compress J F) ≤ helstromLoss D F := by
  dsimp only
  refine ppt_helstromLoss_transfer appendSinglet (1 : Matrix B B ℂ) appendSinglet_isometry
    (by simp) (fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]) hδ
    (productDifference_hermitian (appendPair_hermitian hLplus hMplus) (appendPair_hermitian hLminus hMminus)
      hRplus hRminus) ?_ hF
  have happ (L : Matrix A A ℂ) (R : Matrix B B ℂ) (M : Matrix Qubit Qubit ℂ)
      (hdet : M.det = (δ : ℂ)) :
      ((L ⊗ₖ (M ⊗ₖ M)) ⊗ₖ R) * (appendSinglet (A := A) ⊗ₖ (1 : Matrix B B ℂ)) =
        δ • ((appendSinglet (A := A) ⊗ₖ (1 : Matrix B B ℂ)) * (L ⊗ₖ R)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hact := congrArg (fun X : Matrix (A × QubitPair) A ℂ => X ⊗ₖ R)
      (appendSinglet_action L M)
    refine hact.trans (Matrix.ext ?_)
    rintro ⟨i, j⟩ ⟨k, l⟩
    change (M.det * ((appendSinglet (A := A)) * L) i k) * R j l =
      δ • (((appendSinglet (A := A)) * L) i k * R j l)
    rw [hdet, Complex.real_smul, mul_assoc]
  simp only [productDifference, Matrix.sub_mul, smul_sub, Matrix.mul_sub, Matrix.mul_smul]
  exact congrArg₂ (· - ·) (happ Lplus Rplus Mplus hdetplus) (happ Lminus Rminus Mminus hdetminus)

/-- Add a physical pair to the right party and compress it to its singlet.
The common qubit determinant multiplies the loss on the retained core. -/
theorem right_singlet_transfer [DecidableEq A] [DecidableEq B]
    (Lplus Lminus : Matrix A A ℂ) (Rplus Rminus : Matrix B B ℂ) (Mplus Mminus : Matrix Qubit Qubit ℂ)
    (hLplus : Lplus.IsHermitian) (hLminus : Lminus.IsHermitian)
    (hRplus : Rplus.IsHermitian) (hRminus : Rminus.IsHermitian)
    (hMplus : Mplus.IsHermitian) (hMminus : Mminus.IsHermitian)
    {δ : ℝ} (hδ : 0 < δ) (hdetplus : Mplus.det = (δ : ℂ)) (hdetminus : Mminus.det = (δ : ℂ))
    (F : Matrix (A × (B × QubitPair)) (A × (B × QubitPair)) ℂ)
    (hF : IsPPTEffect F) :
    let D := productDifference Lplus Lminus (Rplus ⊗ₖ (Mplus ⊗ₖ Mplus)) (Rminus ⊗ₖ (Mminus ⊗ₖ Mminus))
    let D₀ := productDifference Lplus Lminus Rplus Rminus
    let J := (1 : Matrix A A ℂ) ⊗ₖ appendSinglet
    IsPPTEffect (compress J F) ∧ δ * helstromLoss D₀ (compress J F) ≤ helstromLoss D F := by
  dsimp only
  refine ppt_helstromLoss_transfer (1 : Matrix A A ℂ) appendSinglet (by simp)
    appendSinglet_isometry appendSinglet_real hδ
    (productDifference_hermitian hLplus hLminus (appendPair_hermitian hRplus hMplus)
      (appendPair_hermitian hRminus hMminus)) ?_ hF
  have happ (L : Matrix A A ℂ) (R : Matrix B B ℂ) (M : Matrix Qubit Qubit ℂ)
      (hdet : M.det = (δ : ℂ)) :
      (L ⊗ₖ (R ⊗ₖ (M ⊗ₖ M))) * ((1 : Matrix A A ℂ) ⊗ₖ appendSinglet (A := B)) =
        δ • (((1 : Matrix A A ℂ) ⊗ₖ appendSinglet (A := B)) * (L ⊗ₖ R)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hact := congrArg (fun X : Matrix (B × QubitPair) B ℂ => L ⊗ₖ X)
      (appendSinglet_action R M)
    refine hact.trans (Matrix.ext ?_)
    rintro ⟨i, j⟩ ⟨k, l⟩
    change L i k * (M.det * ((appendSinglet (A := B)) * R) j l) =
      δ • (L i k * ((appendSinglet (A := B)) * R) j l)
    rw [hdet, Complex.real_smul, mul_left_comm]
  simp only [productDifference, Matrix.sub_mul, smul_sub, Matrix.mul_sub, Matrix.mul_smul]
  exact congrArg₂ (· - ·) (happ Lplus Rplus Mplus hdetplus) (happ Lminus Rminus Mminus hdetminus)

/-- The sign flip of the Wu off-diagonal entry leaves the singlet eigenvalue unchanged. -/
theorem wu_det (x z t : ℝ) :
    let M : ℝ → Matrix Qubit Qubit ℂ := fun u => !![(x : ℂ), (u : ℂ); (u : ℂ), (z : ℂ)]
    (M t).det = (↑(x * z - t ^ 2) : ℂ) ∧ (M (-t)).det = (↑(x * z - t ^ 2) : ℂ) := by
  constructor <;> simp [Matrix.det_fin_two, pow_two]

#print axioms ppt_iff_firstTranspose
#print axioms compress_effect
#print axioms partialTranspose_compress
#print axioms compress_ppt
#print axioms replaceBlock_effect
#print axioms replaceBlock_gain
#print axioms payoff_le_helstromValue
#print axioms helstromLoss_compress_le
#print axioms ppt_helstromLoss_transfer
#print axioms singlet_isometry
#print axioms singlet_det_action
#print axioms appendSinglet_isometry
#print axioms appendSinglet_action
#print axioms left_singlet_transfer
#print axioms right_singlet_transfer
#print axioms wu_det

end D5.S3.Quantum.Measurement.WuGibbsSingletCompression
