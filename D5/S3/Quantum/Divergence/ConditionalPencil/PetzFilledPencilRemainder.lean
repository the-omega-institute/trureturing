/- GID: D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilRemainder
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: The affine inverse perspective gives the exact pointwise filled-pencil square. -/

import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Pointwise filled-pencil remainder

Expanding the inverse quadratic form on an affine path gives the
linear coefficient and the exact inverse square of the residual.
-/

set_option autoImplicit false

noncomputable section

open Matrix RHLinalg
open scoped ComplexOrder Kronecker MatrixOrder
open PetzFilledConditionalResolvent
  (kernelProjection kernelProjection_isHermitian kernelProjection_idempotent
    kernelProjection_mulVec_eq_self_iff filledRight pencil pencil_mulVec pencil_posDef
    shiftedIntegrand)

namespace PetzFilledPencilRemainder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem re_pairing_swap (u w : n → ℂ) :
    (star u ⬝ᵥ w).re = (star w ⬝ᵥ u).re := by
  simpa only [Complex.star_def, Complex.conj_re] using
    congrArg Complex.re (Matrix.star_dotProduct u w)

private theorem inverse_perspective_expand (D : Matrix n n ℂ) (hD : D.PosDef)
    (y b : n → ℂ) (t : ℝ) :
    hermForm D⁻¹ (D *ᵥ y + (t : ℂ) • b) =
      hermForm D y + 2 * t * (star y ⬝ᵥ b).re + t ^ 2 * hermForm D⁻¹ b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hleft : D⁻¹ *ᵥ (D *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hright : D *ᵥ (D⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hmove (w : n → ℂ) : star (D *ᵥ y) ⬝ᵥ w = star y ⬝ᵥ (D *ᵥ w) := by
    rw [Matrix.star_mulVec, hD.isHermitian.eq, Matrix.dotProduct_mulVec]
  have ht : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  change (star (D *ᵥ y + (t : ℂ) • b) ⬝ᵥ
      (D⁻¹ *ᵥ (D *ᵥ y + (t : ℂ) • b))).re =
    (star y ⬝ᵥ (D *ᵥ y)).re + 2 * t * (star y ⬝ᵥ b).re +
      t ^ 2 * (star b ⬝ᵥ (D⁻¹ *ᵥ b)).re
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hleft, star_add, star_smul, ht,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hmove, hright, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, re_pairing_swap b y]
  ring

/-- The exact quadratic inverse perspective on a real affine path. The first
variation also equals twice the real pairing of y with g minus hermForm C y.
Positivity supplies self-adjointness at the two evaluation points. -/
theorem affine_inverse_square (A C : Matrix n n ℂ) (x g : n → ℂ) (t : ℝ)
    (hA : A.PosDef) (hAt : (A + (t : ℂ) • C).PosDef) :
    let y := A⁻¹ *ᵥ x
    let b := g - C *ᵥ y
    hermForm (A + (t : ℂ) • C)⁻¹ (x + (t : ℂ) • g) =
      hermForm A⁻¹ x + t * (hermForm C y + 2 * (star y ⬝ᵥ b).re) +
        t ^ 2 * hermForm (A + (t : ℂ) • C)⁻¹ b := by
  intro y b
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAy : A *ᵥ y = x := by
    change A *ᵥ (A⁻¹ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsplit : x + (t : ℂ) • g = (A + (t : ℂ) • C) *ᵥ y + (t : ℂ) • b := by
    change _ = _ + (t : ℂ) • (g - C *ᵥ y)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hAy, smul_sub]
    abel
  have hbase : hermForm A y = hermForm A⁻¹ x := by
    calc
      hermForm A y = hermForm (Aᴴ * A⁻¹ * A) y := by
        rw [hA.isHermitian.eq, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = hermForm A⁻¹ (A *ᵥ y) := RHLinalg.hermForm_conj A⁻¹ A y
      _ = _ := by rw [hAy]
  have hsmul : hermForm ((t : ℂ) • C) y = t * hermForm C y := by
    change (star y ⬝ᵥ (((t : ℂ) • C) *ᵥ y)).re =
      t * (star y ⬝ᵥ (C *ᵥ y)).re
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hsplit, inverse_perspective_expand _ hAt, RHLinalg.hermForm_add, hbase, hsmul]
  ring

private theorem kernelProjection_eq_of_same_kernel {X T : Matrix n n ℂ}
    (hX : X.IsHermitian) (hT : T.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 ↔ T *ᵥ z = 0) :
    kernelProjection hT = kernelProjection hX := by
  let E := kernelProjection hX
  let F := kernelProjection hT
  have hFE : F * E = E := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    rw [← Matrix.mulVec_mulVec]
    apply (kernelProjection_mulVec_eq_self_iff hT (E *ᵥ z)).2
    apply (hker (E *ᵥ z)).1
    apply (kernelProjection_mulVec_eq_self_iff hX (E *ᵥ z)).1
    change E *ᵥ (E *ᵥ z) = E *ᵥ z
    rw [Matrix.mulVec_mulVec, show E * E = E from kernelProjection_idempotent hX]
  have hEF : E * F = F := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    rw [← Matrix.mulVec_mulVec]
    apply (kernelProjection_mulVec_eq_self_iff hX (F *ᵥ z)).2
    apply (hker (F *ᵥ z)).2
    apply (kernelProjection_mulVec_eq_self_iff hT (F *ᵥ z)).1
    change F *ᵥ (F *ᵥ z) = F *ᵥ z
    rw [Matrix.mulVec_mulVec, show F * F = F from kernelProjection_idempotent hT]
  have hE : Eᴴ = E := (kernelProjection_isHermitian hX).eq
  have hF : Fᴴ = F := (kernelProjection_isHermitian hT).eq
  have hEF' : E * F = E := by
    simpa only [Matrix.conjTranspose_mul, hE, hF] using
      congrArg (fun M : Matrix n n ℂ => Mᴴ) hFE
  exact hEF.symm.trans hEF'

omit [Fintype n] in
private theorem pencil_affine (Y Z R G : Matrix n n ℂ) (t v : ℝ) :
    pencil (Y + (t : ℂ) • Z) (R + (t : ℂ) • G) v =
      pencil Y R v + (t : ℂ) • pencil Z G v := by
  simp only [pencil, Matrix.transpose_add, Matrix.transpose_smul, Matrix.kronecker_add,
    Matrix.add_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker, smul_add, smul_smul,
    mul_comm (v : ℂ) (t : ℂ)]
  abel

/-- Pointwise difference of the verified shifted integrands on a common right
support. For the partial trace T, take Y = (T(X) + E_K) tensor I and
Z = T(G) tensor I, where E_K is the fixed retained kernel projection.
W is the base inverse applied to X in matrix coordinates. The remainder
pairs B.vec with the full shifted pencil inverse using the fixed right fill E. -/
theorem shiftedIntegrand_sub_eq_square
    {X Y G Z : Matrix n n ℂ} {t v : ℝ}
    (hX : X.PosSemidef) (hY : Y.PosDef)
    (hXt : (X + (t : ℂ) • G).PosSemidef) (hYt : (Y + (t : ℂ) • Z).PosDef)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 ↔ (X + (t : ℂ) • G) *ᵥ z = 0)
    (hv : 0 ≤ v) :
    let E := kernelProjection hX.isHermitian
    let A := pencil Y (X + E) v
    let y := A⁻¹ *ᵥ X.vec
    let W := Matrix.of (fun i j : n => y (j, i))
    let B := G - (Z * W + (v : ℂ) • (W * G))
    shiftedIntegrand hXt.isHermitian (Y + (t : ℂ) • Z) v -
        shiftedIntegrand hX.isHermitian Y v =
      t * ((Wᴴ * (Z * W + (v : ℂ) • (W * G))).trace.re +
          2 * (Wᴴ * B).trace.re - G.trace.re / (1 + v)) +
        t ^ 2 * hermForm (pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + E) v)⁻¹ B.vec := by
  intro E A y W B
  let C := pencil Z G v
  have hFill : filledRight hXt.isHermitian = X + (t : ℂ) • G + E := by
    change X + (t : ℂ) • G + kernelProjection hXt.isHermitian = _
    rw [kernelProjection_eq_of_same_kernel hX.isHermitian hXt.isHermitian hker]
  have hPaff :
      pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + E) v = A + (t : ℂ) • C := by
    rw [show X + (t : ℂ) • G + E = (X + E) + (t : ℂ) • G by abel]
    exact pencil_affine Y Z (X + E) G t v
  have hA : A.PosDef := pencil_posDef hX hY hv
  have hAt : (A + (t : ℂ) • C).PosDef := by
    rw [← hPaff, ← hFill]
    exact pencil_posDef hXt hYt hv
  have hW : W.vec = y := by
    funext k
    rcases k with ⟨j, i⟩
    rfl
  have hCvec : C *ᵥ y = (Z * W + (v : ℂ) • (W * G)).vec := by
    rw [← hW]
    exact pencil_mulVec Z G W v
  have hB : B.vec = G.vec - C *ᵥ y := by
    change (G - (Z * W + (v : ℂ) • (W * G))).vec = _
    rw [Matrix.vec_sub, hCvec]
  have hEnergy : hermForm C y = (Wᴴ * (Z * W + (v : ℂ) • (W * G))).trace.re := by
    change (star y ⬝ᵥ (C *ᵥ y)).re = _
    rw [hCvec, ← hW, Matrix.star_vec_dotProduct_vec]
  have hCross : (star y ⬝ᵥ B.vec).re = (Wᴴ * B).trace.re := by
    rw [← hW, Matrix.star_vec_dotProduct_vec]
  have hSquare :
      hermForm (A + (t : ℂ) • C)⁻¹ (X.vec + (t : ℂ) • G.vec) =
        hermForm A⁻¹ X.vec + t * (hermForm C y + 2 * (star y ⬝ᵥ B.vec).re) +
          t ^ 2 * hermForm (A + (t : ℂ) • C)⁻¹ B.vec := by
    rw [hB]
    exact affine_inverse_square A C X.vec G.vec t hA hAt
  rw [← hPaff, ← Matrix.vec_smul (t : ℂ) G, ← Matrix.vec_add X ((t : ℂ) • G),
    hEnergy, hCross] at hSquare
  have hTrace : (X + (t : ℂ) • G).trace.re = X.trace.re + t * G.trace.re := by
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change
    hermForm (pencil (Y + (t : ℂ) • Z) (filledRight hXt.isHermitian) v)⁻¹
        (X + (t : ℂ) • G).vec - (X + (t : ℂ) • G).trace.re / (1 + v) -
      (hermForm A⁻¹ X.vec - X.trace.re / (1 + v)) = _
  rw [hFill, hSquare, hTrace, add_div, mul_div_assoc]
  ring

end PetzFilledPencilRemainder
