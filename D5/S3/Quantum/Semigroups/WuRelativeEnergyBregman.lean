/- GID: D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuRelativeEnergyBregman
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pointwise normalized-resolvent energy remainder for relative Hermitian shifts. -/

import D5.S3.Quantum.Analysis.RefinedBMV.NearScalar.Commutator
import D5.S3.Weil.ZetaLinear.RankTrace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Relative nonlinear energy of two normalized resolvents

The pointwise trace calculation in §1 of `wu-car-uniform-mixed-gibbs-proof.txt`.
The two relative shifts are Hermitian. The reference and direction of the
jump matrix are arbitrary complex matrices of the same finite size.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix

namespace WuRelativeEnergyBregman

variable {ι : Type*} [Fintype ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

section Frobenius

open scoped Matrix.Norms.Frobenius
open D5.S3.Quantum.Analysis.RefinedBMVNearScalarCommutator
  (frobenius_mul_le_op trace_product_bound)

/-- Hilbert–Schmidt norm, using Mathlib's Frobenius norm instance. -/
def hsNorm (X : Mat ι) : ℝ := ‖X‖

private theorem hsNorm_nonneg (X : Mat ι) : 0 ≤ hsNorm X := norm_nonneg _

private theorem hsNorm_neg (X : Mat ι) : hsNorm (-X) = hsNorm X := norm_neg _

private theorem hsNorm_adjoint (X : Mat ι) : hsNorm Xᴴ = hsNorm X :=
  Matrix.frobenius_norm_conjTranspose X

private theorem hsNorm_mul_left [DecidableEq ι] (A X : Mat ι) :
    hsNorm (A * X) ≤ ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) A‖ * hsNorm X :=
  frobenius_mul_le_op A X

private theorem norm_trace_mul_le (X Y : Mat ι) :
    ‖(X * Y).trace‖ ≤ hsNorm X * hsNorm Y := by
  classical
  exact trace_product_bound X Y

private theorem traceRe_adjoint_mul_self (X : Mat ι) :
    (Xᴴ * X).trace.re = hsNorm X ^ 2 := by
  rw [← D5.S3.Quantum.GNSMatrix.frobenius_norm_sq_eq_trace X, Complex.ofReal_re]
  rfl

end Frobenius

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

variable [DecidableEq ι]

private theorem hsNorm_mul_right (X A : Mat ι) :
    hsNorm (X * A) ≤ hsNorm X * ‖A‖ := by
  calc
    hsNorm (X * A) = hsNorm (Aᴴ * Xᴴ) := by
      rw [← Matrix.conjTranspose_mul, hsNorm_adjoint]
    _ ≤ ‖Aᴴ‖ * hsNorm Xᴴ := hsNorm_mul_left _ _
    _ = hsNorm X * ‖A‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, hsNorm_adjoint, mul_comm]

/-- The real trace is the scalar used in the energy. -/
def traceRe (X : Mat ι) : ℝ := X.trace.re

omit [DecidableEq ι] in
private theorem traceRe_add (X Y : Mat ι) : traceRe (X + Y) = traceRe X + traceRe Y := by
  simp only [traceRe, Matrix.trace_add, Complex.add_re]

omit [DecidableEq ι] in
private theorem traceRe_sub (X Y : Mat ι) : traceRe (X - Y) = traceRe X - traceRe Y := by
  simp only [traceRe, Matrix.trace_sub, Complex.sub_re]

omit [DecidableEq ι] in
private theorem traceRe_smul (a : ℝ) (X : Mat ι) : traceRe (a • X) = a * traceRe X := by
  simp only [traceRe, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

omit [DecidableEq ι] in
private theorem traceRe_adjoint (X : Mat ι) : traceRe Xᴴ = traceRe X := by
  simp [traceRe, Matrix.trace_conjTranspose]

omit [DecidableEq ι] in
private theorem abs_traceRe_mul (X Y : Mat ι) :
    |traceRe (X * Y)| ≤ hsNorm X * hsNorm Y :=
  (Complex.abs_re_le_norm _).trans (norm_trace_mul_le X Y)

omit [DecidableEq ι] in
private theorem traceRe_weighted_nonneg (X : Mat ι) {U V : Mat ι}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    0 ≤ traceRe (Xᴴ * U * X * V) := by
  classical
  exact RHLinalg.trace_mul_nonneg_of_posSemidef (hU.conjTranspose_mul_mul_same X) hV

/-- Inverse of the identity plus a relative direction. -/
def resolvent (S : Mat ι) : Mat ι := (1 + S)⁻¹

/-- The linear energy variation when all three directions are scaled together. -/
def firstVariation (S T B C : Mat ι) : ℝ :=
  2 * traceRe (Bᴴ * C) - traceRe (Bᴴ * S * B) - traceRe (Bᴴ * B * T)

/-- The pointwise energy with its reference value and linear variation removed. -/
def remainder (S T B C : Mat ι) : ℝ :=
  traceRe ((B + C)ᴴ * resolvent S * (B + C) * resolvent T) -
    traceRe (Bᴴ * B) - firstVariation S T B C

private theorem hasDerivAt_resolvent_zero (S : Mat ι) :
    HasDerivAt (fun t : ℝ => resolvent (t • S)) (-S) 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1 + t • S) S 0 := by
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const S).const_add (1 : Mat ι))
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Mat ι)ˣ)
  simpa [resolvent, Matrix.nonsing_inv_eq_ringInverse, ContinuousLinearMap.mulLeftRight_apply,
    Function.comp_def] using hi.comp_hasDerivAt_of_eq (0 : ℝ) ha (by simp)

/-- The subtracted linear term is the derivative along the common real
scaling of the two relative shifts and the jump direction. -/
theorem hasDerivAt_energy_zero (S T B C : Mat ι) :
    HasDerivAt (fun t : ℝ =>
      traceRe ((B + t • C)ᴴ * resolvent (t • S) * (B + t • C) * resolvent (t • T)))
      (firstVariation S T B C) 0 := by
  let X (t : ℝ) := B + t • C
  let Y (t : ℝ) := Bᴴ + t • Cᴴ
  have hX : HasDerivAt X C 0 := by
    simpa only [X, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const C).const_add B)
  have hY : HasDerivAt Y Cᴴ 0 := by
    simpa only [Y, one_smul, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).smul_const Cᴴ).const_add Bᴴ)
  let M := Cᴴ * B - Bᴴ * S * B + Bᴴ * C - Bᴴ * B * T
  have hM : HasDerivAt (fun t : ℝ => Y t * resolvent (t • S) * X t * resolvent (t • T))
      M 0 := by
    have h := ((hY.mul (hasDerivAt_resolvent_zero S)).mul hX).mul (hasDerivAt_resolvent_zero T)
    change HasDerivAt (fun t : ℝ => Y t * resolvent (t • S) * X t * resolvent (t • T)) _ 0 at h
    convert h using 1
    simp [M, X, Y, resolvent, add_mul, mul_neg, neg_mul, sub_eq_add_neg]
  let L : Mat ι →L[ℝ] ℝ := Complex.reCLM.comp
    (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have htrace : HasDerivAt
      (fun t : ℝ => traceRe (Y t * resolvent (t • S) * X t * resolvent (t • T)))
      (traceRe M) 0 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hM
  have hsym : traceRe (Cᴴ * B) = traceRe (Bᴴ * C) := by
    calc
      _ = traceRe ((Cᴴ * B)ᴴ) := (traceRe_adjoint _).symm
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hvariation : traceRe M = firstVariation S T B C := by
    simp only [M, traceRe_add, traceRe_sub, hsym, firstVariation]
    ring
  rw [hvariation] at htrace
  simpa only [X, Y, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial] using htrace

private theorem mul_resolvent (S : Mat ι) (h : IsUnit (1 + S)) :
    S * resolvent S = 1 - resolvent S := by
  have hd := (Matrix.isUnit_iff_isUnit_det (1 + S)).mp h
  have hmul : (1 + S) * resolvent S = 1 := Matrix.mul_nonsing_inv _ hd
  rw [add_mul, one_mul] at hmul
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hmul)

private theorem resolvent_mul (S : Mat ι) (h : IsUnit (1 + S)) :
    resolvent S * S = 1 - resolvent S := by
  have hd := (Matrix.isUnit_iff_isUnit_det (1 + S)).mp h
  have hmul : resolvent S * (1 + S) = 1 := Matrix.nonsing_inv_mul _ hd
  rw [mul_add, mul_one] at hmul
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hmul)

private theorem resolvent_isHermitian {S : Mat ι} (hS : S.IsHermitian) :
    (resolvent S).IsHermitian := by
  change ((1 + S)⁻¹)ᴴ = (1 + S)⁻¹
  rw [Matrix.conjTranspose_nonsing_inv, (Matrix.isHermitian_one.add hS).eq]

/-- Exact second-order inverse identity. -/
private theorem resolvent_sub_one_add (S : Mat ι) (h : IsUnit (1 + S)) :
    resolvent S - 1 + S = S ^ 2 * resolvent S := by
  calc
    _ = S - (1 - resolvent S) := by abel
    _ = S - S * resolvent S := by rw [mul_resolvent S h]
    _ = S * (1 - resolvent S) := by rw [mul_sub, mul_one]
    _ = _ := by rw [← mul_resolvent S h, pow_two, mul_assoc]

/-- Exact trace remainder. The two shifts need only have invertible translates
for this identity. The two cross terms are conjugates after cycling the trace. -/
private theorem remainder_eq (S T B C : Mat ι) (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hSU : IsUnit (1 + S)) (hTV : IsUnit (1 + T)) :
    let U := resolvent S
    let V := resolvent T
    remainder S T B C =
      traceRe (Cᴴ * U * C * V) +
      2 * (traceRe (Bᴴ * (U - 1) * C * V) + traceRe (Bᴴ * C * (V - 1))) +
      traceRe (Bᴴ * (S ^ 2 * U) * B) + traceRe (Bᴴ * B * (T ^ 2 * V)) +
      traceRe (Bᴴ * (U - 1) * B * (V - 1)) := by
  let U := resolvent S
  let V := resolvent T
  have hU : U.IsHermitian := resolvent_isHermitian hS
  have hV : V.IsHermitian := resolvent_isHermitian hT
  have hcross : traceRe (Cᴴ * U * B * V) = traceRe (Bᴴ * U * C * V) := by
    calc
      _ = traceRe ((Cᴴ * U * B * V)ᴴ) := (traceRe_adjoint _).symm
      _ = traceRe (V * (Bᴴ * U * C)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hU.eq, hV.eq,
          mul_assoc]
      _ = _ := congrArg Complex.re (Matrix.trace_mul_comm V (Bᴴ * U * C))
  have hexpand :
      traceRe ((B + C)ᴴ * U * (B + C) * V) =
        traceRe (Bᴴ * U * B * V) + 2 * traceRe (Bᴴ * U * C * V) +
          traceRe (Cᴴ * U * C * V) := by
    simp only [Matrix.conjTranspose_add, add_mul, mul_add, traceRe_add, hcross]
    ring
  have hcrossSub : Bᴴ * U * C * V - Bᴴ * C =
      Bᴴ * (U - 1) * C * V + Bᴴ * C * (V - 1) := by noncomm_ring
  have hbaseSub : Bᴴ * U * B * V - Bᴴ * B + Bᴴ * S * B + Bᴴ * B * T =
      Bᴴ * (S ^ 2 * U) * B + Bᴴ * B * (T ^ 2 * V) +
        Bᴴ * (U - 1) * B * (V - 1) := by
    calc
      _ = Bᴴ * (U - 1 + S) * B + Bᴴ * B * (V - 1 + T) +
          Bᴴ * (U - 1) * B * (V - 1) := by noncomm_ring
      _ = _ := by
        rw [show U - 1 + S = S ^ 2 * U from resolvent_sub_one_add S hSU,
          show V - 1 + T = T ^ 2 * V from resolvent_sub_one_add T hTV]
  have hc := congrArg traceRe hcrossSub
  have hb := congrArg traceRe hbaseSub
  simp only [traceRe_add, traceRe_sub] at hc hb
  change remainder S T B C = _
  unfold remainder firstVariation
  change traceRe ((B + C)ᴴ * U * (B + C) * V) -
    traceRe (Bᴴ * B) - (2 * traceRe (Bᴴ * C) - traceRe (Bᴴ * S * B) -
      traceRe (Bᴴ * B * T)) = _
  rw [hexpand]
  linarith only [hb, hc]

omit [Fintype ι] in
private theorem scalarOne_mono {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Mat ι) ≤ b • (1 : Mat ι) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

private theorem inv_scalar_one {a : ℝ} (ha : 0 < a) :
    (a • (1 : Mat ι))⁻¹ = a⁻¹ • (1 : Mat ι) := by
  let : Invertible (a : ℂ) := invertibleOfNonzero (by exact_mod_cast ha.ne')
  have hsmul (r : ℝ) (X : Mat ι) : (r : ℂ) • X = r • X := Complex.coe_smul r X
  simpa only [invOf_eq_inv, ← Complex.ofReal_inv, hsmul, inv_one] using
    (Matrix.inv_smul (A := (1 : Mat ι)) (a : ℂ) (by simp))

/-- A small Hermitian shift has a positive inverse with a scalar floor and
a dimension-free operator norm ceiling. -/
private theorem resolvent_bounds (S : Mat ι) {d : ℝ} (hd : 0 ≤ d) (hd4 : d ≤ 1 / 4)
    (hS : S.IsHermitian) (hSn : ‖S‖ ≤ d) :
    IsUnit (1 + S) ∧ (resolvent S).PosSemidef ∧
      (1 + d)⁻¹ • (1 : Mat ι) ≤ resolvent S ∧ ‖resolvent S‖ ≤ 4 / 3 := by
  have hSa : IsSelfAdjoint S := hS
  have hSlo : (-d) • (1 : Mat ι) ≤ S := by
    have h := IsSelfAdjoint.neg_algebraMap_norm_le_self S hSa
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact (scalarOne_mono (ι := ι) (neg_le_neg hSn)).trans (by simpa only [neg_smul] using h)
  have hShi : S ≤ d • (1 : Mat ι) := by
    have h := IsSelfAdjoint.le_algebraMap_norm_self S hSa
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact h.trans (scalarOne_mono hSn)
  have hlow : (3 / 4 : ℝ) • (1 : Mat ι) ≤ 1 + S := by
    have h : (1 - d) • (1 : Mat ι) ≤ 1 + S := by
      simpa only [sub_eq_add_neg, add_smul, one_smul] using
        (add_le_add (le_refl (1 : Mat ι)) hSlo)
    exact (scalarOne_mono (by linarith : (3 / 4 : ℝ) ≤ 1 - d)).trans h
  have hhigh : 1 + S ≤ (1 + d) • (1 : Mat ι) := by
    simpa only [add_smul, one_smul] using (add_le_add (le_refl (1 : Mat ι)) hShi)
  have hloPos : IsStrictlyPositive ((3 / 4 : ℝ) • (1 : Mat ι)) :=
    IsStrictlyPositive.smul (by norm_num) isStrictlyPositive_one
  have hpos : IsStrictlyPositive (1 + S) := hloPos.of_le hlow
  have hPSD : (resolvent S).PosSemidef := hpos.posDef.inv.posSemidef
  have hfloor : (1 + d)⁻¹ • (1 : Mat ι) ≤ resolvent S := by
    simpa only [← Matrix.nonsing_inv_eq_ringInverse,
      inv_scalar_one (ι := ι) (show 0 < 1 + d by linarith), resolvent] using
      (CStarAlgebra.ringInverse_le_ringInverse hhigh hpos)
  have hceil : resolvent S ≤ (4 / 3 : ℝ) • (1 : Mat ι) := by
    have hinv := CStarAlgebra.ringInverse_le_ringInverse hlow hloPos
    simp only [← Matrix.nonsing_inv_eq_ringInverse,
      inv_scalar_one (ι := ι) (show 0 < (3 / 4 : ℝ) by norm_num)] at hinv
    have hfrac : ((3 / 4 : ℝ)⁻¹) = 4 / 3 := by norm_num
    simpa only [resolvent, hfrac] using hinv
  refine ⟨hpos.isUnit, hPSD, hfloor, ?_⟩
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : 0 ≤ (4 / 3 : ℝ))
    hPSD.nonneg).2
  simpa only [Algebra.algebraMap_eq_smul_one] using hceil

private theorem hsNorm_resolvent_sub_one (S : Mat ι) (hS : IsUnit (1 + S))
    (hU : ‖resolvent S‖ ≤ 4 / 3) :
    hsNorm (resolvent S - 1) ≤ (4 / 3) * hsNorm S := by
  have hdiff : resolvent S - 1 = -(S * resolvent S) := by
    rw [mul_resolvent S hS, neg_sub]
  rw [hdiff, hsNorm_neg]
  calc
    _ ≤ hsNorm S * ‖resolvent S‖ := hsNorm_mul_right _ _
    _ ≤ hsNorm S * (4 / 3) := mul_le_mul_of_nonneg_left hU (hsNorm_nonneg _)
    _ = _ := mul_comm _ _

private theorem square_mul_resolvent_posSemidef (S : Mat ι) (hS : S.IsHermitian)
    (hUnit : IsUnit (1 + S)) (hU : (resolvent S).PosSemidef) :
    (S ^ 2 * resolvent S).PosSemidef := by
  have hcomm : S * resolvent S = resolvent S * S :=
    (mul_resolvent S hUnit).trans (resolvent_mul S hUnit).symm
  have hword : S ^ 2 * resolvent S = Sᴴ * resolvent S * S := by
    calc
      _ = S * (S * resolvent S) := by rw [pow_two, mul_assoc]
      _ = S * (resolvent S * S) := congrArg (S * ·) hcomm
      _ = _ := by rw [hS.eq, mul_assoc]
  rw [hword]
  exact hU.conjTranspose_mul_mul_same S

private theorem traceRe_weighted_lower (C : Mat ι) {U V : Mat ι} {a : ℝ}
    (ha : 0 ≤ a) (hV : V.PosSemidef)
    (hUlo : a • (1 : Mat ι) ≤ U) (hVlo : a • (1 : Mat ι) ≤ V) :
    a ^ 2 * hsNorm C ^ 2 ≤ traceRe (Cᴴ * U * C * V) := by
  let L : Mat ι := a • (1 : Mat ι)
  have hL : L.PosSemidef := Matrix.PosSemidef.one.smul ha
  have h₁ := traceRe_weighted_nonneg C (Matrix.le_iff.mp hUlo) hV
  have h₂ := traceRe_weighted_nonneg C hL (Matrix.le_iff.mp hVlo)
  have hsplit : Cᴴ * U * C * V =
      Cᴴ * (U - L) * C * V + Cᴴ * L * C * (V - L) + Cᴴ * L * C * L := by
    noncomm_ring
  have hscalar : traceRe (Cᴴ * L * C * L) = a ^ 2 * hsNorm C ^ 2 := by
    simp only [L, Matrix.mul_smul, Matrix.smul_mul, mul_one, traceRe_smul]
    change a * (a * (Cᴴ * C).trace.re) = _
    rw [traceRe_adjoint_mul_self]
    ring
  rw [hsplit, traceRe_add, traceRe_add, hscalar]
  linarith only [h₁, h₂]

/-- Dimension-free pointwise energy lower bound for arbitrary complex jump
matrices and Hermitian directions of operator norm at most `d ≤ 1/4`. -/
theorem remainder_lower (S T B C : Mat ι) (hS : S.IsHermitian) (hT : T.IsHermitian)
    {d : ℝ} (hd : 0 ≤ d) (hd4 : d ≤ 1 / 4) (hSn : ‖S‖ ≤ d) (hTn : ‖T‖ ≤ d) :
    ((1 + d)⁻¹) ^ 2 * hsNorm C ^ 2 -
        4 * ‖B‖ * hsNorm C * (hsNorm S + hsNorm T) -
        ‖B‖ ^ 2 * (hsNorm S ^ 2 + hsNorm T ^ 2) ≤ remainder S T B C := by
  let U := resolvent S
  let V := resolvent T
  obtain ⟨hu, hU, hUlo, hUn⟩ := resolvent_bounds S hd hd4 hS hSn
  obtain ⟨hv, hV, hVlo, hVn⟩ := resolvent_bounds T hd hd4 hT hTn
  have hCoercive := traceRe_weighted_lower C (inv_nonneg.mpr (by linarith : 0 ≤ 1 + d))
    hV hUlo hVlo
  have hSpos : 0 ≤ traceRe (Bᴴ * (S ^ 2 * U) * B) := by
    have hP := (square_mul_resolvent_posSemidef S hS hu hU).conjTranspose_mul_mul_same B
    exact (Complex.nonneg_iff.mp hP.trace_nonneg).1
  have hTpos : 0 ≤ traceRe (Bᴴ * B * (T ^ 2 * V)) :=
    RHLinalg.trace_mul_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self B)
      (square_mul_resolvent_posSemidef T hT hv hV)
  have hUd : hsNorm (U - 1) ≤ (4 / 3) * hsNorm S := hsNorm_resolvent_sub_one S hu hUn
  have hVd : hsNorm (V - 1) ≤ (4 / 3) * hsNorm T := hsNorm_resolvent_sub_one T hv hVn
  have hBU : hsNorm (Bᴴ * (U - 1)) ≤ ‖B‖ * ((4 / 3) * hsNorm S) := by
    refine (hsNorm_mul_left _ _).trans ?_
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_left hUd (norm_nonneg _)
  have hCV : hsNorm (C * V) ≤ hsNorm C * (4 / 3) :=
    (hsNorm_mul_right _ _).trans (mul_le_mul_of_nonneg_left hVn (hsNorm_nonneg _))
  have hBC : hsNorm (Bᴴ * C) ≤ ‖B‖ * hsNorm C := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose]
      using hsNorm_mul_left Bᴴ C
  have hcrossS : |traceRe (Bᴴ * (U - 1) * C * V)| ≤ 2 * ‖B‖ * hsNorm C * hsNorm S := by
    calc
      _ ≤ hsNorm (Bᴴ * (U - 1)) * hsNorm (C * V) := by
        rw [mul_assoc (Bᴴ * (U - 1)) C V]
        exact abs_traceRe_mul _ _
      _ ≤ (‖B‖ * ((4 / 3) * hsNorm S)) * (hsNorm C * (4 / 3)) :=
        mul_le_mul hBU hCV (hsNorm_nonneg _) (by
          exact mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (hsNorm_nonneg _)))
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg B) (hsNorm_nonneg C))
          (hsNorm_nonneg S)]
  have hcrossT : |traceRe (Bᴴ * C * (V - 1))| ≤ 2 * ‖B‖ * hsNorm C * hsNorm T := by
    calc
      _ ≤ hsNorm (Bᴴ * C) * hsNorm (V - 1) := abs_traceRe_mul _ _
      _ ≤ (‖B‖ * hsNorm C) * ((4 / 3) * hsNorm T) :=
        mul_le_mul hBC hVd (hsNorm_nonneg _) (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _))
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg B) (hsNorm_nonneg C))
          (hsNorm_nonneg T)]
  have hpure : |traceRe (Bᴴ * (U - 1) * B * (V - 1))| ≤
      ‖B‖ ^ 2 * (hsNorm S ^ 2 + hsNorm T ^ 2) := by
    have hBUB : hsNorm (Bᴴ * (U - 1) * B) ≤ (‖B‖ * ((4 / 3) * hsNorm S)) * ‖B‖ :=
      (hsNorm_mul_right _ _).trans (mul_le_mul_of_nonneg_right hBU (norm_nonneg _))
    calc
      _ ≤ hsNorm (Bᴴ * (U - 1) * B) * hsNorm (V - 1) := abs_traceRe_mul _ _
      _ ≤ ((‖B‖ * ((4 / 3) * hsNorm S)) * ‖B‖) * ((4 / 3) * hsNorm T) :=
        mul_le_mul hBUB hVd (hsNorm_nonneg _) (by
          exact mul_nonneg
            (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (hsNorm_nonneg _)))
            (norm_nonneg _))
      _ = ‖B‖ ^ 2 * ((16 / 9) * hsNorm S * hsNorm T) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [sq_nonneg (hsNorm S - hsNorm T), sq_nonneg (hsNorm S),
          sq_nonneg (hsNorm T)]
  rw [remainder_eq S T B C hS hT hu hv]
  linarith only [hCoercive, hSpos, hTpos, (abs_le.mp hcrossS).1, (abs_le.mp hcrossT).1,
    (abs_le.mp hpure).1]

end WuRelativeEnergyBregman
