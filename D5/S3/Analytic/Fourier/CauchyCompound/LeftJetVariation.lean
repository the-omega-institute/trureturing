/- GID: D5/S3/Analytic/Fourier/CauchyCompound/LeftJetVariation
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/LeftJetVariation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Vandermonde]
   utility: none
   digest: Boundary replacement and opposite-midpoint variation of the Cauchy left jets. -/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix

/-!
# Left jet determinant and midpoint variation

Books #10459, §4, uses consecutive phase-removed Legendre jets at the limiting
left center. The determinant replacement and the centered slope-two block
calculation below are contributions to equations (10)–(11).
-/

noncomputable section

open Finset
open scoped Polynomial
open scoped BigOperators

namespace D5.S3.Analytic.Fourier.CauchyCompound.LeftJetVariation

/-- The evaluated factorial-normalized jet polynomial of order `h`. -/
def jet (h : ℕ) (x : ℝ) : ℝ :=
  (∏ v ∈ range h, (x - (v : ℝ) * (v + 1))) / (h.factorial : ℝ)

-- With displacement measured from the limiting center, the phase-removed
-- profile is the pinned shifted Legendre polynomial at the negative displacement.
private def profile (d : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre d).map (Int.castRingHom ℝ)

private theorem endpoint_jet (d h : ℕ) :
    (-1 : ℝ) ^ h * (Polynomial.derivative^[h] (profile d)).eval 0 =
      jet h ((d : ℝ) * (d + 1)) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul, profile, Polynomial.coeff_map,
    Polynomial.coeff_shiftedLegendre, map_mul, map_pow, map_neg, map_one, Int.cast_natCast,
    Int.coe_castRingHom]
  rw [show (-1 : ℝ) ^ h *
      ((h.factorial : ℝ) * ((-1 : ℝ) ^ h * (d.choose h : ℝ) * ((d + h).choose d : ℝ))) =
      (h.factorial : ℝ) * (d.choose h : ℝ) * ((d + h).choose d : ℝ) by
        have hs : ((-1 : ℝ) ^ h) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linear_combination ((h.factorial : ℝ) * (d.choose h : ℝ) *
          ((d + h).choose d : ℝ)) * hs]
  by_cases hle : h ≤ d
  · have hprod :
        (∏ v ∈ range h, ((d : ℝ) * (d + 1) - (v : ℝ) * (v + 1))) =
          (d.descFactorial h : ℝ) * ((d + 1).ascFactorial h : ℝ) := by
      rw [Nat.ascFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      push_cast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hv; omega)]
      ring
    rw [jet, hprod, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.ascFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
    push_cast
    have hf : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
    field_simp
  · have hlt : d < h := by omega
    have hz := Finset.prod_eq_zero
      (f := fun v : ℕ => (d : ℝ) * (d + 1) - (v : ℝ) * (v + 1)) (Finset.mem_range.mpr hlt)
      (sub_self ((d : ℝ) * (d + 1)))
    simp [jet, hz, Nat.choose_eq_zero_of_lt hlt]

/-- Rows are the sample nodes and columns are jets of orders zero through `m - 1`. -/
def evaluation {m : ℕ} (nodes : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => jet j (nodes i)

private theorem sum_quadratic (m : ℕ) :
    (∑ j : Fin m, (j.val : ℝ) * (j.val + 1)) = (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) * (j + 1))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem raised_det {n : ℕ} (nodes : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    ((evaluation nodes).updateCol j (fun i => jet (j.val + 1) (nodes i))).det = 0 := by
  have hlt : j.val < n := by
    have hne : j.val ≠ n := fun h => hj (Fin.ext h)
    have := j.isLt
    omega
  let next : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  have hne : next ≠ j := by
    intro h
    have he := congrArg Fin.val h
    change j.val + 1 = j.val at he
    omega
  exact Matrix.det_updateCol_eq_zero (M := evaluation nodes) hne

/-- Replacing the last column by the next jet multiplies the determinant by the
mean of the nodes minus the common degree-dependent offset. -/
theorem det_replace_last (n : ℕ) (nodes : Fin (n + 1) → ℝ) :
    ((evaluation nodes).updateCol (Fin.last n) (fun i => jet (n + 1) (nodes i))).det =
      ((∑ i, nodes i) / ((n : ℝ) + 1) - (((n : ℝ) + 1) ^ 2 - 1) / 3) *
        (evaluation nodes).det := by
  classical
  let root : ℕ → ℝ := fun v => (v : ℝ) * (v + 1)
  let J (h : ℕ) : ℝ[X] := ∏ v ∈ range h, (Polynomial.X - Polynomial.C (root v))
  let M : ℝ[X] := ∏ i, (Polynomial.X - Polynomial.C (nodes i))
  have hJ (h : ℕ) : (J h).natDegree = h := by simp [J]
  have hM : M.natDegree = n + 1 := by simp [M]
  have hleadJ (h : ℕ) : (J h).coeff h = 1 := by
    have hm : (J h).Monic := Polynomial.monic_prod_of_monic _ _ fun v _ =>
      Polynomial.monic_X_sub_C (root v)
    simpa only [hJ h] using (Polynomial.coeff_natDegree (p := J h)).trans hm.leadingCoeff
  have hleadM : M.coeff (n + 1) = 1 := by
    have hm : M.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
      Polynomial.monic_X_sub_C (nodes i)
    rw [← hM, Polynomial.coeff_natDegree, hm.leadingCoeff]
  have hnextJ : (J (n + 1)).coeff n = -∑ v ∈ range (n + 1), root v := by
    simpa [J] using Polynomial.prod_X_sub_C_coeff_card_pred (range (n + 1)) root (by simp)
  have hnextM : M.coeff n = -∑ i, nodes i := by
    simpa [M] using Polynomial.prod_X_sub_C_coeff_card_pred univ nodes (by simp)
  have hvanish (i : Fin (n + 1)) : M.eval (nodes i) = 0 := by
    simp only [M, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  -- Subtract the node polynomial before forming the final column.
  let R := J (n + 1) - M
  have hR : R.natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro a ha
    rw [show R.coeff a = (J (n + 1)).coeff a - M.coeff a from Polynomial.coeff_sub _ _ _]
    by_cases he : a = n + 1
    · simp [he, hleadJ, hleadM]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hJ]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hM]; omega), sub_zero]
  let p (j : Fin (n + 1)) := Polynomial.C ((j.val.factorial : ℝ)⁻¹) * J j
  let r := Polynomial.C (((n + 1).factorial : ℝ)⁻¹) * R
  let p' := Function.update p (Fin.last n) r
  have hp (j : Fin (n + 1)) : (p j).natDegree ≤ j.val :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hJ j).le
  have hp' (j : Fin (n + 1)) : (p' j).natDegree ≤ j.val := by
    by_cases hj : j = Fin.last n
    · subst j
      simpa [p', r] using (Polynomial.natDegree_C_mul_le _ R).trans hR
    · simpa [p', Function.update_of_ne hj] using hp j
  have heval (h : ℕ) (x : ℝ) :
      (Polynomial.C ((h.factorial : ℝ)⁻¹) * J h).eval x = jet h x := by
    simp only [J, root, jet, div_eq_mul_inv, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [mul_comm]
  have hA : Matrix.of (fun i j => (p j).eval (nodes i)) = evaluation nodes := by
    ext i j
    exact heval j (nodes i)
  have hA' : Matrix.of (fun i j => (p' j).eval (nodes i)) =
      (evaluation nodes).updateCol (Fin.last n) (fun i => jet (n + 1) (nodes i)) := by
    ext i j
    by_cases hj : j = Fin.last n
    · subst j
      simpa [p', r, R, hvanish] using heval (n + 1) (nodes i)
    · simpa [p', p, evaluation, hj, Matrix.updateCol_ne hj] using heval j (nodes i)
  have hdiag (j : Fin (n + 1)) : (p j).coeff j = (j.val.factorial : ℝ)⁻¹ := by
    simp [p, hleadJ]
  let q : ℝ := (∑ i, nodes i) / ((n : ℝ) + 1) - (((n : ℝ) + 1) ^ 2 - 1) / 3
  have hdiag' : r.coeff n = q * (n.factorial : ℝ)⁻¹ := by
    have hsum : (∑ v ∈ range (n + 1), root v) =
        ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - 1) / 3 := by
      rw [← Fin.sum_univ_eq_sum_range, sum_quadratic, Nat.cast_succ]
    simp only [r, R, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hnextJ, hnextM, hsum,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, q]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hcoeff (j : Fin (n + 1)) :
      (p' j).coeff j = (if j = Fin.last n then q else 1) * (p j).coeff j := by
    by_cases hj : j = Fin.last n
    · subst j
      change (Function.update p (Fin.last n) r (Fin.last n)).coeff (Fin.last n).val = _
      rw [Function.update_self, ite_eq_left rfl, hdiag, Fin.val_last]
      exact hdiag'
    · simp [p', hj]
  rw [← hA', ← hA, Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials _ _ hp',
    Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials _ _ hp,
    Matrix.det_mul, Matrix.det_mul,
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular p' hp'),
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular p hp)]
  simp only [Matrix.of_apply, hcoeff, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  change _ = q * _
  ring

/-- The actual left-block nodes at offset `j` on the row side. -/
def rowNode (k j : ℝ) : ℝ := (k + j) * (k + j + 1)

/-- The actual left-block nodes at offset `j` on the column side. -/
def columnNode (k j : ℝ) : ℝ := (k - 1 - j) * (k - j)

/-- Sum of the one-column center velocities of the divided jet determinant.
The fixed projection moment and aperture prefactor of each column are extracted. -/
def centerVariation {m : ℕ} (nodes : Fin m → ℝ) (speed : ℝ) : ℝ :=
  ∑ j, ((evaluation nodes).updateCol j (fun i => speed * jet (j.val + 1) (nodes i))).det

private theorem centerVariation_eq (n : ℕ) (nodes : Fin (n + 1) → ℝ) (speed : ℝ) :
    centerVariation nodes speed =
      speed * ((∑ i, nodes i) / ((n : ℝ) + 1) - (((n : ℝ) + 1) ^ 2 - 1) / 3) *
        (evaluation nodes).det := by
  unfold centerVariation
  simp only [show ∀ j : Fin (n + 1), (fun i => speed * jet (j.val + 1) (nodes i)) =
        speed • (fun i => jet (j.val + 1) (nodes i)) from fun _ => rfl,
    Matrix.det_updateCol_smul]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp only [Fin.val_last, det_replace_last, mul_assoc]
  · intro j _ hj
    rw [raised_det nodes j hj, mul_zero]
  · simp

/-- The product of the two divided leading left jet determinants on a common
offset tuple. -/
def leftJetBlock {m : ℕ} (k : ℝ) (slots : Fin m → ℝ) : ℝ :=
  (evaluation (fun i => rowNode k (slots i))).det *
    (evaluation (fun i => columnNode k (slots i))).det

/-- The midpoint part of the normalized Cauchy slope-two block variation at
opposite velocities `w / 2` and `-w / 2`. -/
def leftMidpointVariation {m : ℕ} (k w : ℝ) (slots : Fin m → ℝ) : ℝ :=
  let plus := fun i => rowNode k (slots i)
  let minus := fun i => columnNode k (slots i)
  centerVariation plus (w / 2) * (evaluation minus).det +
    (evaluation plus).det * centerVariation minus (-w / 2)

/-- For actual Cauchy nodes, the universal term cancels between the two centers.
The identity is homogeneous and includes singular blocks. -/
theorem left_midpoint_variation (n : ℕ) (k w : ℝ) (slots : Fin (n + 1) → ℝ) :
    leftMidpointVariation k w slots =
      (w / (2 * ((n : ℝ) + 1)) * ∑ i, (rowNode k (slots i) - columnNode k (slots i))) *
        leftJetBlock k slots := by
  unfold leftMidpointVariation leftJetBlock
  dsimp only
  rw [centerVariation_eq, centerVariation_eq, sum_sub_distrib]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem derivative_det {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => (A t).det)
      (∑ j, ((A 0).updateCol j (fun i => B i j)).det) 0 := by
  let detCols : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin m → ℝ) ℝ :=
    { Matrix.detRowAlternating.toMultilinearMap with
      cont := continuous_id.matrix_det }
  have hcols (j : Fin m) : HasDerivAt (fun t i => A t i j) (fun i => B i j) 0 :=
    hasDerivAt_pi.mpr fun i => h i j
  have hd := (HasFDerivAt.multilinear_comp detCols
    (fun j => (hcols j).hasFDerivAt)).hasDerivAt
  convert hd using 1
  · funext t
    exact (Matrix.det_transpose (A t)).symm
  · simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousMultilinearMap.toContinuousLinearMap_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.det_transpose ((A 0).updateCol j _), ← Matrix.updateRow_transpose]
    rfl

private def movingJets {m : ℕ} (degrees : Fin m → ℕ) (center : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (-1 : ℝ) ^ j.val *
    (Polynomial.derivative^[j.val] (profile (degrees i))).eval (1 - center t)

private theorem movingJets_zero {m : ℕ} (degrees : Fin m → ℕ) (center : ℝ → ℝ)
    (hzero : center 0 = 1) :
    movingJets degrees center 0 =
      evaluation (fun i => (degrees i : ℝ) * ((degrees i : ℝ) + 1)) := by
  ext i j
  simpa [movingJets, hzero, evaluation] using endpoint_jet (degrees i) j.val

private theorem movingJets_derivative {m : ℕ} (degrees : Fin m → ℕ) (center : ℝ → ℝ)
    (speed : ℝ) (hzero : center 0 = 1) (hc : HasDerivAt center speed 0) :
    HasDerivAt (fun t => (movingJets degrees center t).det)
      (centerVariation (fun i => (degrees i : ℝ) * ((degrees i : ℝ) + 1)) speed) 0 := by
  unfold centerVariation
  rw [← movingJets_zero degrees center hzero]
  apply derivative_det
  intro i j
  have hinner : HasDerivAt (fun t => 1 - center t) (-speed) 0 := by
    simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub hc
  have hj := HasDerivAt.comp (h := fun t : ℝ => 1 - center t) 0
    ((Polynomial.derivative^[j.val] (profile (degrees i))).hasDerivAt (1 - center 0)) hinner
  have hd := hj.const_mul ((-1 : ℝ) ^ j.val)
  have he := endpoint_jet (degrees i) (j.val + 1)
  rw [pow_succ, Function.iterate_succ_apply'] at he
  simp only [hzero, sub_self] at hd
  exact hd.congr_deriv (by linear_combination speed * he)

private def aperture (w t : ℝ) : ℝ := 1 - w * t

/-- The product of the phase-removed endpoint jet determinants with the exact
left centers. Here `j` is an offset in the sorted block and `k` is the cut rank. -/
def movingLeftMidpointBlock {m : ℕ} (k : ℕ) (w : ℝ) (slots : Fin m → ℕ) (t : ℝ) : ℝ :=
  (movingJets (fun i => k + slots i)
    (fun t => (1 + aperture w t) / (2 * aperture w t)) t).det *
  (movingJets (fun i => k - 1 - slots i)
    (fun t => (1 + aperture w t) / 2) t).det

/-- The homogeneous opposite-midpoint contribution is the derivative of the
product with the exact normalized left centers, holding the frames and the
extracted aperture and row factors fixed. -/
theorem moving_left_midpoint_derivative (n k : ℕ) (w : ℝ) (slots : Fin (n + 1) → ℕ)
    (hslots : ∀ i, slots i < k) :
    HasDerivAt (movingLeftMidpointBlock k w slots)
      (leftMidpointVariation k w (fun i => (slots i : ℝ))) 0 := by
  let plus := fun t => (1 + aperture w t) / (2 * aperture w t)
  let minus := fun t => (1 + aperture w t) / 2
  have hb : HasDerivAt (aperture w) (-w) 0 := by
    have h := (hasDerivAt_const 0 (1 : ℝ)).fun_sub ((hasDerivAt_id 0).const_mul w)
    rw [mul_one, zero_sub] at h
    exact h
  have hnum := (hasDerivAt_const 0 (1 : ℝ)).fun_add hb
  have hden := hb.const_mul (2 : ℝ)
  have hplus₀ : plus 0 = 1 := by norm_num [plus, aperture]
  have hminus₀ : minus 0 = 1 := by norm_num [minus, aperture]
  have hplus : HasDerivAt plus (w / 2) 0 := by
    convert hnum.fun_div hden (by norm_num [aperture]) using 1
    norm_num [aperture]
    ring
  have hminus : HasDerivAt minus (-w / 2) 0 := by
    simpa [minus] using hnum.div_const 2
  have hp := movingJets_derivative (fun i => k + slots i) plus _ hplus₀ hplus
  have hm := movingJets_derivative (fun i => k - 1 - slots i) minus _ hminus₀ hminus
  have hmul := hp.fun_mul hm
  rw [movingJets_zero _ plus hplus₀, movingJets_zero _ minus hminus₀] at hmul
  have hrow (i : Fin (n + 1)) :
      ((k + slots i : ℕ) : ℝ) * (((k + slots i : ℕ) : ℝ) + 1) =
        rowNode k (slots i) := by simp [rowNode]
  have hcolumn (i : Fin (n + 1)) :
      ((k - 1 - slots i : ℕ) : ℝ) * (((k - 1 - slots i : ℕ) : ℝ) + 1) =
        columnNode k (slots i) := by
    have hk : 1 ≤ k := by have := hslots i; omega
    have hi : slots i ≤ k - 1 := by have := hslots i; omega
    rw [Nat.cast_sub hi, Nat.cast_sub hk]
    push_cast
    unfold columnNode
    ring
  rw [leftMidpointVariation]
  simp only [hrow, hcolumn] at hmul
  exact hmul

/-- The divided singular-factor rate from equation (11). -/
def singularRatioRate (k S w j : ℝ) : ℝ :=
  -(k + j + 1 / 2) * w - 3 * S / 2 * (2 * j + 1)

/-- The centered block coefficient using the rates of §4. The diagonal frame,
row dilation and split density rates contribute `(S + w) m² / 2`. -/
def centeredLeftVariation {m : ℕ} (k S w : ℝ) (slots : Fin m → ℝ) : ℝ :=
  (∑ i, singularRatioRate k S w (slots i) + (S + w) * (m : ℝ) ^ 2 / 2) *
      leftJetBlock k slots + leftMidpointVariation k w slots

/-- The midpoint contributions of the two surviving sorted blocks, together
with their centered coefficients when the source frame and row rates are used. -/
theorem surviving_left_block_variations (k S w : ℝ) :
    leftMidpointVariation k w (fun i : Fin 3 => (i.val : ℝ) + 1) =
        (5 * k * w) * leftJetBlock k (fun i : Fin 3 => (i.val : ℝ) + 1) ∧
    leftMidpointVariation k w (fun i : Fin 2 => (i.val : ℝ) + 2) =
        (6 * k * w) * leftJetBlock k (fun i : Fin 2 => (i.val : ℝ) + 2) ∧
    centeredLeftVariation k S w (fun i : Fin 3 => (i.val : ℝ) + 1) =
        (-18 * S + (2 * k - 3) * w) * leftJetBlock k (fun i : Fin 3 => (i.val : ℝ) + 1) ∧
    centeredLeftVariation k S w (fun i : Fin 2 => (i.val : ℝ) + 2) =
        (-16 * S + (4 * k - 4) * w) * leftJetBlock k (fun i : Fin 2 => (i.val : ℝ) + 2) := by
  have hthree :
      leftMidpointVariation k w (fun i : Fin 3 => (i.val : ℝ) + 1) =
        (5 * k * w) * leftJetBlock k (fun i : Fin 3 => (i.val : ℝ) + 1) := by
    rw [left_midpoint_variation 2]
    congr 1
    norm_num [Fin.sum_univ_succ, rowNode, columnNode]
    ring
  have htwo :
      leftMidpointVariation k w (fun i : Fin 2 => (i.val : ℝ) + 2) =
        (6 * k * w) * leftJetBlock k (fun i : Fin 2 => (i.val : ℝ) + 2) := by
    rw [left_midpoint_variation 1]
    congr 1
    norm_num [Fin.sum_univ_succ, rowNode, columnNode]
    ring
  refine ⟨hthree, htwo, ?_, ?_⟩
  · rw [centeredLeftVariation, hthree]
    norm_num [Fin.sum_univ_succ, singularRatioRate]
    ring
  · rw [centeredLeftVariation, htwo]
    norm_num [Fin.sum_univ_succ, singularRatioRate]
    ring

end D5.S3.Analytic.Fourier.CauchyCompound.LeftJetVariation
