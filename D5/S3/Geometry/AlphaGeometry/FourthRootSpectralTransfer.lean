/- GID: D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourth-root spectral transfer derivative and strict qubit mixing. -/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-root spectral transfers

For the single fourth-root embedding in Gibilisco–Isola, Conjecture 4.2
(arXiv:math-ph/0407007v2, §4.3), this module studies the spectral expression
from the proposed Gauss contraction. It gives its derivative along a pair
transfer with arbitrary fixed remaining roots. In dimension two the derivative
has a positive-coefficient factor, giving strict increase under interior mixing
weights for unequal positive masses.
-/

namespace D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer

noncomputable section

private def traceK (n : ℝ) (s : ℕ → ℝ) : ℝ := 2 * n * s 2 + s 1 ^ 2

private def traceK2 (n : ℝ) (s : ℕ → ℝ) : ℝ :=
  2 * n * s 4 + 4 * s 1 * s 3 + 3 * s 2 ^ 2

private def numerator (n : ℝ) (s : ℕ → ℝ) : ℝ :=
  (traceK n s ^ 2 - traceK2 n s) * s 6 - 6 * traceK n s * s 8 + 18 * s 10

private def moment {m : ℕ} (z : Fin m → ℝ) (x y : ℝ) (j : ℕ) : ℝ :=
  x ^ j + y ^ j + ∑ i, z i ^ j

private def fourthRoot (a : ℝ) : ℝ := a ^ (1 / 4 : ℝ)

/-- The spectral ratio for two variable masses and a fixed vector of remaining roots. -/
def pairRatio {m : ℕ} (z : Fin m → ℝ) (a b : ℝ) : ℝ :=
  let s := moment z (fourthRoot a) (fourthRoot b)
  numerator (m + 2 : ℝ) s / (16 * s 6 ^ 2)

private def variation (x y : ℝ) : ℕ → ℝ
  | 1 => x ^ 2 + x * y + y ^ 2
  | 2 => 2 * x * y * (x + y)
  | 3 => 3 * x ^ 2 * y ^ 2
  | 6 => -6 * x ^ 3 * y ^ 3 * (x + y)
  | 8 => -8 * x ^ 3 * y ^ 3 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3)
  | 10 => -10 * x ^ 3 * y ^ 3 *
    (x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5)
  | _ => 0

private def quotient (n : ℝ) (s q : ℕ → ℝ) : ℝ :=
  let T := traceK n s
  let Q := traceK2 n s
  let dT := 2 * n * q 2 + 2 * s 1 * q 1
  let dQ := 4 * (q 1 * s 3 + s 1 * q 3) + 6 * s 2 * q 2
  let dN := (2 * T * dT - dQ) * s 6 + (T ^ 2 - Q) * q 6 -
    6 * (dT * s 8 + T * q 8) + 18 * q 10
  s 6 * dN - 2 * numerator n s * q 6

/-- The factor left after removing the root difference from the cleared transfer derivative. -/
def transferPolynomial {m : ℕ} (z : Fin m → ℝ) (x y : ℝ) : ℝ :=
  quotient (m + 2 : ℝ) (moment z x y) (variation x y)

private theorem fourthRoot_affine_hasDerivAt (l d t : ℝ) (h : 0 < l + d * t) :
    HasDerivAt (fun u => fourthRoot (l + d * u))
      (d / (4 * fourthRoot (l + d * t) ^ 3)) t := by
  have hroot := ((hasDerivAt_const t l).add ((hasDerivAt_id t).const_mul d)).rpow_const
    (p := (1 / 4 : ℝ)) (Or.inl h.ne')
  unfold fourthRoot
  convert hroot using 1 <;> try rfl
  change _ = (0 + d * 1) * (1 / 4 : ℝ) * (l + d * t) ^ ((1 / 4 : ℝ) - 1)
  rw [show (1 / 4 : ℝ) - 1 = -(1 / 4 * ((3 : ℕ) : ℝ)) by norm_num,
    Real.rpow_neg h.le, Real.rpow_mul_natCast h.le]
  ring

private theorem ratio_hasDerivAt (n g t : ℝ) (s : ℕ → ℝ → ℝ) (q : ℕ → ℝ)
    (h1 : HasDerivAt (s 1) (g * q 1) t) (h2 : HasDerivAt (s 2) (g * q 2) t)
    (h3 : HasDerivAt (s 3) (g * q 3) t) (h4 : HasDerivAt (s 4) 0 t)
    (h6 : HasDerivAt (s 6) (g * q 6) t) (h8 : HasDerivAt (s 8) (g * q 8) t)
    (h10 : HasDerivAt (s 10) (g * q 10) t) (hs : s 6 t ≠ 0) :
    HasDerivAt (fun u => numerator n (fun j => s j u) / (16 * s 6 u ^ 2))
      (g * quotient n (fun j => s j t) q / (16 * s 6 t ^ 3)) t := by
  have hT := (h2.const_mul (2 * n)).add (h1.pow 2)
  have hQ := ((h4.const_mul (2 * n)).add ((h1.mul h3).const_mul 4)).add
    ((h2.pow 2).const_mul 3)
  have hN := ((((hT.pow 2).sub hQ).mul h6).sub ((hT.mul h8).const_mul 6)).add
    (h10.const_mul 18)
  have hD := (h6.pow 2).const_mul 16
  have hquot := hN.div hD (by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  unfold numerator traceK traceK2 at *
  convert hquot using 1
  · funext u
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
    ring
  · simp only [quotient, numerator, traceK, traceK2, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hs]
    ring

/-- The exact derivative along the transfer `(a,b) ↦ (a-t,b+t)`. -/
theorem pairRatio_hasDerivAt {m : ℕ} (z : Fin m → ℝ)
    {a b t : ℝ} (ha : 0 < a - t) (hb : 0 < b + t) :
    let x := fourthRoot (a - t)
    let y := fourthRoot (b + t)
    HasDerivAt (fun u => pairRatio z (a - u) (b + u))
      ((x - y) * transferPolynomial z x y /
        (64 * x ^ 3 * y ^ 3 * moment z x y 6 ^ 3)) t := by
  let X := fun u => fourthRoot (a - u)
  let Y := fun u => fourthRoot (b + u)
  let x := X t
  let y := Y t
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hy : 0 < y := Real.rpow_pos_of_pos hb _
  have hX : HasDerivAt X (-1 / (4 * x ^ 3)) t := by
    simpa [X, x, sub_eq_add_neg] using fourthRoot_affine_hasDerivAt a (-1) t (by simpa using ha)
  have hY : HasDerivAt Y (1 / (4 * y ^ 3)) t := by
    simpa [Y, y] using fourthRoot_affine_hasDerivAt b 1 t (by simpa using hb)
  let s := fun j u => moment z (X u) (Y u) j
  let g := (x - y) / (4 * x ^ 3 * y ^ 3)
  have hm (j : ℕ) : HasDerivAt (s j)
      ((j : ℝ) * x ^ (j - 1) * (-1 / (4 * x ^ 3)) +
        (j : ℝ) * y ^ (j - 1) * (1 / (4 * y ^ 3))) t :=
    ((hX.pow j).add (hY.pow j)).add_const _
  have hs : s 6 t ≠ 0 := by
    have hsum : 0 ≤ ∑ i, z i ^ 6 := Finset.sum_nonneg fun i _ =>
      (sq_nonneg (z i ^ 3)).trans_eq (by rw [← pow_mul])
    exact ne_of_gt (by change 0 < x ^ 6 + y ^ 6 + ∑ i, z i ^ 6; positivity)
  have h : HasDerivAt (fun u => numerator (m + 2 : ℝ) (fun j => s j u) /
      (16 * s 6 u ^ 2))
      (g * quotient (m + 2 : ℝ) (fun j => s j t) (variation x y) /
        (16 * s 6 t ^ 3)) t := by
    refine ratio_hasDerivAt _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs
    · convert hm 1 using 1
      norm_num [g, variation]
      field_simp [hx.ne', hy.ne']
      ring
    · convert hm 2 using 1
      norm_num [g, variation]
      field_simp [hx.ne', hy.ne']
      ring
    · convert hm 3 using 1
      norm_num [g, variation]
      field_simp [hx.ne', hy.ne']
      ring
    · convert hm 4 using 1
      norm_num
      field_simp [hx.ne', hy.ne']
      ring
    · convert hm 6 using 1
      norm_num [g, variation]
      field_simp [hx.ne', hy.ne']
      ring
    · convert hm 8 using 1
      norm_num [g, variation]
      field_simp [hx.ne', hy.ne']
      ring
    · convert hm 10 using 1
      norm_num [g, variation]
      field_simp [hx.ne', hy.ne']
      ring
  change HasDerivAt (fun u => pairRatio z (a - u) (b + u))
    ((x - y) * transferPolynomial z x y / (64 * x ^ 3 * y ^ 3 * s 6 t ^ 3)) t
  convert h using 1 <;> try rfl
  change _ = ((x - y) / (4 * x ^ 3 * y ^ 3)) * transferPolynomial z x y / (16 * s 6 t ^ 3)
  ring

private def qubitForm (x y : ℝ) : ℝ :=
  x ^ 16 + 9 * x ^ 15 * y + 13 * x ^ 14 * y ^ 2 + 24 * x ^ 13 * y ^ 3 +
  16 * x ^ 12 * y ^ 4 + 57 * x ^ 11 * y ^ 5 + 53 * x ^ 10 * y ^ 6 +
  69 * x ^ 9 * y ^ 7 + 26 * x ^ 8 * y ^ 8 + 69 * x ^ 7 * y ^ 9 +
  53 * x ^ 6 * y ^ 10 + 57 * x ^ 5 * y ^ 11 + 16 * x ^ 4 * y ^ 12 +
  24 * x ^ 3 * y ^ 13 + 13 * x ^ 2 * y ^ 14 + 9 * x * y ^ 15 + y ^ 16

private theorem qubitPolynomial_pos (z : Fin 0 → ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < transferPolynomial z x y := by
  have h : transferPolynomial z x y = 4 * (x + y) * qubitForm x y := by
    simp only [transferPolynomial, quotient, traceK, traceK2, numerator, moment,
      variation, qubitForm, Fin.sum_univ_zero, add_zero, Nat.cast_zero]
    ring
  rw [h]
  unfold qubitForm
  positivity

private theorem qubitDeriv_pos (z : Fin 0 → ℝ) {a b t : ℝ}
    (hb : 0 < b + t) (hlt : b + t < a - t) :
    0 < deriv (fun u => pairRatio z (a - u) (b + u)) t := by
  have ha := hb.trans hlt
  rw [(pairRatio_hasDerivAt z ha hb).deriv]
  have hx : 0 < fourthRoot (a - t) := Real.rpow_pos_of_pos ha _
  have hy : 0 < fourthRoot (b + t) := Real.rpow_pos_of_pos hb _
  have hxy : fourthRoot (b + t) < fourthRoot (a - t) :=
    Real.rpow_lt_rpow hb.le hlt (by norm_num)
  apply div_pos (mul_pos (sub_pos.mpr hxy) (qubitPolynomial_pos z hx hy))
  simp only [moment, Fin.sum_univ_zero, add_zero]
  positivity

private theorem qubitSymmetric (z : Fin 0 → ℝ) (a b : ℝ) :
    pairRatio z a b = pairRatio z b a := by
  have hm : moment z (fourthRoot a) (fourthRoot b) =
      moment z (fourthRoot b) (fourthRoot a) := by
    funext j
    simp only [moment, add_comm (fourthRoot a ^ j) (fourthRoot b ^ j)]
  unfold pairRatio
  rw [hm]

/-- Every interior T-transform of two unequal positive masses strictly increases the ratio. -/
theorem qubit_strict_mix (z : Fin 0 → ℝ) {a b w : ℝ}
    (hb : 0 < b) (hab : b < a) (hw : 0 < w) (hw₁ : w < 1) :
    pairRatio z a b < pairRatio z ((1 - w) * a + w * b) ((1 - w) * b + w * a) := by
  have hmono : StrictMonoOn (fun t => pairRatio z (a - t) (b + t))
      (Set.Icc 0 ((a - b) / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      exact (pairRatio_hasDerivAt z (by linarith [ht.2])
        (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact qubitDeriv_pos z (by linarith [ht.1]) (by linarith [ht.2])
  have equalizing (v : ℝ) (hv : 0 < v) (hv₂ : v ≤ 1 / 2) :
      pairRatio z a b < pairRatio z ((1 - v) * a + v * b) ((1 - v) * b + v * a) := by
    have hstep : 0 < v * (a - b) := mul_pos hv (sub_pos.mpr hab)
    have hbound : v * (a - b) ≤ (a - b) / 2 := by
      linarith [mul_le_mul_of_nonneg_right hv₂ (sub_nonneg.mpr hab.le)]
    have h := hmono (show 0 ∈ Set.Icc 0 ((a - b) / 2) from ⟨le_rfl, by linarith⟩)
      (show v * (a - b) ∈ Set.Icc 0 ((a - b) / 2) from ⟨hstep.le, hbound⟩) hstep
    simpa only [sub_zero, add_zero, show a - v * (a - b) = (1 - v) * a + v * b by ring,
      show b + v * (a - b) = (1 - v) * b + v * a by ring] using h
  by_cases h : w ≤ 1 / 2
  · exact equalizing w hw h
  · have h' := equalizing (1 - w) (sub_pos.mpr hw₁) (by linarith)
    rw [qubitSymmetric z ((1 - w) * a + w * b) ((1 - w) * b + w * a)]
    convert h' using 1
    congr 1 <;> ring

end
end D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
