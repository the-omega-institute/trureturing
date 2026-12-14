/- GID: D5/S3/Analytic/Fourier/CauchyCompound/LeftJetVariation
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/LeftJetVariation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Determinant.Basic]
   utility: none
   digest: Boundary replacement and opposite-midpoint variation of the Cauchy left jets. -/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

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

private theorem mul_jet (h : ℕ) (x : ℝ) :
    x * jet h x = ((h : ℝ) + 1) * jet (h + 1) x + (h : ℝ) * (h + 1) * jet h x := by
  have hf : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
  simp only [jet]
  rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hs : (h : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem sum_quadratic (m : ℕ) :
    (∑ j : Fin m, (j.val : ℝ) * (j.val + 1)) = (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) * (j + 1))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem prod_update_col {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) (v : Fin m → ℝ) :
    (∏ i, A.updateCol j v (σ i) i) =
      v (σ j) * ∏ i ∈ Finset.univ.erase j, A (σ i) i := by
  have hupdate : (fun i => A.updateCol j v (σ i) i) =
      Function.update (fun i => A (σ i) i) j (v (σ j)) := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [hupdate, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]

-- In each Leibniz term, the row weights can be summed in permutation order.
private theorem sum_nodes_mul_det {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (nodes : Fin m → ℝ) :
    (∑ i, nodes i) * A.det = ∑ j, (A.updateCol j (fun i => nodes i * A i j)).det := by
  simp only [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ nodes, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prod_update_col, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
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
  let A := evaluation nodes
  have hsum := sum_nodes_mul_det A nodes
  have hcol (j : Fin (n + 1)) :
      (A.updateCol j (fun i => nodes i * A i j)).det =
        ((j.val : ℝ) + 1) *
          (A.updateCol j (fun i => jet (j.val + 1) (nodes i))).det +
        ((j.val : ℝ) * (j.val + 1)) * A.det := by
    have hfun : (fun i => nodes i * A i j) =
        ((j.val : ℝ) + 1) • (fun i => jet (j.val + 1) (nodes i)) +
        ((j.val : ℝ) * (j.val + 1)) • (fun i => A i j) :=
      funext fun i => mul_jet j (nodes i)
    rw [hfun, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  simp only [hcol, sum_add_distrib, ← sum_mul] at hsum
  have hboundary : (∑ j : Fin (n + 1), ((j.val : ℝ) + 1) *
        (A.updateCol j (fun i => jet (j.val + 1) (nodes i))).det) =
      ((n : ℝ) + 1) *
        (A.updateCol (Fin.last n) (fun i => jet (n + 1) (nodes i))).det := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · rfl
    · intro j _ hj
      rw [raised_det nodes j hj, mul_zero]
    · simp
  rw [hboundary, sum_quadratic, Nat.cast_succ] at hsum
  change (A.updateCol _ _).det = _ * A.det
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  calc
    _ = ((∑ i, nodes i) * A.det -
        (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - 1) / 3) * A.det) / ((n : ℝ) + 1) := by
      apply (eq_div_iff hn).2
      linear_combination -hsum
    _ = _ := by field_simp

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
  classical
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) fun j _ => h (σ j) j
  convert hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ) using 1
  simp only [Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prod_update_col]
  ring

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
