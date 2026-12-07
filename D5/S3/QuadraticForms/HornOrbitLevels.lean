/- GID: D5/S3/QuadraticForms/HornOrbitLevels
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/HornOrbitLevels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational scalings on the unshifted Horn orbit attain every positive Parrilo SOS level. -/

import D5.S3.QuadraticForms.ParriloHierarchy
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Order.Monotone

/-! Shen–Zhong, arXiv:2608.27743v1, Section 15, first question, and
Gulati–Nechita–Park, arXiv:2509.15201v4, Question 8.21.
The weighted Horn certificate is the Laurent–Vargas and Schweighofer–Vargas
level-one construction in negative-cycle coordinates. Boundedness at a fixed
level uses the Reznick and Dickinson–Dür–Gijben–Hildebrand scaling argument. -/

open scoped BigOperators
open MvPolynomial Matrix
open Filter

namespace D5.S3.QuadraticForms.HornOrbitLevels

open ParriloHierarchy
open private finite_squares sum_squares_zero from D5.S3.QuadraticForms.HomogeneousSOS
open private expand_homogeneous from D5.S3.QuadraticForms.HomogeneousSOS
open private homogeneous_eq_form from D5.S3.QuadraticForms.HomogeneousSOSGram
open private liftedForm_homogeneous from D5.S3.QuadraticForms.ParriloHierarchy

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev P (L : Type*) := MvPolynomial L ℝ

variable {L : Type*}

private lemma sos_map {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) {p : A} (hp : IsSumSq p) : IsSumSq (f p) := by
  obtain ⟨m, q, rfl⟩ := finite_squares hp
  simpa only [map_sum, map_mul] using IsSumSq.sum_mul_self Finset.univ (fun i : Fin m => f (q i))

private lemma sos_C {a : ℝ} (ha : 0 ≤ a) : IsSumSq (C a : P L) := by
  simpa only [← map_mul, Real.mul_self_sqrt ha] using
    IsSumSq.mul_self (C (Real.sqrt a) : P L)

private lemma sos_pow {p : P L} (hp : IsSumSq p) (k : ℕ) : IsSumSq (p ^ k) :=
  Subsemiring.mem_sumSq.mp (pow_mem (Subsemiring.mem_sumSq.mpr hp) k)

private lemma sos_pow_sub_pow {a b : P L}
    (ha : IsSumSq a) (hb : IsSumSq b) (hab : IsSumSq (a - b)) (m : ℕ) :
    IsSumSq (a ^ m - b ^ m) := by
  induction m with
  | zero => simp only [pow_zero, sub_self]; exact IsSumSq.zero
  | succ m ih =>
    have he : a ^ (m+1) - b ^ (m+1) = a ^ m * (a-b) + (a ^ m - b ^ m) * b := by
      rw [pow_succ a m, pow_succ b m]
      ring
    rw [he]
    exact ((sos_pow ha m).mul hab).add (ih.mul hb)

section Finite
variable [Fintype L]

private def varSum : P L := ∑ i, X i
private def matrixForm (M : Matrix L L ℝ) : P L :=
  ∑ i, ∑ j, C (M i j) * X i * X j
private lemma liftedForm_eq (r : ℕ) (M : Matrix L L ℝ) :
    liftedForm r M = (varSum : P L) ^ r * matrixForm M := rfl

private lemma matrixForm_homogeneous (M : Matrix L L ℝ) : (matrixForm M).IsHomogeneous 2 := by
  classical
  simpa only [liftedForm_eq, pow_zero, one_mul, Nat.zero_add] using liftedForm_homogeneous 0 M

private lemma sos_expand_linearForm (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) :
    IsSumSq (expand 2 (∑ j, C (w j) * X j : P L)) := by
  simp only [map_sum, map_mul, expand_C, expand_X, pow_two]
  exact IsSumSq.sum fun j _ => (sos_C (hw j)).mul (IsSumSq.mul_self (X j))
private lemma sos_expand_varSum : IsSumSq (expand 2 (varSum : P L)) := by
  simpa only [map_one, one_mul, varSum] using
    sos_expand_linearForm (fun _ : L => 1) (fun _ => zero_le_one)

private lemma K_step (r : ℕ) : K (L := L) r ⊆ K (r + 1) := by
  intro M hM
  refine ⟨hM.1, ?_⟩
  change IsSumSq (expand 2 (liftedForm (r + 1) M))
  rw [liftedForm_eq, pow_succ', mul_assoc, map_mul]
  exact sos_expand_varSum.mul (by simpa only [polynomial, liftedForm_eq] using hM.2)
end Finite

private def diagonalScale (w : L → ℝ) (M : Matrix L L ℝ) : Matrix L L ℝ :=
  fun a b => w a * M a b * w b
private def coordinate [DecidableEq L] (i : L) (q : ℝ) (j : L) : ℝ := if j = i then q else 1
private lemma diagonalScale_symm (w : L → ℝ) {M : Matrix L L ℝ} (hM : M.IsSymm) :
    (diagonalScale w M).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  change w b * M b a * w a = w a * M a b * w b
  rw [hM.apply a b]
  ring
private lemma diagonalScale_comp (v w : L → ℝ) (M : Matrix L L ℝ) :
    diagonalScale v (diagonalScale w M) = diagonalScale (fun j => v j * w j) M := by
  ext a b
  simp only [diagonalScale]
  ring
private lemma coordinate_mul [DecidableEq L] (i : L) (p q : ℝ) :
    (fun j => coordinate i p j * coordinate i q j) = coordinate i (p * q) := by
  funext j
  by_cases hj : j = i <;> simp [coordinate, hj]

private lemma substitute_diagonal [Fintype L] (w : L → ℝ) (M : Matrix L L ℝ) (r : ℕ) :
    (bind₁ (fun j => C (w j) * X j) : P L →ₐ[ℝ] P L) (polynomial r M) =
      expand 2 ((∑ j, C (w j ^ 2) * X j) ^ r *
        matrixForm (diagonalScale (fun j => w j ^ 2) M)) := by
  let f : P L →ₐ[ℝ] P L := bind₁ (fun j => C (w j) * X j)
  let g : P L →ₐ[ℝ] P L := bind₁ (fun j => C (w j ^ 2) * X j)
  have hc : f.comp (expand 2) = (expand 2).comp g := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [f, g, AlgHom.comp_apply, expand_X, map_pow, bind₁_X_right,
      expand_C, map_mul, mul_pow]
  have hF : g (matrixForm M) = matrixForm (diagonalScale (fun j => w j ^ 2) M) := by
    simp only [g, matrixForm, diagonalScale, map_sum, map_mul, bind₁_X_right, bind₁_C_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  change (f.comp (expand 2)) (liftedForm r M) = _
  rw [hc, AlgHom.comp_apply, liftedForm_eq, map_mul, map_pow, hF]
  simp only [g, varSum, map_sum, bind₁_X_right]

private lemma bind_zero_coordinate_eq_mod [DecidableEq L] (i : L) (p : P L) :
    bind₁ (fun j => if j = i then 0 else X j) p =
      p.modMonomial (Finsupp.single i 1) := by
  have hmon (a : L →₀ ℕ) (b : ℝ) :
      bind₁ (fun j => if j = i then 0 else X j) (monomial a b : P L) =
        if i ∈ a.support then 0 else monomial a b := by
    rw [bind₁_monomial]
    split_ifs with hi
    · have hz : ((if i = i then 0 else X i : P L)) ^ a i = 0 := by
        rw [ite_eq_left rfl]
        exact zero_pow (Finsupp.mem_support_iff.mp hi)
      rw [Finset.prod_eq_zero hi hz, mul_zero]
    · rw [monomial_eq]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j ≠ i := fun e => hi (e ▸ hj)
      simp [hj']
  induction p using MvPolynomial.induction_on' with
  | monomial a b =>
    rw [hmon]
    ext c
    by_cases hc : Finsupp.single i 1 ≤ c
    · rw [coeff_modMonomial_of_le _ hc]
      by_cases hi : i ∈ a.support
      · simp [hi]
      · rw [ite_eq_right hi, coeff_monomial, ite_eq_right]
        intro he
        subst c
        exact hi (Finsupp.mem_support_iff.mpr
          (Nat.one_le_iff_ne_zero.mp (Finsupp.single_le_iff.mp hc)))
    · rw [coeff_modMonomial_of_not_le _ hc]
      by_cases hi : i ∈ a.support
      · rw [ite_eq_left hi, coeff_monomial, ite_eq_right]
        · simp
        · intro he
          subst c
          exact hc (Finsupp.single_le_iff.mpr
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
      · rw [ite_eq_right hi]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext a
    by_cases ha : Finsupp.single i 1 ≤ a <;>
      simp [ha]

private lemma sos_cancel_X_sq (i : L) {p : P L} (hp : IsSumSq (X i ^ 2 * p)) : IsSumSq p := by
  classical
  obtain ⟨m, f, hf⟩ := finite_squares hp
  let drop : P L →ₐ[ℝ] P L := bind₁ (fun j => if j = i then 0 else X j)
  have hzero : (∑ j, drop (f j) * drop (f j)) = 0 := by
    simpa only [drop, map_mul, map_pow, map_sum, bind₁_X_right, ite_true,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using (congrArg drop hf).symm
  have hdiv (j : Fin m) : X i ∣ f j := by
    rw [X_dvd_iff_modMonomial_eq_zero, ← bind_zero_coordinate_eq_mod]
    exact sum_squares_zero _ hzero j
  choose g hg using hdiv
  have he : X i ^ 2 * p = X i ^ 2 * ∑ j, g j * g j := by
    rw [hf, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hg j]
    ring
  rw [mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero i)) he]
  exact IsSumSq.sum_mul_self Finset.univ _

private lemma sos_cancel_X_pow (i : L) (r : ℕ) {p : P L}
    (hp : IsSumSq ((X i ^ 2) ^ r * p)) : IsSumSq p := by
  induction r with
  | zero => simpa only [pow_zero, one_mul] using hp
  | succ r ih =>
    apply ih
    apply sos_cancel_X_sq i
    simpa only [pow_succ', mul_assoc] using hp

private lemma continuous_coeff_power_mul (A B F : P L) (r : ℕ) (a : L →₀ ℕ) :
    Continuous (fun t : ℝ => ((A + C t * B)^r * F).coeff a) := by
  classical
  induction r generalizing a with
  | zero => simpa only [pow_zero, one_mul] using continuous_const
  | succ r ih =>
    have he (t : ℝ) : ((A + C t * B)^(r+1) * F).coeff a =
        ∑ uv ∈ Finset.antidiagonal a, (A.coeff uv.1 + t * B.coeff uv.1) *
          (((A + C t * B)^r * F).coeff uv.2) := by
      rw [pow_succ', mul_assoc, coeff_mul]
      apply Finset.sum_congr rfl
      intro uv _
      congr 1
      change ((A + C t * B).coeff uv.1) = _
      calc
        _ = A.coeff uv.1 + (C t * B).coeff uv.1 := by rfl
        _ = _ := by rw [coeff_C_mul]
    simp_rw [he]
    exact continuous_finsetSum _ fun uv _ =>
      (continuous_const.add (continuous_id.mul continuous_const)).mul (ih uv.2)

/-- The five-cycle Horn matrix with negative entries on cycle edges. -/
def hornMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if i + 1 = j ∨ j + 1 = i then -1 else 1

/-- Congruence of the Horn matrix by the diagonal with first entry the inverse parameter. -/
def hornOrbit (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonalScale (coordinate 0 (t⁻¹)) hornMatrix

private def cycleSum {R : Type*} [AddCommMonoid R] (y : Fin 5 → R) : R := ∑ i, y i
private def cycleEdges {R : Type*} [NonUnitalNonAssocSemiring R] (y : Fin 5 → R) : R :=
  ∑ i, y i * y (i + 1)

private lemma exponent_split_one (a : L →₀ ℕ) (ha : 0 < a.degree) :
    ∃ i b, a = Finsupp.single i 1 + b := by
  have hne : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨b, hb⟩ := exists_add_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  exact ⟨i, b, hb⟩

private lemma eval_quadratic_add_sub [Finite L]
    (p : P L) (hp : p.IsHomogeneous 2) (x y : L → ℝ) :
    eval (x+y) p + eval (x-y) p = 2 * (eval x p + eval y p) := by
  classical
  letI := Fintype.ofFinite L
  rw [homogeneous_eq_form _ _ hp]
  simp only [HomogeneousSOSGram.form, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨i, b, hab⟩ := exponent_split_one a.val (by rw [a.property]; decide)
  have hb : b.degree = 1 := by
    have hh := congrArg Finsupp.degree hab
    simp only [a.property, map_add, Finsupp.degree_single] at hh
    omega
  obtain ⟨j, c, hbc⟩ := exponent_split_one b (by rw [hb]; decide)
  have hc : c = 0 := (Finsupp.degree_eq_zero_iff c).mp (by
    have hh := congrArg Finsupp.degree hbc
    simp only [hb, map_add, Finsupp.degree_single] at hh
    omega)
  rw [hbc, hc, add_zero] at hab
  have hmon : monomial a.val (p.coeff a.val) = C (p.coeff a.val) * (X i * X j) := by
    rw [hab]
    simp only [X, monomial_mul_monomial, mul_one, C_mul_monomial]
  simp only [hmon, map_mul, eval_C, eval_X, Pi.add_apply, Pi.sub_apply]
  ring
private def basisPoint (i : Fin 5) (j : Fin 5) : ℝ := if j = i then 1 else 0

private def hornForm : P (Fin 5) := expand 2 (matrixForm hornMatrix)

private lemma horn_liftedForm :
    matrixForm hornMatrix = cycleSum X ^ 2 - 4 * cycleEdges X := by
  norm_num +decide [matrixForm, hornMatrix, cycleSum, cycleEdges, Fin.sum_univ_succ,
    Fin.isValue, C_neg, C_1]
  ring

private lemma hornForm_not_sos : ¬ IsSumSq hornForm := by
  intro hsos
  let g : P (Fin 5) := expand 2 (cycleSum X ^ 2 - 4 * cycleEdges X)
  have hg : IsSumSq g := by simpa only [hornForm, horn_liftedForm] using hsos
  have hbase : (cycleSum (X : Fin 5 → P (Fin 5)) ^ 2 - 4 * cycleEdges X).IsHomogeneous 2 := by
    rw [← horn_liftedForm]
    exact matrixForm_homogeneous hornMatrix
  have hhom : g.IsHomogeneous (2 * 2) := expand_homogeneous _ _ hbase
  obtain ⟨m, f, hf, he⟩ := (HomogeneousSOS.homogeneous_sos_iff g 2 hhom).mp hg
  have hzero (x : Fin 5 → ℝ) (hz : eval x g = 0) (j : Fin m) : eval x (f j) = 0 := by
    rw [he, map_sum] at hz
    simp only [map_mul] at hz
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_self_nonneg (eval x (f k)))).mp hz j (Finset.mem_univ _))
  have hedge (i : Fin 5) :
      eval (basisPoint i + basisPoint (i+1)) g = 0 ∧
      eval (basisPoint i - basisPoint (i+1)) g = 0 := by
    fin_cases i <;>
      norm_num +decide [g, cycleSum, cycleEdges, Fin.sum_univ_succ, Fin.isValue, basisPoint,
        Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  have halt (j : Fin m) (i : Fin 5) :
      eval (basisPoint i) (f j) + eval (basisPoint (i+1)) (f j) = 0 := by
    have hq := eval_quadratic_add_sub (f j) (hf j) (basisPoint i) (basisPoint (i+1))
    rw [hzero _ (hedge i).1 j, hzero _ (hedge i).2 j] at hq
    linarith
  have haxis (j : Fin m) : eval (basisPoint 0) (f j) = 0 := by
    let a (i : Fin 5) := eval (basisPoint i) (f j)
    have h₀ : a 0 + a 1 = 0 := halt j 0
    have h₁ : a 1 + a 2 = 0 := halt j 1
    have h₂ : a 2 + a 3 = 0 := halt j 2
    have h₃ : a 3 + a 4 = 0 := halt j 3
    have h₄ : a 4 + a 0 = 0 := halt j 4
    change a 0 = 0
    linarith
  have hdiag : eval (basisPoint 0) g = 1 := by
    norm_num +decide [g, cycleSum, cycleEdges, Fin.sum_univ_succ, Fin.isValue,
      basisPoint, Pi.pow_apply]
  rw [he, map_sum] at hdiag
  simp only [map_mul, haxis, mul_zero, Finset.sum_const_zero, zero_ne_one] at hdiag


private def firstSquare : P (Fin 5) := X 0 ^ 2
private def otherSquares : P (Fin 5) := expand 2 (∑ j ∈ Finset.univ.erase (0 : Fin 5), X j)
private def squareSum : P (Fin 5) := expand 2 varSum
private def multiplier (t : ℝ) : P (Fin 5) := squareSum + C (t-1) * firstSquare

private lemma squareSum_split : squareSum = firstSquare + otherSquares := by
  rw [add_comm firstSquare otherSquares]
  simpa only [squareSum, varSum, otherSquares, firstSquare, map_sum, expand_X] using
    (Finset.sum_erase_add Finset.univ (fun j : Fin 5 => (X j : P (Fin 5))^2)
      (Finset.mem_univ 0)).symm

private lemma firstSquare_sos : IsSumSq firstSquare := by
  simpa only [firstSquare, pow_two] using IsSumSq.mul_self (X 0 : P (Fin 5))

private lemma otherSquares_sos : IsSumSq otherSquares := by
  simp only [otherSquares, map_sum, expand_X]
  exact IsSumSq.sum_sq _ _

private lemma multiplier_sos {t : ℝ} (ht : 1 ≤ t) : IsSumSq (multiplier t) :=
  sos_expand_varSum.add ((sos_C (sub_nonneg.mpr ht)).mul firstSquare_sos)

private lemma expand_coordinate (t : ℝ) :
    expand 2 (∑ j : Fin 5, C (coordinate 0 t j) * X j) = multiplier t := by
  simp only [map_sum, map_mul, expand_X, expand_C]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 5))]
  have h :
      (∑ j ∈ Finset.univ.erase (0 : Fin 5), C (coordinate 0 t j) * (X j)^2) =
        otherSquares := by
    simp only [otherSquares, map_sum, expand_X]
    exact Finset.sum_congr rfl fun j hj => by simp [coordinate, (Finset.mem_erase.mp hj).1]
  rw [h, multiplier, squareSum_split]
  simp only [coordinate, map_sub, map_one, sub_mul, one_mul]
  change otherSquares + C t * firstSquare = _
  ring

private lemma hornMatrix_symm : hornMatrix.IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    change (if j+1 = i ∨ i+1 = j then (-1 : ℝ) else 1) =
      (if i+1 = j ∨ j+1 = i then -1 else 1)
    exact ite_congr (propext or_comm) (fun _ => rfl) (fun _ => rfl)

private lemma orbit_iff (r : ℕ) {t : ℝ} (ht : 0 < t) :
    hornOrbit t ∈ K r ↔ IsSumSq (multiplier t ^ r * hornForm) := by
  let d := coordinate (0 : Fin 5) t
  let e := coordinate (0 : Fin 5) (t⁻¹)
  let u : Fin 5 → ℝ := fun j => Real.sqrt (d j)
  let v : Fin 5 → ℝ := fun j => Real.sqrt (e j)
  have hd (j : Fin 5) : 0 ≤ d j := by by_cases hj : j = 0 <;> simp [d, coordinate, hj, ht.le]
  have hu (j : Fin 5) : u j ^ 2 = d j := Real.sq_sqrt (hd j)
  have hcancel : diagonalScale d (hornOrbit t) = hornMatrix := by
    change diagonalScale d (diagonalScale e hornMatrix) = hornMatrix
    rw [diagonalScale_comp]
    simp only [d, e, coordinate_mul, mul_inv_cancel₀ ht.ne']
    ext j k
    simp [diagonalScale, coordinate]
  let forward : P (Fin 5) →ₐ[ℝ] P (Fin 5) := bind₁ (fun j => C (u j) * X j)
  let backward : P (Fin 5) →ₐ[ℝ] P (Fin 5) := bind₁ (fun j => C (v j) * X j)
  have hsubst : forward (polynomial r (hornOrbit t)) = multiplier t ^ r * hornForm := by
    change bind₁ (fun j => C (u j) * X j) (polynomial r (hornOrbit t)) = _
    rw [substitute_diagonal]
    simp only [hu, hcancel, map_mul, map_pow]
    change (expand 2 (∑ j, C (coordinate 0 t j) * X j))^r * hornForm = _
    rw [expand_coordinate]
  constructor
  · intro h
    rw [← hsubst]
    exact sos_map forward.toRingHom h.2
  · intro h
    have hw (j : Fin 5) : u j * v j = 1 := by
      have hd_e : d j * e j = 1 := by
        by_cases hj : j = 0 <;> simp [d, e, coordinate, hj, ht.ne']
      change Real.sqrt (d j) * Real.sqrt (e j) = 1
      rw [← Real.sqrt_mul (hd j), hd_e, Real.sqrt_one]
    have hinv : backward.comp forward = AlgHom.id ℝ (P (Fin 5)) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [forward, backward, AlgHom.comp_apply, bind₁_X_right, bind₁_C_right,
        map_mul, AlgHom.id_apply]
      rw [← mul_assoc, ← map_mul, hw, map_one, one_mul]
    refine ⟨diagonalScale_symm e hornMatrix_symm, ?_⟩
    rw [← hsubst] at h
    have hh := sos_map backward.toRingHom h
    change IsSumSq ((backward.comp forward) (polynomial r (hornOrbit t))) at hh
    simpa only [hinv, AlgHom.id_apply] using hh

/-- The weighted Horn identity in negative-cycle coordinates, as in the
Laurent–Vargas level-one characterization and Schweighofer–Vargas Lemma 33. -/
private lemma weighted_horn_identity (a : Fin 5 → ℝ) (y : Fin 5 → P (Fin 5)) :
    (∑ i, C (a i) * y i) * (cycleSum y ^ 2 - 4 * cycleEdges y) =
      (∑ i, C (a i) * y i * (cycleSum y - 2 * (y (i-1) + y (i+1)))^2) +
      ∑ i, (C (a (i + 2)) + C (a (i + 3)) - C (a i)) *
        (4 * y i * y (i + 2) * y (i + 3)) := by
  norm_num [cycleSum, cycleEdges, Fin.sum_univ_succ, Fin.isValue, Fin.add_def, Fin.sub_def]
  ring

private lemma weighted_horn_sos (a : Fin 5 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hweights : ∀ i, 0 ≤ a (i + 2) + a (i + 3) - a i) :
    IsSumSq (expand 2 (∑ i, C (a i) * X i) * hornForm) := by
  rw [hornForm, horn_liftedForm, ← map_mul, weighted_horn_identity]
  simp only [map_add, map_sub, map_sum, map_mul, expand_C, expand_X, map_ofNat, pow_two]
  refine (IsSumSq.sum fun i _ => ?_).add (IsSumSq.sum fun i _ => ?_)
  · exact ((sos_C (ha i)).mul (IsSumSq.mul_self _)).mul (IsSumSq.mul_self _)
  · rw [← C_add, ← C_sub]
    exact (sos_C (hweights i)).mul
      ((((IsSumSq.natCast 4).mul (IsSumSq.mul_self _)).mul
        (IsSumSq.mul_self _)).mul (IsSumSq.mul_self _))

private lemma squareSum_horn_sos : IsSumSq (squareSum * hornForm) := by
  simpa only [squareSum, varSum, map_one, one_mul] using
    weighted_horn_sos (fun _ => 1) (fun _ => zero_le_one) (by norm_num)

private lemma squareSum_add_first_horn_sos : IsSumSq ((squareSum + firstSquare) * hornForm) := by
  have hs : multiplier 2 = squareSum + firstSquare := by
    norm_num [multiplier, map_one]
  rw [← hs, ← expand_coordinate]
  apply weighted_horn_sos
  · intro i
    fin_cases i <;> norm_num +decide [coordinate, Fin.isValue]
  · intro i
    fin_cases i <;> norm_num +decide [coordinate, Fin.isValue, Fin.add_def]

private lemma sos_mul_sub_mul {a b c d : P L}
    (ha : IsSumSq a) (hd : IsSumSq d) (hac : IsSumSq (a - c)) (hbd : IsSumSq (b - d)) :
    IsSumSq (a*b-c*d) := by
  rw [show a * b-c * d = a * (b - d)+(a - c)*d by ring]
  exact (ha.mul hbd).add (hac.mul hd)

private lemma multiplier_sub_squareSum_sos {t : ℝ} (ht : 1 ≤ t) :
    IsSumSq (multiplier t - squareSum) := by
  rw [multiplier, add_sub_cancel_left]
  exact (sos_C (sub_nonneg.mpr ht)).mul firstSquare_sos

private lemma upper_multiplier_difference_sos {t u : ℝ} (htu : t ≤ u) (hu : 1 ≤ u) :
    IsSumSq (C u * squareSum - multiplier t) := by
  have he : C u * squareSum - multiplier t =
      C (u-t) * firstSquare + C (u-1) * otherSquares := by
    simp only [multiplier, squareSum_split, C_sub, map_one]
    ring
  rw [he]
  exact ((sos_C (sub_nonneg.mpr htu)).mul firstSquare_sos).add
    ((sos_C (sub_nonneg.mpr hu)).mul otherSquares_sos)

/-- A one-coordinate increase preserves the Horn certificate after one extra multiplier. -/
private lemma enlarge {r : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (h : IsSumSq (multiplier t ^ r * hornForm)) :
    ∃ u > t, IsSumSq (multiplier u ^ (r+1) * hornForm) := by
  let delta : ℝ := (((r : ℝ)+1) * (t + 1)^r)⁻¹
  let u := t + delta
  let A := multiplier t
  let B := multiplier u
  let Q : P (Fin 5) := ∑ k ∈ Finset.range (r + 1), B ^ k * A ^ (r-k)
  let kappa : ℝ := ((r : ℝ)+1) * u ^ r
  have hbase : 1 ≤ t + 1 := by linarith
  have hr : (1 : ℝ) ≤ (r : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hden : 1 ≤ ((r : ℝ)+1) * (t + 1)^r :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hbase)
  have hden_pos : 0 < ((r : ℝ)+1) * (t + 1)^r := zero_lt_one.trans_le hden
  have hdelta : 0 < delta := inv_pos.mpr hden_pos
  have hdelta_le : delta ≤ 1 := inv_le_one_of_one_le₀ hden
  have htu : t ≤ u := le_add_of_nonneg_right hdelta.le
  have hu : 1 ≤ u := ht.trans htu
  have hdelta_kappa : delta * kappa ≤ 1 := by
    have hpow : u^r ≤ (t+1)^r :=
      pow_le_pow_left₀ (zero_le_one.trans hu) (by dsimp [u]; linarith) r
    have hmul : kappa ≤ ((r : ℝ)+1) * (t+1)^r :=
      mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hr)
    calc
      delta * kappa ≤ delta * (((r : ℝ)+1) * (t+1)^r) :=
        mul_le_mul_of_nonneg_left hmul hdelta.le
      _ = 1 := inv_mul_cancel₀ hden_pos.ne'
  have hA : IsSumSq A := multiplier_sos ht
  have hB : IsSumSq B := multiplier_sos hu
  have hQ : IsSumSq Q :=
    IsSumSq.sum fun k _ => (sos_pow hB k).mul (sos_pow hA (r-k))
  have hupper : IsSumSq (C u * squareSum) :=
    (sos_C (zero_le_one.trans hu)).mul sos_expand_varSum
  have hQA : IsSumSq (C kappa * squareSum ^ r - Q) := by
    have he : C kappa * squareSum^r - Q =
        ∑ k ∈ Finset.range (r+1), ((C u * squareSum)^k *
          (C u * squareSum)^(r-k) - B^k * A^(r-k)) := by
      have hsum : (∑ k ∈ Finset.range (r+1),
          (C u * squareSum)^k * (C u * squareSum)^(r-k)) = C kappa * squareSum^r := by
        calc
          _ = ∑ _k ∈ Finset.range (r+1), (C u * squareSum)^r := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
          _ = _ := by
            have hcast : ((r+1 : ℕ) : P (Fin 5)) = C ((r : ℝ)+1) := by
              simpa only [Nat.cast_add, Nat.cast_one] using
                (C_eq_coe_nat (σ := Fin 5) (R := ℝ) (r+1)).symm
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
              hcast, kappa, C_mul, C_pow]
            ring
      change C kappa * squareSum^r - (∑ k ∈ Finset.range (r+1), B^k * A^(r-k)) = _
      rw [Finset.sum_sub_distrib, hsum]
    rw [he]
    exact IsSumSq.sum fun k _ => sos_mul_sub_mul (sos_pow hupper k) (sos_pow hA (r-k))
      (sos_pow_sub_pow hupper hB (upper_multiplier_difference_sos le_rfl hu) k)
      (sos_pow_sub_pow hupper hA (upper_multiplier_difference_sos htu hu) (r-k))
  have hmiddle : IsSumSq (A ^ r - C delta * Q) := by
    have he : A^r - C delta * Q = (A^r-squareSum^r) +
        C (1-delta*kappa)*squareSum^r + C delta*(C kappa*squareSum^r-Q) := by
      rw [C_sub, C_mul, map_one]
      ring
    rw [he]
    exact ((sos_pow_sub_pow hA sos_expand_varSum (multiplier_sub_squareSum_sos ht) r).add
      ((sos_C (sub_nonneg.mpr hdelta_kappa)).mul (sos_pow sos_expand_varSum r))).add
      ((sos_C hdelta.le).mul hQA)
  have hdiff : B - A = C delta * firstSquare := by
    change multiplier u - multiplier t = _
    have he : u-1 = (t-1)+delta := by dsimp [u]; ring
    simp only [multiplier, he, C_add]
    ring
  have hgeom : Q * (B-A) = B ^ (r + 1)-A ^ (r + 1) := by
    simpa only [Q, Nat.add_sub_cancel] using geom_sum₂_mul B A (r+1)
  have he : B ^ (r + 1)*hornForm =
      (C (t-1)*firstSquare)*(A^r*hornForm) +
      (A^r-C delta*Q)*(squareSum*hornForm) + (C delta*Q)*((squareSum+firstSquare)*hornForm) := by
    have hstep : B^(r+1) = A^(r+1) + Q*(C delta*firstSquare) := by
      rw [hdiff] at hgeom
      rw [hgeom]
      ring
    have hA_succ : A^(r+1) = A^r * (squareSum + C (t-1)*firstSquare) := pow_succ A r
    rw [hstep, hA_succ]
    ring
  refine ⟨u, lt_add_of_pos_right t hdelta, ?_⟩
  change IsSumSq (B ^ (r + 1)*hornForm)
  rw [he]
  exact ((((sos_C (sub_nonneg.mpr ht)).mul firstSquare_sos).mul h).add
    (hmiddle.mul squareSum_horn_sos)).add
    (((sos_C hdelta.le).mul hQ).mul squareSum_add_first_horn_sos)

private def parameters (r : ℕ) : Set ℝ :=
  {t | 1 ≤ t ∧ IsSumSq (multiplier t ^ r * hornForm)}

private lemma parameters_one {r : ℕ} (hr : 1 ≤ r) : (1 : ℝ) ∈ parameters r := by
  refine ⟨le_rfl, ?_⟩
  have he : multiplier 1 = squareSum := by simp [multiplier]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [he, pow_succ, mul_assoc]
  exact (sos_pow sos_expand_varSum k).mul squareSum_horn_sos

private lemma parameters_downward {r : ℕ} {t u : ℝ}
    (ht : t ∈ parameters r) (hu : 1 ≤ u) (hut : u ≤ t) :
    u ∈ parameters r := by
  refine ⟨hu, ?_⟩
  rcases lt_or_eq_of_le ht.1 with ht' | ht'
  · let a : ℝ := (u-1)/(t-1)
    have hden : 0 < t-1 := sub_pos.mpr ht'
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) hden.le
    have ha' : a ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hut 1)
    let A := C a * multiplier t
    let B := multiplier u
    have hd : B - A = C (1-a) * squareSum := by
      have hval : a * (t-1) = u-1 := div_mul_cancel₀ _ hden.ne'
      change multiplier u - C a * multiplier t = _
      simp only [multiplier, C_sub (Fin 5) 1 a, map_one]
      calc
        _ = (1-C a)*squareSum + (C (u-1) - C a * C (t-1))*firstSquare := by ring
        _ = _ := by simp only [← C_mul, hval, sub_self, zero_mul, add_zero]
    let Q : P (Fin 5) := ∑ k ∈ Finset.range r, B^k * A^(r-1-k)
    have hA : IsSumSq A := (sos_C ha).mul (multiplier_sos ht.1)
    have hB : IsSumSq B := multiplier_sos hu
    have hQ : IsSumSq Q :=
      IsSumSq.sum fun k _ => (sos_pow hB k).mul (sos_pow hA (r-1-k))
    have hgeom : Q * (B-A) = B^r-A^r := geom_sum₂_mul B A r
    have he : B^r * hornForm =
        A^r * hornForm + (Q*C (1-a))*(squareSum*hornForm) := by
      have hg : Q*(C (1-a)*squareSum) = B^r-A^r := by simpa only [hd] using hgeom
      calc
        _ = (A^r + (B^r-A^r))*hornForm := by ring
        _ = _ := by rw [← hg]; ring
    have hAt : IsSumSq (A^r * hornForm) := by
      change IsSumSq ((C a * multiplier t)^r * hornForm)
      rw [mul_pow, mul_assoc]
      exact (sos_pow (sos_C ha) r).mul ht.2
    change IsSumSq (B^r * hornForm)
    rw [he]
    exact hAt.add ((hQ.mul (sos_C (sub_nonneg.mpr ha'))).mul squareSum_horn_sos)
  · have he : u = t := by linarith
    simpa only [he] using ht.2

private lemma continuousSosSet (A B : P (Fin 5)) (r : ℕ)
    (hA : A.IsHomogeneous 2) (hB : B.IsHomogeneous 2) :
    IsClosed {z : ℝ | IsSumSq ((A + C z * B)^r * hornForm)} := by
  let v (z : ℝ) (a : HomogeneousSOSGram.Exponent (Fin 5) (2 * (r + 2))) :=
    ((A + C z * B)^r * hornForm).coeff a.val
  have hhom (z : ℝ) : ((A + C z * B)^r * hornForm).IsHomogeneous (2 * (r + 2)) := by
    have hf : hornForm.IsHomogeneous 4 :=
      expand_homogeneous _ _ (matrixForm_homogeneous hornMatrix)
    have hh := ((hA.add (hB.C_mul z)).pow r).mul hf
    have hd : 2*r+4 = 2*(r+2) := by omega
    simpa only [hd] using hh
  have hreconstruct (z : ℝ) : (A + C z * B)^r * hornForm =
      HomogeneousSOSGram.form (2*(r+2)) (v z) :=
    homogeneous_eq_form _ _ (hhom z)
  have hc : Continuous v := continuous_pi fun a => continuous_coeff_power_mul A B hornForm r a.val
  have he : {z : ℝ | IsSumSq ((A + C z * B)^r * hornForm)} =
      v ⁻¹' HomogeneousSOSGram.sosCoefficients (r+2) := by
    ext z
    change IsSumSq ((A+C z*B)^r * hornForm) ↔
      IsSumSq (HomogeneousSOSGram.form (2*(r+2)) (v z))
    rw [hreconstruct]
  rw [he]
  exact (HomogeneousSOSGram.sosCoefficients_closed (r + 2)).preimage hc

private lemma squareSum_homogeneous : squareSum.IsHomogeneous 2 := by
  refine expand_homogeneous _ 1 ?_
  exact IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_X ℝ _)

private lemma firstSquare_homogeneous : firstSquare.IsHomogeneous 2 :=
  isHomogeneous_X_pow (R := ℝ) (0 : Fin 5) 2

private lemma otherSquares_homogeneous : otherSquares.IsHomogeneous 2 := by
  refine expand_homogeneous _ 1 ?_
  exact IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_X ℝ _)

private lemma parameters_closed (r : ℕ) : IsClosed (parameters r) := by
  have hs := continuousSosSet squareSum firstSquare r squareSum_homogeneous firstSquare_homogeneous
  have hsub : Continuous (fun t : ℝ => t-1) := continuous_id.sub continuous_const
  change IsClosed (Set.Ici (1 : ℝ) ∩
    (fun t : ℝ => t-1) ⁻¹' {z : ℝ | IsSumSq ((squareSum+C z*firstSquare)^r*hornForm)})
  exact isClosed_Ici.inter (hs.preimage hsub)

private lemma parameters_bddAbove (r : ℕ) : BddAbove (parameters r) := by
  by_contra h
  choose t hmem hlt using not_bddAbove_iff.mp h
  have ht : Tendsto t atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun x hx => hx.trans (hlt x).le
  have hinv : Tendsto (fun x : ℝ => (t x)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ht
  have hc := continuousSosSet firstSquare otherSquares r
    firstSquare_homogeneous otherSquares_homogeneous
  have hnormalized (x : ℝ) :
      IsSumSq ((firstSquare + C ((t x)⁻¹) * otherSquares) ^ r * hornForm) := by
    have htx : 0 < t x := zero_lt_one.trans_le (hmem x).1
    have he : C ((t x)⁻¹) * multiplier (t x) = firstSquare + C ((t x)⁻¹) * otherSquares := by
      have hmult : multiplier (t x) = C (t x) * firstSquare + otherSquares := by
        rw [multiplier, squareSum_split, C_sub, map_one]
        ring
      rw [hmult, mul_add, ← mul_assoc (C ((t x)⁻¹)) (C (t x)),
        ← C_mul, inv_mul_cancel₀ htx.ne', map_one, one_mul]
    rw [← he, mul_pow, mul_assoc]
    exact (sos_pow (sos_C (inv_nonneg.mpr htx.le)) r).mul (hmem x).2
  have hlim : (0 : ℝ) ∈ {z : ℝ | IsSumSq ((firstSquare + C z * otherSquares)^r * hornForm)} :=
    hc.mem_of_tendsto hinv (Eventually.of_forall fun x => hnormalized x)
  have hf : IsSumSq ((X (0 : Fin 5)^2) ^ r * hornForm) := by
    simpa only [Set.mem_ofPred_eq, firstSquare, map_zero, zero_mul, add_zero] using hlim
  exact hornForm_not_sos (sos_cancel_X_pow 0 r hf)

private lemma threshold_mem {r : ℕ} (hr : 1 ≤ r) : sSup (parameters r) ∈ parameters r :=
  (parameters_closed r).csSup_mem ⟨1, parameters_one hr⟩ (parameters_bddAbove r)

private lemma threshold_lt {r : ℕ} (hr : 1 ≤ r) :
    sSup (parameters r) < sSup (parameters (r+1)) := by
  have h := threshold_mem hr
  obtain ⟨u, hu, hsos⟩ := enlarge h.1 h.2
  exact hu.trans_le (le_csSup (parameters_bddAbove (r + 1)) ⟨h.1.trans hu.le, hsos⟩)

/-- Rational parameters on the unshifted one-coordinate Horn ray attain every positive level. -/
theorem result (r : ℕ) (hr : 1 ≤ r) :
    ∃ t : ℚ, 1 ≤ t ∧ hornOrbit (t : ℝ) ∈ K r ∧ hornOrbit (t : ℝ) ∉ K (r-1) := by
  cases r with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      have ht : (0 : ℝ) < ((1 : ℚ) : ℝ) := by norm_num
      refine ⟨1, le_rfl, (orbit_iff 1 ht).2 ?_, ?_⟩
      · simpa only [Rat.cast_one] using (parameters_one (r := 1) le_rfl).2
      · intro h
        apply hornForm_not_sos
        have hz : hornOrbit ((1 : ℚ) : ℝ) ∈ K 0 := h
        simpa only [pow_zero, one_mul] using (orbit_iff 0 ht).1 hz
    | succ r =>
      let k := r+1
      have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le r)
      have hnext : 1 ≤ k+1 := hk.trans (Nat.le_succ _)
      obtain ⟨t, htlo, hthi⟩ := exists_rat_btwn (threshold_lt hk)
      have ht : (1 : ℝ) ≤ (t : ℝ) := (threshold_mem hk).1.trans htlo.le
      have htpos := zero_lt_one.trans_le ht
      have htmem := parameters_downward (threshold_mem hnext) ht hthi.le
      have htnot : (t : ℝ) ∉ parameters k := fun hm =>
        (not_le_of_gt htlo) (le_csSup (parameters_bddAbove k) hm)
      refine ⟨t, by exact_mod_cast ht, (orbit_iff _ htpos).2 htmem.2, ?_⟩
      intro hm
      apply htnot
      exact ⟨ht, (orbit_iff k htpos).1 (by simpa only [Nat.add_sub_cancel] using hm)⟩

section Duplication

variable {I J : Type*}

private def fiberSum [Fintype I] [DecidableEq J] (π : I → J) (j : J) : P I :=
  ∑ i ∈ Finset.univ.filter (fun i => π i = j), X i

private lemma sos_expand_bind [Finite J] {p : P J} {d : ℕ} (hp : p.IsHomogeneous d)
    (hs : IsSumSq (expand 2 p)) (w : J → P I) (hw : ∀ j, IsSumSq (expand 2 (w j))) :
    IsSumSq (expand 2 (bind₁ w p)) := by
  classical
  letI := Fintype.ofFinite J
  obtain ⟨m, α, _, q, _, he⟩ := (HomogeneousSOS.even_form_sos_iff p d hp).1 hs
  rw [he]
  simp only [map_sum, map_mul, bind₁_monomial, map_one,
    one_mul, map_prod, map_pow]
  refine IsSumSq.sum fun j _ => (IsSumSq.prod fun k _ => sos_pow (hw k) (α j k)).mul
    (IsSumSq.mul_self _)

private lemma bind_fiber_liftedForm [Fintype I] [Fintype J] [DecidableEq J]
    (π : I → J) (r : ℕ) (M : Matrix J J ℝ) :
    bind₁ (fiberSum π) (liftedForm r M) =
      liftedForm r (fun a b => M (π a) (π b) : Matrix I I ℝ) := by
  have hsum (g : I → P I) :
      (∑ j : J, ∑ i ∈ Finset.univ.filter (fun i => π i = j), g i) = ∑ i, g i :=
    Finset.sum_fiberwise Finset.univ π g
  have hvar : (∑ j, fiberSum π j) = varSum := hsum (X : I → P I)
  have hform :
      (∑ j : J, ∑ k : J, C (M j k) * fiberSum π j * fiberSum π k) =
        matrixForm (fun a b => M (π a) (π b) : Matrix I I ℝ) := by
    calc
      _ = ∑ j : J, ∑ k : J, ∑ a ∈ Finset.univ.filter (fun a => π a = j),
          ∑ b ∈ Finset.univ.filter (fun b => π b = k), C (M j k) * X a * X b := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [fiberSum]
        rw [Finset.mul_sum _ _ (C (M j k)), Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      _ = ∑ j : J, ∑ k : J, ∑ a ∈ Finset.univ.filter (fun a => π a = j),
          ∑ b ∈ Finset.univ.filter (fun b => π b = k), C (M (π a) (π b)) * X a * X b := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      _ = ∑ j : J, ∑ a ∈ Finset.univ.filter (fun a => π a = j),
          ∑ k : J, ∑ b ∈ Finset.univ.filter (fun b => π b = k),
            C (M (π a) (π b)) * X a * X b := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      _ = ∑ j : J, ∑ a ∈ Finset.univ.filter (fun a => π a = j),
          ∑ b : I, C (M (π a) (π b)) * X a * X b := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
        exact hsum (fun b => C (M (π a) (π b)) * X a * X b)
      _ = _ := hsum (fun a => ∑ b, C (M (π a) (π b)) * X a * X b)
  simp only [liftedForm_eq, matrixForm, varSum, map_mul, map_pow, map_sum, bind₁_C_right,
    bind₁_X_right]
  change (∑ j, fiberSum π j)^r *
    (∑ j : J, ∑ k : J, C (M j k) * fiberSum π j * fiberSum π k) =
      varSum^r * matrixForm (fun a b => M (π a) (π b) : Matrix I I ℝ)
  rw [hvar, hform]

private lemma duplication_iff [Fintype I] [Fintype J]
    (π : I → J) (σ : J → I) (hπ : Function.RightInverse σ π)
    (r : ℕ) (M : Matrix J J ℝ) :
    (fun a b => M (π a) (π b) : Matrix I I ℝ) ∈ K r ↔ M ∈ K r := by
  classical
  let M' : Matrix I I ℝ := fun a b => M (π a) (π b)
  have hsection (j : J) : π (σ j) = j := hπ j
  have hlift := bind_fiber_liftedForm π r M
  constructor
  · intro h
    refine ⟨Matrix.IsSymm.ext fun j k => by
      simpa only [M', hsection] using h.1.apply (σ j) (σ k), ?_⟩
    let keep (i : I) : P J := if i = σ (π i) then X (π i) else 0
    let restrict := bind₁ keep
    have hrestrict (j : J) : restrict (fiberSum π j) = X j := by
      simp only [restrict, fiberSum, map_sum, bind₁_X_right]
      rw [Finset.sum_eq_single (σ j)]
      · simp [keep, hsection]
      · intro i hi hne
        have hi' := (Finset.mem_filter.mp hi).2
        simp [keep, hi', hne]
      · simp [hsection]
    have hcomp : restrict.comp (bind₁ (fiberSum π)) = AlgHom.id ℝ (P J) := by
      apply MvPolynomial.algHom_ext
      intro j
      simpa only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply] using hrestrict j
    have hexpand : restrict.comp (expand 2) = (expand 2).comp restrict := by
      apply MvPolynomial.algHom_ext
      intro i
      have hx : restrict (X i) = keep i := bind₁_X_right _ _
      simp only [AlgHom.comp_apply, expand_X, map_pow, hx]
      by_cases hi : i = σ (π i)
      · rw [show keep i = X (π i) from ite_eq_left hi, expand_X]
      · rw [show keep i = 0 from ite_eq_right hi, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hs := sos_map restrict.toRingHom h.2
    have hEq : restrict (polynomial r M') = polynomial r M := by
      change (restrict.comp (expand 2)) (liftedForm r M') = expand 2 (liftedForm r M)
      rw [hexpand, AlgHom.comp_apply]
      have he : restrict (liftedForm r M') = liftedForm r M := by
        change restrict (liftedForm r (fun a b => M (π a) (π b))) = _
        rw [← hlift]
        change (restrict.comp (bind₁ (fiberSum π))) (liftedForm r M) = _
        rw [hcomp, AlgHom.id_apply]
      rw [he]
    exact hEq ▸ hs
  · intro h
    refine ⟨Matrix.IsSymm.ext fun a b => h.1.apply (π a) (π b), ?_⟩
    have hs := sos_expand_bind (liftedForm_homogeneous r M) h.2 (fiberSum π) fun j => by
      simp only [fiberSum, map_sum, expand_X]
      exact IsSumSq.sum_sq _ _
    change IsSumSq (expand 2 (liftedForm r M'))
    simpa only [hlift] using hs

end Duplication

private lemma K_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (r : ℕ) {M : Matrix I I ℝ} :
    M ∈ K r → Matrix.reindex e e M ∈ K r := by
  intro h
  refine ⟨Matrix.IsSymm.ext fun a b => h.1.apply (e.symm a) (e.symm b), ?_⟩
  have he : rename e (polynomial r M) = polynomial r (Matrix.reindex e e M) := by
    simp only [polynomial, liftedForm, map_pow, map_mul, map_sum, expand_X, expand_C,
      rename_X, rename_C, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hX : (∑ i : I, (X (e i) : P J)^2) = ∑ j : J, (X j : P J)^2 :=
      e.sum_comp (fun j : J => (X j : P J)^2)
    rw [hX]
    congr 1
    calc
      _ = ∑ i : I, ∑ b : J, C (M i (e.symm b)) * X (e i)^2 * X b^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [e.symm_apply_apply] using
          e.sum_comp (fun b : J => C (M i (e.symm b)) * X (e i)^2 * X b^2)
      _ = _ := by
        simpa only [e.symm_apply_apply] using
          e.sum_comp (fun a : J => ∑ b : J, C (M (e.symm a) (e.symm b)) * X a^2 * X b^2)
  exact he ▸ sos_map (rename e).toRingHom h.2

/-- Question 8.21 of Gulati–Nechita–Park and the classical level-zero step. -/
theorem adjacent_strict (n r : ℕ) (hn : 5 ≤ n) :
    K (L := Fin n) r ⊂ K (r+1) := by
  obtain ⟨m, rfl⟩ := exists_add_of_le hn
  obtain ⟨t, _, hmem, hnot⟩ := result (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
  let M := hornOrbit (t : ℝ)
  let π : Fin 5 ⊕ Fin m → Fin 5 := Sum.elim id (fun _ => 0)
  let σ : Fin 5 → Fin 5 ⊕ Fin m := Sum.inl
  have hπ : Function.RightInverse σ π := fun _ => rfl
  let M' : Matrix (Fin 5 ⊕ Fin m) (Fin 5 ⊕ Fin m) ℝ := fun a b => M (π a) (π b)
  let e : Fin 5 ⊕ Fin m ≃ Fin (5 + m) := finSumFinEquiv
  have hmem' : M' ∈ K (r + 1) := (duplication_iff π σ hπ (r + 1) M).2 hmem
  have hnot' : M' ∉ K r := fun h => hnot ((duplication_iff π σ hπ r M).1 h)
  refine Set.ssubset_iff_subset_ne.mpr ⟨K_step r, ?_⟩
  intro heq
  have hhigh := K_reindex e (r + 1) hmem'
  have hlow : Matrix.reindex e e M' ∈ K r := heq.symm ▸ hhigh
  have hback := K_reindex e.symm r hlow
  have hround : Matrix.reindex e.symm e.symm (Matrix.reindex e e M') = M' :=
    (Matrix.reindex e e).symm_apply_apply M'
  exact hnot' (hround ▸ hback)

#print axioms result
#print axioms adjacent_strict

end
end D5.S3.QuadraticForms.HornOrbitLevels
