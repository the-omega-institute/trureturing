/- GID: D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact boundary Hessian conditions and normalized margin of the box polynomial family. -/

import D5.S3.QuadraticForms.PutinarDegree.BoxFamily
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Boundary Hessian margin of the box family

Baldi–Kočvara, arXiv:2612.07255v1, §2.1, Definition 1 and the subsequent
definition of the normalized margin. The spectral quantities use their
Euclidean variational formulas. For this family with `ε > 0` and `δ > 0`,
the value sets used for the infima and supremum in the margin formula are
singletons, including the sets of values on the unit spheres.
-/

namespace D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin

open D5.S3.QuadraticForms.PutinarDegree.BoxFamily
open D5.S3.QuadraticForms.PutinarDegree.ZeroShift

open MvPolynomial
open scoped BigOperators

noncomputable section

abbrev BoxPoint := Fin 3 → ℝ

@[simp] private theorem box_generator_x : boxGenerators 0 = 1 - X 0 ^ 2 := rfl
@[simp] private theorem box_generator_y : boxGenerators 1 = 1 - X 1 ^ 2 := rfl
@[simp] private theorem box_generator_z : boxGenerators 2 = X 2 * (1 - X 2) := rfl

def BoxFeasible (a : BoxPoint) : Prop :=
  ∀ i, 0 ≤ eval a (boxGenerators i)

def boxZeroSet (p : BoxPoly) : Set BoxPoint :=
  {a | BoxFeasible a ∧ eval a p = 0}

theorem box_feasible_iff (a : BoxPoint) :
    BoxFeasible a ↔
      a 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ a 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      a 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hz : 0 ≤ a 2 * (1 - a 2) ↔ 0 ≤ a 2 ∧ a 2 ≤ 1 := by
    rw [mul_nonneg_iff]
    constructor
    · rintro (⟨hl, hu⟩ | ⟨hl, hu⟩)
      · exact ⟨hl, by linarith⟩
      · exfalso
        linarith
    · rintro ⟨hl, hu⟩
      exact Or.inl ⟨hl, sub_nonneg.mpr hu⟩
  have hxy (t : ℝ) : 0 ≤ 1 - t ^ 2 ↔ t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨(hxy _).mp (by simpa using h 0), (hxy _).mp (by simpa using h 1),
      hz.mp (by simpa using h 2)⟩
  · rintro ⟨hx, hy, hz'⟩ i
    fin_cases i
    · simpa using (hxy _).mpr hx
    · simpa using (hxy _).mpr hy
    · simpa using hz.mpr hz'

theorem box_archimedean_identity :
    (3 : BoxPoly) - X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 =
      (1 - X 2) ^ 2 + boxGenerators 0 + boxGenerators 1 + 2 * boxGenerators 2 := by
  simp only [box_generator_x, box_generator_y, box_generator_z]
  ring

/-- The ball polynomial has an SOS certificate in the quadratic module. -/
theorem box_archimedean_witness :
    ∃ (s₀ : BoxPoly) (s : Fin 3 → BoxPoly),
      IsSumSq s₀ ∧ (∀ i, IsSumSq (s i)) ∧
      (3 : BoxPoly) - X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 = s₀ + ∑ i, s i * boxGenerators i := by
  refine ⟨(1 - X 2) ^ 2, ![1, 1, 2], ?_, ?_, ?_⟩
  · simpa only [pow_two] using IsSumSq.mul_self (1 - X 2 : BoxPoly)
  · intro i
    fin_cases i
    · exact IsSumSq.one
    · exact IsSumSq.one
    · exact IsSumSq.natCast 2
  · simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, add_assoc]
      using box_archimedean_identity

theorem eval_box_family (ε δ : ℝ) (a : BoxPoint) :
    eval a (boxFamily ε δ) =
      ε * (1 - a 2) ^ 2 * (a 0 ^ 2 + a 1 ^ 2) + a 2 * (1 - a 2) +
      a 2 ^ 2 * ((1 - a 0 ^ 2) * (1 - a 1 ^ 2) + δ) := by
  simp [boxFamily]

theorem box_family_nonnegative {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {a : BoxPoint} (ha : BoxFeasible a) : 0 ≤ eval a (boxFamily ε δ) := by
  have hx : 0 ≤ 1 - a 0 ^ 2 := by simpa using ha 0
  have hy : 0 ≤ 1 - a 1 ^ 2 := by simpa using ha 1
  have hz : 0 ≤ a 2 * (1 - a 2) := by simpa using ha 2
  rw [eval_box_family]
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hε (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) hz)
    (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hx hy) hδ))

theorem box_zero_set_eq_singleton {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    boxZeroSet (boxFamily ε δ) = {0} := by
  ext a
  constructor
  · rintro ⟨ha, hzero⟩
    have hx : 0 ≤ 1 - a 0 ^ 2 := by simpa using ha 0
    have hy : 0 ≤ 1 - a 1 ^ 2 := by simpa using ha 1
    have hz : 0 ≤ a 2 * (1 - a 2) := by simpa using ha 2
    have hfirst : 0 ≤ ε * (1 - a 2) ^ 2 * (a 0 ^ 2 + a 1 ^ 2) :=
      mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hlast : 0 < (1 - a 0 ^ 2) * (1 - a 1 ^ 2) + δ :=
      add_pos_of_nonneg_of_pos (mul_nonneg hx hy) hδ
    rw [eval_box_family] at hzero
    have hz0 : a 2 = 0 := by
      by_contra hz0
      have hpos := mul_pos (sq_pos_of_ne_zero hz0) hlast
      linarith
    rw [hz0] at hzero
    have hproduct : ε * (a 0 ^ 2 + a 1 ^ 2) = 0 := by simpa using hzero
    have hsum := (mul_eq_zero.mp hproduct).resolve_left hε.ne'
    have hx0 : a 0 = 0 := by
      by_contra hx0
      linarith [sq_pos_of_ne_zero hx0, sq_nonneg (a 1)]
    have hy0 : a 1 = 0 := by
      by_contra hy0
      linarith [sq_pos_of_ne_zero hy0, sq_nonneg (a 0)]
    apply Set.mem_singleton_iff.mpr
    funext i
    fin_cases i
    · exact hx0
    · exact hy0
    · exact hz0
  · intro ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    refine ⟨(box_feasible_iff 0).2 (by norm_num [Set.mem_Icc]), ?_⟩
    change eval (0 : BoxPoint) (boxFamily ε δ) = 0
    rw [eval_box_family] <;> simp

/-- The coefficient norm in §2.1, using the collected monomials. -/
def coeffL1 (p : BoxPoly) : ℝ :=
  ∑ m ∈ p.support, |p.coeff m|

private abbrev Exponent := Fin 3 →₀ ℕ

private def boxExponent : Fin 8 → Exponent :=
  ![Finsupp.single 2 1, Finsupp.single 2 2,
    Finsupp.single 0 2, Finsupp.single 1 2,
    Finsupp.single 0 2 + Finsupp.single 2 1, Finsupp.single 1 2 + Finsupp.single 2 1,
    Finsupp.single 0 2 + Finsupp.single 2 2, Finsupp.single 1 2 + Finsupp.single 2 2]

private def boxTopExponent : Exponent :=
  Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2

private def boxCoefficient (ε δ : ℝ) : Fin 8 → ℝ :=
  ![1, δ, ε, ε, -(2 * ε), -(2 * ε), ε - 1, ε - 1]

private theorem box_exponent_injective : Function.Injective boxExponent := by
  intro i j h
  have hcoords := congrArg (fun m : Exponent => (m 0, m 1, m 2)) h
  fin_cases i <;> fin_cases j <;>
    norm_num [boxExponent, Matrix.cons_val, Finsupp.single_apply, Finsupp.add_apply,
      Prod.mk.injEq] at hcoords <;>
    rfl

private theorem box_exponent_ne_top (i : Fin 8) : boxExponent i ≠ boxTopExponent := by
  intro h
  have hcoords := congrArg (fun m : Exponent => (m 0, m 1)) h
  fin_cases i <;>
    norm_num [boxExponent, boxTopExponent, Matrix.cons_val, Finsupp.single_apply,
      Finsupp.add_apply, Prod.mk.injEq] at hcoords

private theorem box_family_collected (ε δ : ℝ) :
    boxFamily ε δ =
      (∑ i, monomial (boxExponent i) (boxCoefficient ε δ i)) +
        monomial boxTopExponent 1 := by
  have hexpand : boxFamily ε δ =
      X 2 ^ 1 + C δ * X 2 ^ 2 + C ε * X 0 ^ 2 + C ε * X 1 ^ 2 +
        C (-(2 * ε)) * (X 0 ^ 2 * X 2 ^ 1) +
        C (-(2 * ε)) * (X 1 ^ 2 * X 2 ^ 1) +
        C (ε - 1) * (X 0 ^ 2 * X 2 ^ 2) + C (ε - 1) * (X 1 ^ 2 * X 2 ^ 2) +
        (X 0 ^ 2 * X 1 ^ 2) * X 2 ^ 2 := by
    simp [boxFamily, map_ofNat]
    ring
  rw [hexpand]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, X_pow_eq_monomial,
    C_mul_monomial, monomial_mul_monomial, mul_one, boxExponent, boxCoefficient, boxTopExponent,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_assoc] <;> rfl

private theorem box_family_coeff (ε δ : ℝ) (m : Exponent) :
    (boxFamily ε δ).coeff m =
      (∑ i, if boxExponent i = m then boxCoefficient ε δ i else 0) +
        (if boxTopExponent = m then 1 else 0) := by
  rw [box_family_collected, MvPolynomial.coeff_add, coeff_sum]
  simp only [coeff_monomial]

private theorem box_family_coeff_at (ε δ : ℝ) (i : Fin 8) :
    (boxFamily ε δ).coeff (boxExponent i) = boxCoefficient ε δ i := by
  rw [box_family_coeff, if_neg (box_exponent_ne_top i).symm, add_zero]
  have hsum := Finset.sum_eq_single (s := (Finset.univ : Finset (Fin 8))) i
    (f := fun j => if boxExponent j = boxExponent i then boxCoefficient ε δ j else 0)
    (fun j _ hj => if_neg (fun h => hj (box_exponent_injective h)))
    (fun hi => (hi (Finset.mem_univ i)).elim)
  simpa using hsum

private theorem box_family_coeff_top (ε δ : ℝ) :
    (boxFamily ε δ).coeff boxTopExponent = 1 := by
  simp [box_family_coeff, box_exponent_ne_top]

theorem box_family_coeff_l1 {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    coeffL1 (boxFamily ε δ) = 6 * ε + 2 * |ε - 1| + 2 + δ := by
  classical
  let emb : Fin 8 ↪ Exponent := ⟨boxExponent, box_exponent_injective⟩
  let exponents := Finset.univ.map emb
  have htop : boxTopExponent ∉ exponents := by
    rintro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
    exact box_exponent_ne_top i hi
  have hsub : (boxFamily ε δ).support ⊆ insert boxTopExponent exponents := by
    intro m hm
    by_contra hm'
    have hnTop : boxTopExponent ≠ m := fun h =>
      hm' (Finset.mem_insert.mpr (Or.inl h.symm))
    have hn (i : Fin 8) : boxExponent i ≠ m := fun h =>
      hm' (Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, h⟩)))
    exact (MvPolynomial.mem_support_iff.mp hm) (by simp [box_family_coeff, hn, hnTop])
  unfold coeffL1
  rw [Finset.sum_subset hsub (fun m _ hm => abs_eq_zero.mpr (notMem_support_iff.mp hm)),
    Finset.sum_insert htop, box_family_coeff_top, abs_one]
  have hsum : (∑ m ∈ exponents, |(boxFamily ε δ).coeff m|) =
      ∑ i, |boxCoefficient ε δ i| := by
    simp only [exponents, Finset.sum_map]
    exact Finset.sum_congr rfl (fun i _ => congrArg abs (box_family_coeff_at ε δ i))
  rw [hsum]
  have htwo : 0 ≤ 2 * ε := mul_nonneg (by norm_num) hε
  norm_num [Fin.sum_univ_succ, boxCoefficient, Matrix.cons_val, hε, hδ, htwo,
    abs_of_nonneg]
  <;> ring

/-- Coordinate derivatives of polynomial evaluation. -/
def boxGradient (p : BoxPoly) (a : BoxPoint) : BoxPoint :=
  fun i => deriv (fun t => eval (Function.update a i t) p) (a i)

def boxHessian (p : BoxPoly) (a : BoxPoint) (i j : Fin 3) : ℝ :=
  deriv (fun t => boxGradient p (Function.update a i t) j) (a i)

private theorem box_gradient_apply (p : BoxPoly) (a : BoxPoint) (i : Fin 3) :
    boxGradient p a i = eval a (pderiv i p) := by
  simpa only [boxGradient, Function.update_eq_self] using
    (has_deriv_at_eval_update p a i (a i)).deriv

private theorem box_hessian_apply (p : BoxPoly) (a : BoxPoint) (i j : Fin 3) :
    boxHessian p a i j = eval a (pderiv i (pderiv j p)) := by
  unfold boxHessian
  simp only [box_gradient_apply]
  simpa only [Function.update_eq_self] using
    (has_deriv_at_eval_update (pderiv j p) a i (a i)).deriv

def boxLagrangian (p : BoxPoly) (J : Finset (Fin 3)) (multiplier : BoxPoint) : BoxPoly :=
  p - ∑ j ∈ J, C (multiplier j) * boxGenerators j

def boxZUnit : BoxPoint := ![0, 0, 1]

theorem box_active_origin (j : Fin 3) : eval 0 (boxGenerators j) = 0 ↔ j = 2 := by
  fin_cases j <;> norm_num

theorem box_gradient_generator_z :
    boxGradient (boxGenerators 2) 0 = boxZUnit := by
  funext i
  fin_cases i <;>
    norm_num [box_gradient_apply, boxZUnit, Matrix.cons_val, pderiv_mul, pderiv_one, Pi.single_apply]

theorem box_gradient_family (ε δ : ℝ) :
    boxGradient (boxFamily ε δ) 0 = boxZUnit := by
  funext i
  fin_cases i <;>
    norm_num [box_gradient_apply, boxFamily, boxZUnit, Matrix.cons_val, pow_two, pderiv_mul,
      pderiv_C, pderiv_one, Pi.single_apply]

theorem box_lagrangian_singleton :
    ∀ p : BoxPoly, boxLagrangian p {2} boxZUnit = p - boxGenerators 2 := by
  intro p
  simp [boxLagrangian, boxZUnit, Matrix.cons_val]


theorem box_hessian_lagrangian (ε δ : ℝ) (i j : Fin 3) :
    boxHessian (boxLagrangian (boxFamily ε δ) {2} boxZUnit) 0 i j =
      if i = j then (if i = 2 then 2 * (δ + 1) else 2 * ε) else 0 := by
  rw [box_lagrangian_singleton]
  have h : boxFamily ε δ - boxGenerators 2 =
      C ε * (1 - X 2) ^ 2 * (X 0 ^ 2 + X 1 ^ 2) +
        X 2 ^ 2 * (boxGenerators 0 * boxGenerators 1 + C δ) := by
    unfold boxFamily
    ring
  rw [h]
  fin_cases i <;> fin_cases j <;>
    norm_num [box_hessian_apply, pow_two, pderiv_mul, pderiv_C, pderiv_one, Pi.single_apply, map_ofNat]
    <;> ring

def boxSquaredNorm (v : BoxPoint) : ℝ :=
  ∑ i, v i ^ 2

private theorem box_squared_norm_pos {v : BoxPoint} (hv : v ≠ 0) :
    0 < boxSquaredNorm v := by
  by_contra! hn
  rw [boxSquaredNorm, Fin.sum_univ_three] at hn
  apply hv
  funext i
  change v i = 0
  fin_cases i
  · by_contra h
    change v 0 ≠ 0 at h
    linarith [sq_pos_of_ne_zero h, sq_nonneg (v 1), sq_nonneg (v 2)]
  · by_contra h
    change v 1 ≠ 0 at h
    linarith [sq_nonneg (v 0), sq_pos_of_ne_zero h, sq_nonneg (v 2)]
  · by_contra h
    change v 2 ≠ 0 at h
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_pos_of_ne_zero h]

def BoxSupported (J : Finset (Fin 3)) (w : BoxPoint) : Prop :=
  ∀ j ∉ J, w j = 0

def boxNormal (a : BoxPoint) (J : Finset (Fin 3)) (w : BoxPoint) : BoxPoint :=
  ∑ j ∈ J, w j • boxGradient (boxGenerators j) a

/-- The active-subset, full-column-rank and positive-multiplier clauses of §2.1.
Multipliers are extended by zero outside the chosen subset. -/
def BoxAdmissible (p : BoxPoly) (a : BoxPoint) (J : Finset (Fin 3))
    (multiplier : BoxPoint) : Prop :=
  (∀ j ∈ J, eval a (boxGenerators j) = 0) ∧
  (∀ w, BoxSupported J w → boxNormal a J w = 0 → w = 0) ∧
  BoxSupported J multiplier ∧ (∀ j ∈ J, 0 < multiplier j) ∧ boxNormal a J multiplier = boxGradient p a

@[simp] private theorem box_normal_singleton (w : BoxPoint) :
    boxNormal 0 {2} w = w 2 • boxZUnit := by
  simp only [boxNormal, Finset.sum_singleton, box_gradient_generator_z]

private theorem box_z_unit_supported : BoxSupported {2} boxZUnit := by
  intro j hj
  fin_cases j <;> norm_num at hj <;> norm_num [boxZUnit, Matrix.cons_val]

theorem box_admissible_origin (ε δ : ℝ) (J : Finset (Fin 3)) (multiplier : BoxPoint) :
    BoxAdmissible (boxFamily ε δ) 0 J multiplier ↔ J = {2} ∧ multiplier = boxZUnit := by
  constructor
  · rintro ⟨hactive, _, hsupp, _, hgrad⟩
    have hsub : J ⊆ {2} := by
      intro j hj
      exact Finset.mem_singleton.mpr ((box_active_origin j).mp (hactive j hj))
    have hmem : (2 : Fin 3) ∈ J := by
      by_contra hn
      have hJ : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j hj =>
        hn ((Finset.mem_singleton.mp (hsub hj)) ▸ hj))
      have h := congrFun hgrad 2
      norm_num [hJ, boxNormal, box_gradient_family, boxZUnit, Matrix.cons_val] at h
    have hJ : J = {2} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
    subst J
    refine ⟨rfl, ?_⟩
    have h := congrFun hgrad 2
    have hmultiplier : multiplier 2 = 1 := by
      simpa [box_gradient_family, Pi.smul_apply, smul_eq_mul, boxZUnit, Matrix.cons_val] using h
    funext j
    fin_cases j
    · exact hsupp 0 (by decide)
    · exact hsupp 1 (by decide)
    · exact hmultiplier
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, box_z_unit_supported, ?_, ?_⟩
    · intro j hj
      exact (box_active_origin j).mpr (Finset.mem_singleton.mp hj)
    · intro w hsupp hw
      have h := congrFun hw 2
      have hw2 : w 2 = 0 := by
        simpa [Pi.smul_apply, smul_eq_mul, boxZUnit, Matrix.cons_val] using h
      funext j
      fin_cases j
      · exact hsupp 0 (by decide)
      · exact hsupp 1 (by decide)
      · exact hw2
    · intro j hj
      rcases Finset.mem_singleton.mp hj with rfl
      norm_num [boxZUnit, Matrix.cons_val]
    · simp [box_gradient_family, boxZUnit, Matrix.cons_val]

def BoxTangent (a : BoxPoint) (J : Finset (Fin 3)) (v : BoxPoint) : Prop :=
  ∀ j ∈ J, (∑ i, boxGradient (boxGenerators j) a i * v i) = 0

def boxHessianForm (p : BoxPoly) (a v : BoxPoint) : ℝ :=
  ∑ i, ∑ j, v i * boxHessian p a i j * v j

theorem box_tangent_origin (v : BoxPoint) : BoxTangent 0 {2} v ↔ v 2 = 0 := by
  constructor
  · intro h
    have hz := h 2 (by simp)
    rw [box_gradient_generator_z, Fin.sum_univ_three] at hz
    simpa [boxZUnit, Matrix.cons_val] using hz
  · intro hv j hj
    rcases Finset.mem_singleton.mp hj with rfl
    rw [box_gradient_generator_z, Fin.sum_univ_three]
    simp [boxZUnit, Matrix.cons_val, hv]

theorem box_tangent_curvature (ε δ : ℝ) {v : BoxPoint} (hv : BoxTangent 0 {2} v) :
    boxHessianForm (boxLagrangian (boxFamily ε δ) {2} boxZUnit) 0 v =
      2 * ε * boxSquaredNorm v := by
  rw [box_tangent_origin] at hv
  norm_num [boxHessianForm, box_hessian_lagrangian, boxSquaredNorm, Fin.sum_univ_three, hv]
  <;> ring

/-- Definition 1 of §2.1 with nonnegativity and the tangent-space quadratic form. -/
def BoxBoundaryHessian (p : BoxPoly) : Prop :=
  (∀ a, BoxFeasible a → 0 ≤ eval a p) ∧
  ∀ a ∈ boxZeroSet p, ∃ J multiplier, BoxAdmissible p a J multiplier ∧
    ∀ v, BoxTangent a J v → v ≠ 0 → 0 < boxHessianForm (boxLagrangian p J multiplier) a v

theorem box_family_boundary_hessian {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    BoxBoundaryHessian (boxFamily ε δ) := by
  refine ⟨fun _ ha => box_family_nonnegative hε.le hδ.le ha, ?_⟩
  intro a ha
  rw [box_zero_set_eq_singleton hε hδ, Set.mem_singleton_iff] at ha
  subst a
  refine ⟨{2}, boxZUnit, (box_admissible_origin ε δ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  intro v ht hv
  rw [box_tangent_curvature ε δ ht]
  exact mul_pos (mul_pos (by norm_num) hε) (box_squared_norm_pos hv)

/-- Unit-sphere values whose infimum is the smallest singular value of the
matrix of active gradients. -/
def boxLICQValues (a : BoxPoint) (J : Finset (Fin 3)) : Set ℝ :=
  {s | ∃ w, BoxSupported J w ∧ boxSquaredNorm w = 1 ∧
      s = Real.sqrt (boxSquaredNorm (boxNormal a J w))}

/-- Rayleigh quotients on the unit tangent sphere. -/
def boxSOSCValues (p : BoxPoly) (a : BoxPoint) (J : Finset (Fin 3)) (multiplier : BoxPoint) :
    Set ℝ :=
  {s | ∃ v, BoxTangent a J v ∧ boxSquaredNorm v = 1 ∧
      s = boxHessianForm (boxLagrangian p J multiplier) a v}

def boxSlackValues (a : BoxPoint) : Set ℝ :=
  {s | ∃ j : Fin 3, eval a (boxGenerators j) ≠ 0 ∧ s = eval a (boxGenerators j)}

/-- Inner minimum of §2.1 on nonempty value sets, as occur at the box zero. -/
private def boxLocalMargin (p : BoxPoly) (a : BoxPoint) (J : Finset (Fin 3))
    (multiplier : BoxPoint) : ℝ :=
  min (sInf (boxLICQValues a J))
    (min (sInf (multiplier '' (↑J : Set (Fin 3))) / coeffL1 p)
      (min (sInf (boxSOSCValues p a J multiplier) / coeffL1 p) (sInf (boxSlackValues a))))

private def boxBestMargin (p : BoxPoly) (a : BoxPoint) : ℝ :=
  sSup {m | ∃ J multiplier, BoxAdmissible p a J multiplier ∧ m = boxLocalMargin p a J multiplier}

def boxBeta (ε δ : ℝ) : ℝ :=
  min 1 (sInf (boxBestMargin (boxFamily ε δ) '' boxZeroSet (boxFamily ε δ)))

def boxKappa (ε δ : ℝ) : ℝ :=
  1 / boxBeta ε δ

private theorem box_licq_values_origin : boxLICQValues 0 {2} = {1} := by
  ext s
  constructor
  · rintro ⟨w, hsupp, hunit, rfl⟩
    have hw0 := hsupp 0 (by decide)
    have hw1 := hsupp 1 (by decide)
    have hw2 : w 2 ^ 2 = 1 := by
      simpa [boxSquaredNorm, Fin.sum_univ_three, hw0, hw1] using hunit
    simp [boxSquaredNorm, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      boxZUnit, Matrix.cons_val, hw2, Real.sqrt_one]
  · intro hs
    rcases Set.mem_singleton_iff.mp hs with rfl
    refine ⟨boxZUnit, box_z_unit_supported, ?_, ?_⟩ <;>
      norm_num [boxSquaredNorm, Fin.sum_univ_three, boxZUnit, Matrix.cons_val,
        Pi.smul_apply, smul_eq_mul, Real.sqrt_one]

private theorem box_sosc_values_origin (ε δ : ℝ) :
    boxSOSCValues (boxFamily ε δ) 0 {2} boxZUnit = {2 * ε} := by
  ext s
  constructor
  · rintro ⟨v, ht, hunit, rfl⟩
    simp [box_tangent_curvature ε δ ht, hunit]
  · intro hs
    rcases Set.mem_singleton_iff.mp hs with rfl
    let v : BoxPoint := ![1, 0, 0]
    have ht : BoxTangent 0 {2} v := (box_tangent_origin v).mpr rfl
    have hunit : boxSquaredNorm v = 1 := by
      norm_num [boxSquaredNorm, Fin.sum_univ_three, v, Matrix.cons_val]
    exact ⟨v, ht, hunit, by rw [box_tangent_curvature ε δ ht, hunit, mul_one]⟩

private theorem box_slack_values_origin : boxSlackValues 0 = {1} := by
  ext s
  constructor
  · rintro ⟨j, hj, rfl⟩
    fin_cases j <;> norm_num at hj <;> norm_num
  · intro hs
    rcases Set.mem_singleton_iff.mp hs with rfl
    exact ⟨0, by norm_num, by norm_num⟩

private theorem box_best_margin_origin (ε δ : ℝ) :
    boxBestMargin (boxFamily ε δ) 0 = boxLocalMargin (boxFamily ε δ) 0 {2} boxZUnit := by
  have h :
      {m | ∃ J multiplier, BoxAdmissible (boxFamily ε δ) 0 J multiplier ∧
        m = boxLocalMargin (boxFamily ε δ) 0 J multiplier} =
      {boxLocalMargin (boxFamily ε δ) 0 {2} boxZUnit} := by
    ext m
    constructor
    · rintro ⟨J, multiplier, hadm, rfl⟩
      rcases (box_admissible_origin ε δ J multiplier).mp hadm with ⟨rfl, rfl⟩
      exact Set.mem_singleton _
    · intro hm
      exact ⟨{2}, boxZUnit, (box_admissible_origin ε δ _ _).mpr ⟨rfl, rfl⟩,
        Set.mem_singleton_iff.mp hm⟩
  simp only [boxBestMargin, h, csSup_singleton]

theorem box_beta_eq {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    boxBeta ε δ = min 1 (2 * ε) / (6 * ε + 2 * |ε - 1| + 2 + δ) := by
  have hnorm := box_family_coeff_l1 hε.le hδ.le
  have hN : 1 ≤ coeffL1 (boxFamily ε δ) := by
    rw [hnorm]
    linarith [abs_nonneg (ε - 1)]
  have hcap : 1 / coeffL1 (boxFamily ε δ) ≤ 1 := by
    have hpos : 0 < coeffL1 (boxFamily ε δ) := by linarith
    exact (div_le_iff₀ hpos).2 (by simpa only [one_mul] using hN)
  have himage : boxZUnit '' (↑({2} : Finset (Fin 3)) : Set (Fin 3)) = {(1 : ℝ)} := by
    simp [Finset.coe_singleton, Set.image_singleton, boxZUnit, Matrix.cons_val]
  let A := 1 / coeffL1 (boxFamily ε δ)
  let B := 2 * ε / coeffL1 (boxFamily ε δ)
  have hinner : min A (min B 1) = min A B := by
    apply le_antisymm
    · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    · exact le_min (min_le_left _ _) (le_min (min_le_right _ _) ((min_le_left _ _).trans hcap))
  have hrest : min A B ≤ 1 := (min_le_left _ _).trans hcap
  simp only [boxBeta, box_zero_set_eq_singleton hε hδ, Set.image_singleton, csInf_singleton,
    box_best_margin_origin, boxLocalMargin, box_licq_values_origin, box_sosc_values_origin,
    box_slack_values_origin, himage]
  change min 1 (min 1 (min A (min B 1))) = _
  rw [hinner, min_eq_right hrest, min_eq_right hrest]
  dsimp only [A, B]
  rw [min_div_div_right (by linarith : 0 ≤ coeffL1 (boxFamily ε δ)), hnorm]

theorem box_kappa_eq {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    boxKappa ε δ = (6 * ε + 2 * |ε - 1| + 2 + δ) / min 1 (2 * ε) := by
  rw [boxKappa, box_beta_eq hε hδ, one_div_div]

theorem box_kappa_eq_of_small {ε δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hδ : 0 < δ) :
    boxKappa ε δ = (4 + 4 * ε + δ) / (2 * ε) := by
  rw [box_kappa_eq hε hδ, min_eq_right (by linarith : 2 * ε ≤ 1),
    abs_of_nonpos (by linarith : ε - 1 ≤ 0)]
  congr 1
  ring

theorem box_kappa_bounds {ε δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    2 / ε ≤ boxKappa ε δ ∧ boxKappa ε δ ≤ 4 / ε := by
  rw [box_kappa_eq_of_small hε hε' hδ]
  have hden : 0 < 2 * ε := mul_pos (by norm_num) hε
  have hlow : 2 / ε = 4 / (2 * ε) := by
    exact (div_eq_div_iff hε.ne' hden.ne').2 (by ring)
  have hhigh : 4 / ε = 8 / (2 * ε) := by
    exact (div_eq_div_iff hε.ne' hden.ne').2 (by ring)
  rw [hlow, hhigh]
  exact ⟨(div_le_div_iff_of_pos_right hden).2 (by linarith),
    (div_le_div_iff_of_pos_right hden).2 (by linarith)⟩


end

end D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
