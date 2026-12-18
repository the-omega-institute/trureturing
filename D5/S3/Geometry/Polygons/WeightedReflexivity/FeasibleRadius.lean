/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/FeasibleRadius
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Characteristic polynomials and Cauchy bounds give a bounded feasible solution. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.StationaryEquations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.Polynomial.CauchyBound

/-! Characteristic polynomials and Cauchy bounds give a bounded feasible solution. -/

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial Matrix
open Polynomial

private def successorExponent {ι : Type*} [DecidableEq ι]
    (i : ι) (v : BasisExponents ι) (j : ι) : ℕ :=
  basisExponent v j + if j = i then 1 else 0

private theorem monomialPoint_successor {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid R] (i : ι) (v : BasisExponents ι) (x : ι → R) :
    monomialPoint x (successorExponent i v) = x i * monomialPoint x (basisExponent v) := by
  unfold monomialPoint successorExponent
  simp only [pow_add, Finset.prod_mul_distrib]
  have h : (∏ j, x j ^ (if j = i then 1 else 0)) = x i := by
    have hd : (fun j => x j ^ (if j = i then 1 else 0)) =
        (fun j => if j = i then x i else 1) := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    rw [hd]
    simp
  rw [h, mul_comm]

private theorem eigen_equation_eval_charpoly {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℝ) (v : J → ℝ) (lambda : ℝ) (a : J) (ha : v a = 1)
    (h : M.mulVec v = lambda • v) : M.charpoly.eval lambda = 0 := by
  rw [Matrix.eval_charpoly]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := a)
    (v := v) _ (by simp [ha])
  rw [Matrix.sub_mulVec, h]
  simp

abbrev ParameterPolynomial := ℤ[X][X]

noncomputable def evaluateParameters (t z : ℝ) : ParameterPolynomial →+* ℝ :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom ℝ) t) z

noncomputable def scaledCharacteristic {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) : ParameterPolynomial :=
  M.charpoly.comp (C X * X)

private theorem scaledCharacteristic_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) : scaledCharacteristic M ≠ 0 := by
  have hdeg : natDegree (C (X : ℤ[X]) * (X : ParameterPolynomial)) = 1 := by
    rw [natDegree_C_mul X_ne_zero, natDegree_X]
  have hdeg' : natDegree (C (X : ℤ[X]) * (X : ParameterPolynomial)) ≠ 0 :=
    hdeg.symm ▸ one_ne_zero
  have hc : (scaledCharacteristic M).coeff M.charpoly.natDegree =
      (X : ℤ[X]) ^ M.charpoly.natDegree := by
    unfold scaledCharacteristic
    simpa only [hdeg, Nat.mul_one, leadingCoeff_C_mul_X, M.charpoly_monic.leadingCoeff, one_mul]
      using coeff_comp_degree_mul_degree (p := M.charpoly)
        (q := C (X : ℤ[X]) * (X : ParameterPolynomial)) hdeg'
  intro h
  rw [h, coeff_zero] at hc
  exact (pow_ne_zero _ X_ne_zero) hc.symm

private theorem evaluate_scaledCharacteristic {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) (t z : ℝ) :
    evaluateParameters t z (scaledCharacteristic M) =
      (M.map (eval₂RingHom (Int.castRingHom ℝ) t)).charpoly.eval (t*z) := by
  rw [Matrix.charpoly_map]
  unfold scaledCharacteristic evaluateParameters
  simp only [coe_eval₂RingHom, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval_map]

private theorem bivariateLength_neg (p : ParameterPolynomial) :
    bivariateLength (-p) = bivariateLength p := by
  simp only [bivariateLength, coefficientLength, Polynomial.sum_def, support_neg, coeff_neg]
  apply Finset.sum_congr rfl
  intro i _
  simp [integerLength, coefficientLength, Polynomial.sum_def]

private theorem bivariateLength_sub (p q : ParameterPolynomial) :
    bivariateLength (p-q) ≤ bivariateLength p + bivariateLength q := by
  rw [sub_eq_add_neg, ← bivariateLength_neg q]
  simpa only [bivariateLength_neg] using bivariateLength_add p (-q)

private theorem bivariateLength_prod {J : Type*} (s : Finset J) (p : J → ParameterPolynomial)
    (B : ℕ) (h : ∀ j ∈ s, bivariateLength (p j) ≤ B) :
    bivariateLength (∏ j ∈ s, p j) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    simpa only [monomial_zero_left, C_1, integerLength_one] using
      (bivariateLength_monomial 0 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact (bivariateLength_mul _ _).trans
      (Nat.mul_le_mul (h a (Finset.mem_insert_self ..))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem scaledCharacteristic_length {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) (B : ℕ) (hB : ∀ i j, integerLength (M i j) ≤ B) :
    bivariateLength (scaledCharacteristic M) ≤
      (Fintype.card J).factorial * (B+1) ^ Fintype.card J := by
  classical
  let f : ParameterPolynomial →+* ParameterPolynomial := eval₂RingHom C (C X * X)
  have hmatrix : scaledCharacteristic M = (M.charmatrix.map f).det := by
    unfold scaledCharacteristic Matrix.charpoly
    exact f.map_det M.charmatrix
  have hC (a : ℤ[X]) : bivariateLength (C a) = integerLength a := by
    rw [← monomial_zero_left, bivariateLength_monomial]
  have hX : bivariateLength (C (X : ℤ[X]) * (X : ParameterPolynomial)) = 1 := by
    rw [← pow_one (X : ParameterPolynomial), C_mul_X_pow_eq_monomial,
      bivariateLength_monomial]
    have hh : (X : ℤ[X]) = monomial 1 1 := rfl
    rw [hh, integerLength_monomial]
    decide
  have hentries (i j : J) : bivariateLength ((M.charmatrix.map f) i j) ≤ B+1 := by
    change bivariateLength (f (M.charmatrix i j)) ≤ B+1
    by_cases h : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq, map_sub]
      change bivariateLength (eval₂ C (C (X : ℤ[X]) * X) X -
        eval₂ C (C (X : ℤ[X]) * X) (C (M i i))) ≤ _
      rw [eval₂_X, eval₂_C]
      exact (bivariateLength_sub _ _).trans (by rw [hC,hX]; have hi := hB i i; omega)
    · rw [Matrix.charmatrix_apply_ne _ _ _ h, map_neg, bivariateLength_neg]
      change bivariateLength (eval₂ C (C (X : ℤ[X]) * X) (C (M i j))) ≤ _
      rw [eval₂_C, hC]
      exact (hB i j).trans (Nat.le_succ _)
  rw [hmatrix, Matrix.det_apply]
  refine (bivariateLength_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm J, (B+1) ^ Fintype.card J := by
      apply Finset.sum_le_sum
      intro σ _
      have hh := bivariateLength_prod Finset.univ
        (fun i => (M.charmatrix.map f) (σ i) i) (B+1) (fun i _ => hentries _ _)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simpa only [h, one_smul, Finset.card_univ] using hh
      · rw [h]
        have hn : (-1 : ℤˣ) • (∏ j, (M.charmatrix.map f) (σ j) j) =
            -(∏ j, (M.charmatrix.map f) (σ j) j) := by
          rw [Units.smul_def]
          simp
        rwa [hn, bivariateLength_neg, ← Finset.card_univ (α := J)]
    _ = _ := by simp [Fintype.card_perm]

private theorem successorExponent_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (v : BasisExponents ι) :
    exponentWeight (successorExponent i v) ≤ 4 * Fintype.card ι + 1 := by
  unfold exponentWeight successorExponent
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : ι, 4 := Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (v j).isLt
    _ = _ := by simp [mul_comm]

/-- Each coordinate of a solution of the fifth-power equations satisfies
an integer bivariate polynomial. Its parameter-times-coordinate substitution
is nonzero because the underlying matrix characteristic polynomial is monic. -/
theorem exists_stationary_elimination {ι α : Type*} [Fintype ι] [Fintype α]
    (tail : ι → α → ι → ℕ) (c : ι → α → ℤ[X])
    (hd : ∀ i a, exponentWeight (tail i a) ≤ 3)
    (B : ℕ) (hB : 1 ≤ B) (hc : ∀ i, (∑ a, integerLength (c i a)) ≤ B) (i : ι) :
    let N := 5 ^ Fintype.card ι
    ∃ p : ParameterPolynomial, p ≠ 0 ∧
      bivariateLength p ≤ N.factorial * (B ^ (4 * Fintype.card ι + 1) + 1)^N ∧
      ∀ (t : ℝ) (y : ι → ℝ),
        (∀ j, (y j)^5 = ∑ a, (c j a).eval₂ (Int.castRingHom ℝ) t *
          monomialPoint y (tail j a)) →
        ∀ z, y i = t*z → evaluateParameters t z p = 0 := by
  classical
  choose b hb_length hb using fun v : BasisExponents ι =>
    exists_monomial_reduction tail c hd B hB hc (successorExponent i v)
  let M : Matrix (BasisExponents ι) (BasisExponents ι) ℤ[X] := fun u v => b u v
  dsimp
  refine ⟨scaledCharacteristic M, scaledCharacteristic_ne_zero M, ?_, ?_⟩
  · have h := scaledCharacteristic_length M (B ^ (4 * Fintype.card ι + 1)) (fun u v =>
      (hb_length u v).trans (Nat.pow_le_pow_right (by omega) (successorExponent_weight i u)))
    simpa only [Fintype.card_fun, Fintype.card_fin] using h
  intro t y hy z hz
  rw [evaluate_scaledCharacteristic, ← hz]
  let m : BasisExponents ι → ℝ := fun v => monomialPoint y (basisExponent v)
  let zeroExponent : BasisExponents ι := fun _ => 0
  have hzero : m zeroExponent = 1 := by simp [m, zeroExponent, monomialPoint, basisExponent]
  apply eigen_equation_eval_charpoly _ m _ zeroExponent hzero
  ext v
  change (∑ w, eval₂ (Int.castRingHom ℝ) t (b v w) * m w) = y i * m v
  rw [← monomialPoint_successor]
  exact (hb v ℝ (eval₂RingHom (Int.castRingHom ℝ) t) y hy).symm


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial Topology
open Polynomial Filter

private noncomputable def limitEvaluation (z t : ℝ) : ParameterPolynomial →+* ℝ :=
  ((aevalAeval z t : ParameterPolynomial →ₐ[ℤ] ℝ).toRingHom)

private theorem int_aeval_eq_eval₂ {x : ℝ} (p : ℤ[X]) :
    aeval x p = p.eval₂ (Int.castRingHom ℝ) x := rfl

private theorem limitEvaluation_eq (z t : ℝ) :
    limitEvaluation z t = evaluateParameters z t := by
  apply Polynomial.ringHom_ext
  · intro a
    change aevalAeval z t (C a) = _
    rw [aevalAeval_C, int_aeval_eq_eval₂]
    exact (eval₂_C (eval₂RingHom (Int.castRingHom ℝ) z) t).symm
  · change aevalAeval z t (X : ParameterPolynomial) = _
    rw [aevalAeval_Y]
    exact (eval₂_X (eval₂RingHom (Int.castRingHom ℝ) z) t).symm

private theorem evaluateParameters_swap (t z : ℝ) (p : ParameterPolynomial) :
    limitEvaluation z t (Bivariate.swap p) = evaluateParameters t z p := by
  change aevalAeval z t (Bivariate.swap p) = _
  rw [Bivariate.aevalAeval_swap]
  exact congrArg (fun f : ParameterPolynomial →+* ℝ => f p) (limitEvaluation_eq t z)

private theorem continuous_evaluateParameters (p : ParameterPolynomial) :
    Continuous (fun tz : ℝ × ℝ => evaluateParameters tz.1 tz.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | monomial n a =>
    simp only [evaluateParameters, coe_eval₂RingHom, eval₂_monomial]
    exact (a.continuous_eval₂ (Int.castRingHom ℝ)).comp continuous_fst |>.fun_mul
      (continuous_snd.pow n)

/-- The first nonzero coefficient in the parameter is an integer polynomial
in the coordinate and vanishes at any finite limit along nonzero parameters. -/
theorem root_of_parameter_limit (P : ParameterPolynomial) (hP : P ≠ 0)
    (t x : ℕ → ℝ) (q : ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 q)) (htnz : ∀ l, t l ≠ 0)
    (hroot : ∀ l, evaluateParameters (t l) (x l) P = 0) :
    ∃ d : ℕ, (Bivariate.swap P).coeff d ≠ 0 ∧
      ((Bivariate.swap P).coeff d).eval₂ (Int.castRingHom ℝ) q = 0 := by
  let S := Bivariate.swap P
  have hS : S ≠ 0 := (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hP
  let d := S.natTrailingDegree
  have hd : S.coeff d ≠ 0 :=
    Polynomial.mem_support_iff.mp (Polynomial.natTrailingDegree_mem_support_of_nonzero hS)
  have hdiv : X^d ∣ S := X_pow_dvd_iff.2 (fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj)
  obtain ⟨U,hU⟩ := hdiv
  have hconst : U.coeff 0 = S.coeff d := by
    rw [hU]
    simpa using (coeff_X_pow_mul U d 0).symm
  have hz (l : ℕ) : limitEvaluation (x l) (t l) U = 0 := by
    have h := hroot l
    rw [← evaluateParameters_swap] at h
    change limitEvaluation (x l) (t l) S = 0 at h
    rw [hU, map_mul, map_pow] at h
    have hX : limitEvaluation (x l) (t l) X = t l := aevalAeval_Y _ _
    rw [hX] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (htnz l))
  have heq (z t : ℝ) : limitEvaluation z t U =
      evaluateParameters t z (Bivariate.swap U) := by
    rw [← evaluateParameters_swap, Bivariate.swap_swap_apply]
  have hconv : Tendsto (fun l => limitEvaluation (x l) (t l) U) atTop
      (𝓝 (limitEvaluation q 0 U)) := by
    simp only [heq]
    exact (continuous_evaluateParameters (Bivariate.swap U)).continuousAt.tendsto.comp
      (ht.prodMk_nhds hx)
  have hval : limitEvaluation q 0 U = 0 := by
    simp only [hz] at hconv
    exact tendsto_nhds_unique hconv tendsto_const_nhds
  have hzero : limitEvaluation q 0 U = aeval q (U.coeff 0) := by
    rw [limitEvaluation_eq, int_aeval_eq_eval₂]
    exact eval₂_at_zero (f := eval₂RingHom (Int.castRingHom ℝ) q)
  rw [hzero, hconst, int_aeval_eq_eval₂] at hval
  exact ⟨d, hd, hval⟩


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial Topology
open MvPolynomial Filter

theorem active_square_degree {α ι : Type*} (p : α → MvPolynomial ι ℤ)
    (active : Finset α) (hd : ∀ a, (p a).totalDegree ≤ 2) :
    (∑ a ∈ active, p a ^ 2).totalDegree ≤ 4 := by
  classical
  induction active using Finset.induction_on with
  | empty => simp
  | insert a active ha ih =>
    rw [Finset.sum_insert ha]
    apply (totalDegree_add _ _).trans
    apply max_le _ ih
    rw [pow_two]
    exact (totalDegree_mul _ _).trans (by linarith [hd a])

end ReflexivityWalk

end

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open MvPolynomial Finset

private theorem cubic_card {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Fintype.card (CubicExponents ι) ≤ 4 ^ Fintype.card ι := by
  calc
    _ ≤ Fintype.card (ι → Fin 4) := Fintype.card_subtype_le _
    _ = _ := by simp

private theorem natAbs_sum {J : Type*} (s : Finset J) (f : J → ℤ) :
    (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem square_coeff_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℤ) (hc : ∀ u, (p.coeff u).natAbs ≤ 9)
    (m : ι →₀ ℕ) (hm : exponentWeight m ≤ 4) :
    ((p^2).coeff m).natAbs ≤ 81 * 5 ^ Fintype.card ι := by
  classical
  let s := Finset.antidiagonal m
  have hmem (x : (ι →₀ ℕ) × (ι →₀ ℕ)) (hx : x ∈ s) : x.1 + x.2 = m :=
    Finset.mem_antidiagonal.mp hx
  have hbound {x : (ι →₀ ℕ) × (ι →₀ ℕ)} (hx : x ∈ s) (i : ι) : x.1 i < 5 := by
    have h := congrArg (fun b : ι →₀ ℕ => b i) (hmem x hx)
    rw [Finsupp.add_apply] at h
    have hle := Finset.single_le_sum (f := fun j => m j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change m i ≤ exponentWeight m at hle
    omega
  have hcard : s.card ≤ 5 ^ Fintype.card ι := by
    let enc (x : s) : ι → Fin 5 := fun i => ⟨x.val.1 i,hbound x.property i⟩
    have hinj : Function.Injective enc := by
      intro x y hxy
      have hf : x.val.1 = y.val.1 := by
        ext i
        exact congrArg (fun f : ι → Fin 5 => (f i).val) hxy
      apply Subtype.ext
      apply Prod.ext hf
      have h := (hmem x.val x.property).trans (hmem y.val y.property).symm
      rw [hf] at h
      exact add_left_cancel h
    simpa using Fintype.card_le_of_injective enc hinj
  rw [pow_two, coeff_mul]
  calc
    _ ≤ ∑ x ∈ s, (p.coeff x.1 * p.coeff x.2).natAbs := natAbs_sum _ _
    _ ≤ ∑ _ ∈ s, 81 := by
      apply Finset.sum_le_sum
      intro x _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hc x.1) (hc x.2)
    _ = 81 * s.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

theorem stationary_tail_bounded {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : α → MvPolynomial ι ℤ) (A : Finset α) (hc : ∀ a u, (p a |>.coeff u).natAbs ≤ 9)
    (i : ι) :
    (∑ v : CubicExponents ι, integerLength
      (scaledTailCoefficient (pderiv i (∑ a ∈ A, p a ^ 2)) v)) ≤
      324 * Fintype.card α * 20 ^ Fintype.card ι := by
  classical
  have hpoint (v : CubicExponents ι) :
      integerLength (scaledTailCoefficient (pderiv i (∑ a ∈ A, p a ^ 2)) v) ≤
        324 * Fintype.card α * 5 ^ Fintype.card ι := by
    let m := asFinsupp (cubicExponent v)
    let e := m + Finsupp.single i 1
    have hv : exponentWeight (⇑m) ≤ 3 := v.2
    have hm : m i + 1 ≤ 4 := by
      have hle := Finset.single_le_sum (f := fun j => m j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change m i ≤ exponentWeight (⇑m) at hle
      omega
    have he : exponentWeight (⇑e) ≤ 4 := by
      have heq : exponentWeight (⇑e) = exponentWeight (⇑m) + 1 := by
        unfold exponentWeight e
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
        simp
      omega
    rw [scaledTailCoefficient, Polynomial.C_mul_X_pow_eq_monomial,
      integerLength_monomial, Int.natAbs_neg, coeff_pderiv, Int.natAbs_mul]
    change ((∑ a ∈ A, p a ^ 2).coeff e).natAbs * ((m i : ℤ) + 1).natAbs ≤ _
    have hn : ((m i : ℤ) + 1).natAbs = m i + 1 := by omega
    rw [hn, coeff_sum]
    have h₁ := (natAbs_sum A (fun a => (p a ^ 2).coeff e)).trans
      (Finset.sum_le_sum (fun a _ => square_coeff_bound (p a) (hc a) e he))
    have h₂ : (∑ _ ∈ A, 81 * 5^Fintype.card ι) ≤ Fintype.card α * (81 * 5^Fintype.card ι) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ A)
    exact (Nat.mul_le_mul (h₁.trans h₂) hm).trans (by ring_nf; omega)
  calc
    _ ≤ ∑ _ : CubicExponents ι, 324 * Fintype.card α * 5 ^ Fintype.card ι :=
      Finset.sum_le_sum (fun v _ => hpoint v)
    _ ≤ 4 ^ Fintype.card ι * (324 * Fintype.card α * 5 ^ Fintype.card ι) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ cubic_card
    _ = _ := by rw [show (20:ℕ)=4*5 by decide, mul_pow]; ring


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial Topology NNReal
open MvPolynomial Filter

private theorem integer_root_bound (p : ℤ[X]) (h : p ≠ 0) (L : ℕ)
    (hL : ∀ j, (p.coeff j).natAbs ≤ L) (x : ℝ)
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) :
    |x| < (L : ℝ) + 1 := by
  let f := Int.castRingHom ℝ
  let r := p.map f
  have hf : Function.Injective f := Int.cast_injective
  have hr : r ≠ 0 := fun h0 => h ((Polynomial.map_injective f hf) (by simpa only [Polynomial.map_zero] using h0))
  have hn (i : ℕ) : (‖r.coeff i‖₊ : ℝ) = ((p.coeff i).natAbs : ℝ) := by
    rw [coe_nnnorm, Real.norm_eq_abs, Polynomial.coeff_map]
    change |((p.coeff i : ℤ) : ℝ)| = _
    calc
      _ = (((|(p.coeff i)| : ℤ)) : ℝ) := Int.cast_abs.symm
      _ = _ := by
        have hcast := congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs (p.coeff i)).symm
        simpa only [Int.cast_natCast] using hcast
  have hlead : 1 ≤ (‖r.leadingCoeff‖₊ : ℝ) := by
    unfold Polynomial.leadingCoeff
    rw [hn, Polynomial.natDegree_map_eq_of_injective hf]
    exact_mod_cast Nat.succ_le_of_lt
      (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr h))
  have hsup : (Finset.range r.natDegree).sup (fun j => ‖r.coeff j‖₊) ≤ (L : ℝ≥0) := by
    apply Finset.sup_le
    intro j _
    apply NNReal.coe_le_coe.mp
    rw [hn]
    exact_mod_cast hL j
  have hcb : Polynomial.cauchyBound r ≤ (L : ℝ≥0) + 1 := by
    unfold Polynomial.cauchyBound
    apply add_le_add_left
    have hnorm : (1 : ℝ≥0) ≤ ‖r.leadingCoeff‖₊ := NNReal.coe_le_coe.mp hlead
    calc
      _ ≤ (Finset.range r.natDegree).sup (fun j => ‖r.coeff j‖₊) :=
        div_le_self zero_le hnorm
      _ ≤ _ := hsup
  have his : r.IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hx
  have result := (Polynomial.IsRoot.norm_lt_cauchyBound hr his).trans_le hcb
  have hreal : (‖x‖₊ : ℝ) < ((L : ℝ≥0) + 1 : ℝ≥0) := NNReal.coe_lt_coe.mpr result
  simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hreal

/-- An effective bound for a feasible point of a finite system of integer
quadratic inequalities with all coefficients of absolute value at most nine. -/
theorem exists_bounded_feasible {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → MvPolynomial ι ℤ) (hd : ∀ a, (p a).totalDegree ≤ 2)
    (hc : ∀ a u, ((p a).coeff u).natAbs ≤ 9)
    (x₀ : ι → ℝ) (h₀ : ∀ a, 0 ≤ intPolynomialValue x₀ (p a)) :
    let B : ℕ := 324 * Fintype.card α * 20 ^ Fintype.card ι + 1
    let N : ℕ := 5 ^ Fintype.card ι
    let L : ℕ := N.factorial * (B ^ (4 * Fintype.card ι + 1) + 1)^N
    ∃ q : ι → ℝ, (∀ a, 0 ≤ intPolynomialValue q (p a)) ∧
      ∀ i, |q i| < (L : ℝ) + 1 := by
  classical
  dsimp
  let B : ℕ := 324 * Fintype.card α * 20 ^ Fintype.card ι + 1
  let N : ℕ := 5 ^ Fintype.card ι
  let L : ℕ := N.factorial * (B ^ (4 * Fintype.card ι + 1) + 1)^N
  obtain ⟨q,x,t,A,hfeas,hx,ht,htpos,hs⟩ := stationary_approximation p x₀ h₀
  refine ⟨q,hfeas,fun i => ?_⟩
  let G : MvPolynomial ι ℤ := ∑ a ∈ A, p a ^ 2
  let g (j : ι) := pderiv j G
  have hg (j : ι) : (g j).totalDegree ≤ 3 :=
    partial_derivative_cubic j G (active_square_degree p A hd)
  obtain ⟨P,hP,hsize,hzero⟩ := exists_stationary_elimination
    (ι := ι) (fun _ => cubicExponent) (fun j => scaledTailCoefficient (g j))
    (fun _ v => v.2) B (by dsimp [B]; omega)
    (fun j => (stationary_tail_bounded p A hc j).trans (Nat.le_succ _)) i
  have hlim : Tendsto (fun l => x l i) atTop (𝓝 (q i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hx
  obtain ⟨d,h₁,h₂⟩ := root_of_parameter_limit P hP t (fun l => x l i) (q i) ht hlim
    (fun l => (htpos l).ne') (fun l => hzero (t l) (fun j => t l * x l j)
      (fun j => scaled_stationary_equations g hg (t l) (x l) (hs l) j) _ rfl)
  change |q i| < (L : ℝ) + 1
  apply integer_root_bound _ h₁ L _ _ h₂
  intro j
  rw [bivariate_coefficient_swap]
  exact (bivariateLength_coeff P j d).trans hsize


end ReflexivityWalk

end
