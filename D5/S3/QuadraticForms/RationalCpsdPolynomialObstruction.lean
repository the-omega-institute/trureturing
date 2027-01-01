/- GID: D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/RationalCpsdPolynomialObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Irreducible rational matrix annihilator with an exterior real conjugate obstructs positive-metric isometry sums. -/

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Ring.GeomSum
noncomputable section
open Matrix Polynomial
set_option autoImplicit false
namespace D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- A real conjugate of an irreducible annihilator of a nonempty rational square
matrix is necessarily a real eigenvalue of its entrywise realification. -/
theorem conjugate_eigenvector (X : Matrix n n ℚ) (p : ℚ[X])
    (hp : p.Monic) (hirr : Irreducible p) (hann : aeval X p = 0)
    (r : ℝ) (hr : (p.map (Rat.castHom ℝ)).IsRoot r) :
    ∃ v : n → ℝ, v ≠ 0 ∧ (X.map (Rat.castHom ℝ)) *ᵥ v = r • v := by
  have hm : p = minpoly ℚ X := minpoly.eq_of_irreducible_of_monic hirr hann hp
  have hd : p ∣ X.charpoly := by rw [hm]; exact X.minpoly_dvd_charpoly
  have hc : ((X.map (Rat.castHom ℝ)).charpoly).IsRoot r := by
    rw [Matrix.charpoly_map]
    exact hr.dvd (Polynomial.map_dvd _ hd)
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hc
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hc
  refine ⟨v,hv,?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hker
  have hs : (Matrix.scalar n r) *ᵥ v = r • v := by
    ext i
    simp [Matrix.scalar, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply]
  rw [hs] at hker
  exact hker.symm

/-- The actual positive matrix quadratic form of a real vector. -/
def metricQ (G : Matrix n n ℝ) (v : n → ℝ) : ℝ := v ⬝ᵥ (G *ᵥ v)

omit [DecidableEq n] [Nonempty n] in
theorem metricQ_nonneg (G : Matrix n n ℝ) (hG : G.PosDef) (v : n → ℝ) :
    0 ≤ metricQ G v := by
  by_cases h : v = 0
  · simp [h,metricQ]
  · have h' := hG.dotProduct_mulVec_pos h
    simpa [metricQ] using h'.le

omit [DecidableEq n] [Nonempty n] in
theorem metricQ_smul (G : Matrix n n ℝ) (r : ℝ) (v : n → ℝ) :
    metricQ G (r • v) = r^2 * metricQ G v := by
  simp [metricQ, Matrix.mulVec_smul, smul_eq_mul, pow_two, mul_assoc]

omit [DecidableEq n] [Nonempty n] in
theorem metricQ_parallelogram (G : Matrix n n ℝ) (v w : n → ℝ) :
    metricQ G (v+w) + metricQ G (v-w) = 2 * metricQ G v + 2 * metricQ G w := by
  simp only [metricQ, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub]
  ring

omit [DecidableEq n] [Nonempty n] in
/-- Positive-metric isometry imposed as its genuine matrix congruence equation. -/
theorem metricQ_isometry (G U : Matrix n n ℝ) (hU : Uᵀ * G * U = G)
    (v : n → ℝ) : metricQ G (U *ᵥ v) = metricQ G v := by
  unfold metricQ
  rw [Matrix.dotProduct_mulVec]
  rw [Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU]

omit [DecidableEq n] [Nonempty n] in
/-- Any real eigenvalue of the sum of two isometries of the same positive metric
belongs to [-2,2], from the actual positive quadratic form. -/
theorem isometry_sum_eigenvalue_bound (G U V : Matrix n n ℝ) (hG : G.PosDef)
    (hU : ∀ v, metricQ G (U *ᵥ v) = metricQ G v)
    (hV : ∀ v, metricQ G (V *ᵥ v) = metricQ G v)
    (r : ℝ) (v : n → ℝ) (hv : v ≠ 0)
    (he : (U + V) *ᵥ v = r • v) : -2 ≤ r ∧ r ≤ 2 := by
  have hpos : 0 < metricQ G v := by simpa [metricQ] using hG.dotProduct_mulVec_pos hv
  have hnv := metricQ_nonneg G hG (U *ᵥ v - V *ᵥ v)
  have hpar := metricQ_parallelogram G (U *ᵥ v) (V *ᵥ v)
  rw [hU, hV, ← Matrix.add_mulVec, he, metricQ_smul] at hpar
  have hsq : r^2 ≤ 4 := by
    by_contra! h
    have hm := mul_pos hpos (sub_pos.mpr h)
    nlinarith
  constructor <;> nlinarith

/-- Cone-level obstruction for rational isometries in a genuine real positive
metric, via an irreducible polynomial with a conjugate outside [-2,2]. -/
theorem no_rational_isometry_sum_annihilator (U V : Matrix n n ℚ)
    (G : Matrix n n ℝ) (hG : G.PosDef)
    (hU : (U.map (Rat.castHom ℝ))ᵀ * G * U.map (Rat.castHom ℝ) = G)
    (hV : (V.map (Rat.castHom ℝ))ᵀ * G * V.map (Rat.castHom ℝ) = G)
    (p : ℚ[X]) (hp : p.Monic) (hirr : Irreducible p) (hann : aeval (U+V) p = 0)
    (r : ℝ) (hr : (p.map (Rat.castHom ℝ)).IsRoot r) (hout : 2 < r) : False := by
  obtain ⟨v,hv,he⟩ := conjugate_eigenvector (U+V) p hp hirr hann r hr
  have he' : (U.map (Rat.castHom ℝ)+V.map (Rat.castHom ℝ)) *ᵥ v = r • v := by
    simpa [Matrix.map_add] using he
  have h := isometry_sum_eigenvalue_bound G (U.map (Rat.castHom ℝ))
    (V.map (Rat.castHom ℝ)) hG (metricQ_isometry G _ hU) (metricQ_isometry G _ hV) r v hv he'
  exact (not_lt_of_ge h.2) hout

end D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction
open Polynomial
namespace D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction

noncomputable def f5 : (ZMod 2)[X] := X^5 + X^3 + 1

private theorem deg5 : f5.natDegree = 5 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold f5
    compute_degree!
  · norm_num [f5, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

private theorem monic5 : f5.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, deg5]
  norm_num [f5, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

private theorem not_dvd_f5 (q : (ZMod 2)[X]) (hd : 0 < q.natDegree)
    (a b : (ZMod 2)[X]) (h : q*a + f5*b = 1) : ¬ q ∣ f5 := by
  intro hq
  have h1 : q ∣ (1 : (ZMod 2)[X]) := h ▸ dvd_add (dvd_mul_right q a) (dvd_mul_of_dvd_left hq b)
  exact (ne_of_gt hd) (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h1))

private theorem zmod2_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem irreducible_f5 : Irreducible f5 := by
  apply (monic5.irreducible_iff_lt_natDegree_lt (by intro h; simpa [h] using deg5)).2
  intro q hq hd
  rw [Finset.mem_Ioc, deg5] at hd
  have hd' : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hd' with h1|h2
  · have hq1 := hq.eq_X_add_C h1
    rcases zmod2_cases (q.coeff 0) with h0|h0
    · simp [h0] at hq1
      apply not_dvd_f5 q hd.1 (X^4+X^2) 1
      rw [hq1]
      unfold f5
      ring_nf
      have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      simp [htwo]
    · simp [h0] at hq1
      apply not_dvd_f5 q hd.1 (X^4+X^3) 1
      rw [hq1]
      unfold f5
      ring_nf
      have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      simp [htwo]
  · have hq2 : q = X^2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow, h2]
      have hc := hq.coeff_natDegree
      rw [h2] at hc
      simp [Finset.sum_range_succ, hc]
      ring
    rcases zmod2_cases (q.coeff 1) with ha|ha <;> rcases zmod2_cases (q.coeff 0) with hb|hb
    · simp [ha,hb] at hq2
      apply not_dvd_f5 q hd.1 (X^3+X) 1
      rw [hq2]
      unfold f5
      ring_nf
      have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      simp [htwo]
    · simp [ha,hb] at hq2
      apply not_dvd_f5 q hd.1 (X^3) 1
      rw [hq2]
      unfold f5
      ring_nf
      have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      simp [htwo]
    · simp [ha,hb] at hq2
      apply not_dvd_f5 q hd.1 (X^3+X^2) 1
      rw [hq2]
      unfold f5
      ring_nf
      have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      simp [htwo]
    · simp [ha,hb] at hq2
      apply not_dvd_f5 q hd.1 (X^4+X^3+X^2+1) X
      rw [hq2]
      unfold f5
      ring_nf
      have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      simp [htwo, show (4 : (ZMod 2)[X]) = 0 by rw [show (4 : (ZMod 2)[X]) = 2*2 by ring, htwo, zero_mul]]

/-- The literal integer polynomial of #2117. -/
noncomputable def p5Z : ℤ[X] := X^5 - 5*X^3 + 4*X - 1

noncomputable def p5Q : ℚ[X] := p5Z.map (Int.castRingHom ℚ)

private theorem p5Z_degree : p5Z.natDegree = 5 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold p5Z
    compute_degree!
  · norm_num [p5Z, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

private theorem p5Z_monic : p5Z.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, p5Z_degree]
  norm_num [p5Z, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

private theorem p5Z_mod2 : p5Z.map (Int.castRingHom (ZMod 2)) = f5 := by
  simp [p5Z,f5]
  ring_nf
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  linear_combination (2*X - 3*X^3 - 1) * htwo

private theorem p5Z_irreducible : Irreducible p5Z := by
  apply p5Z_monic.irreducible_iff_natDegree.mpr
  refine ⟨?_,?_⟩
  · intro h; simpa [h] using p5Z_degree
  · intro f g hf hg hfg
    have hmap : (f.map (Int.castRingHom (ZMod 2))) * (g.map (Int.castRingHom (ZMod 2))) = f5 := by
      rw [← Polynomial.map_mul, hfg, p5Z_mod2]
    have hh := (monic5.irreducible_iff_natDegree.mp irreducible_f5).2 _ _
      (hf.map _) (hg.map _) hmap
    simpa [hf.natDegree_map, hg.natDegree_map] using hh

theorem p5Q_irreducible : Irreducible p5Q :=
  (p5Z_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp p5Z_irreducible

theorem p5Q_monic : p5Q.Monic := p5Z_monic.map _

end D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction

namespace D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction

/-- The literal irreducible switch polynomial of #2121. -/
noncomputable def p6Q : ℚ[X] := X^6 - 6*X^4 + 9*X^2 - C (4/5) * X - C (13/5)

private theorem p5_eval_two : (p5Q.map (Rat.castHom ℝ)).eval 2 = -1 := by
  norm_num [p5Q,p5Z]

private theorem p5_eval_three : (p5Q.map (Rat.castHom ℝ)).eval 3 = 119 := by
  norm_num [p5Q,p5Z]

private theorem p6_eval_two : (p6Q.map (Rat.castHom ℝ)).eval 2 = -1/5 := by
  norm_num [p6Q]

private theorem p6_eval_three : (p6Q.map (Rat.castHom ℝ)).eval 3 = 319 := by
  norm_num [p6Q]

/-- Sign changes at 2 and 3 provide a real root strictly outside the closed
isometry spectral interval. -/
theorem outside_root_of_sign_change (p : ℚ[X])
    (h2 : (p.map (Rat.castHom ℝ)).eval 2 < 0)
    (h3 : 0 < (p.map (Rat.castHom ℝ)).eval 3) :
    ∃ r : ℝ, 2 < r ∧ r ≤ 3 ∧ (p.map (Rat.castHom ℝ)).IsRoot r := by
  let f : ℝ → ℝ := fun x => (p.map (Rat.castHom ℝ)).eval x
  have hc : Continuous f := (p.map (Rat.castHom ℝ)).continuous
  have hi := intermediate_value_Icc (show (2:ℝ) ≤ 3 by norm_num) hc.continuousOn
  have hz : 0 ∈ Set.Icc (f 2) (f 3) := ⟨h2.le,h3.le⟩
  obtain ⟨r,hr,hf⟩ := hi hz
  refine ⟨r,?_,hr.2,?_⟩
  · refine lt_of_le_of_ne hr.1 ?_
    intro h
    subst r
    exact h2.ne hf
  · exact hf

theorem p5_outside_root : ∃ r : ℝ, 2 < r ∧ r ≤ 3 ∧ (p5Q.map (Rat.castHom ℝ)).IsRoot r :=
  outside_root_of_sign_change p5Q (by rw [p5_eval_two]; norm_num) (by rw [p5_eval_three]; norm_num)

theorem p6_outside_root : ∃ r : ℝ, 2 < r ∧ r ≤ 3 ∧ (p6Q.map (Rat.castHom ℝ)).IsRoot r :=
  outside_root_of_sign_change p6Q (by rw [p6_eval_two]; norm_num) (by rw [p6_eval_three]; norm_num)

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
/-- For inverse matrices U,V, powers satisfy the literal Chebyshev recurrence. -/
theorem inverse_power_recurrence (U V : Matrix n n ℚ)
    (hUV : U*V=1) (hVU : V*U=1) (k : ℕ) :
    (U+V)*(U^(k+1)+V^(k+1)) = U^(k+2)+V^(k+2)+(U^k+V^k) := by
  have h1 : U*V^(k+1) = V^k := by rw [pow_succ', ← mul_assoc, hUV, one_mul]
  have h2 : V*U^(k+1) = U^k := by rw [pow_succ', ← mul_assoc, hVU, one_mul]
  have h3 : U*U^(k+1) = U^(k+2) := (pow_succ' U (k+1)).symm
  have h4 : V*V^(k+1) = V^(k+2) := (pow_succ' V (k+1)).symm
  rw [mul_add,add_mul,add_mul,h1,h2,h3,h4]
  abel

omit [Nonempty n] in
omit [Nonempty n] in
/-- Literal fifth polynomial annihilator follows from the special-edge
holonomy identity without postulating an annihilation certificate. -/
theorem fifth_annihilator (U V : Matrix n n ℚ) (hUV : U*V=1) (hVU : V*U=1)
    (h5 : U^5+V^5 = U+V+1) : aeval (U+V) p5Q = 0 := by
  let X : Matrix n n ℚ := U+V
  have h2 : U^2+V^2 = X^2-2 := by
    have h := inverse_power_recurrence U V hUV hVU 0
    simp only [Nat.zero_add, pow_one, pow_zero] at h
    change X*X = U^2+V^2+(1+1) at h
    rw [show X^2 = X*X from pow_two X,h, one_add_one_eq_two, add_sub_cancel_right]
  have h3 : U^3+V^3 = X^3-3*X := by
    have h := inverse_power_recurrence U V hUV hVU 1
    simp only [Nat.reduceAdd,pow_one] at h
    change X*(U^2+V^2) = U^3+V^3+X at h
    rw [h2] at h
    calc U^3+V^3 = X*(X^2-2)-X := by rw [h]; abel
         _ = X^3-3*X := by noncomm_ring
  have h4 : U^4+V^4 = X^4-4*X^2+2 := by
    have h := inverse_power_recurrence U V hUV hVU 2
    norm_num only [Nat.reduceAdd] at h
    change X*(U^3+V^3) = U^4+V^4+(U^2+V^2) at h
    rw [h2,h3] at h
    calc U^4+V^4 = X*(X^3-3*X)-(X^2-2) := by rw [h]; abel
         _ = X^4-4*X^2+2 := by noncomm_ring
  have h5' : U^5+V^5 = X^5-5*X^3+5*X := by
    have h := inverse_power_recurrence U V hUV hVU 3
    norm_num only [Nat.reduceAdd] at h
    change X*(U^4+V^4) = U^5+V^5+(U^3+V^3) at h
    rw [h3,h4] at h
    calc U^5+V^5 = X*(X^4-4*X^2+2)-(X^3-3*X) := by rw [h]; abel
         _ = X^5-5*X^3+5*X := by noncomm_ring
  change U^5+V^5 = X+1 at h5
  rw [h5'] at h5
  have he : aeval X p5Q = X^5-5*X^3+4*X-1 := by
    simp [p5Q,p5Z, map_ofNat]
  change aeval X p5Q = 0
  rw [he]
  calc X^5-5*X^3+4*X-1 = (X^5-5*X^3+5*X)-(X+1) := by noncomm_ring
       _ = 0 := sub_eq_zero.mpr h5

/-- The actual #2117 polynomial obstruction, with irreducibility and exterior
root both proved, excludes all finite nonempty rational isometry widths. -/
theorem no_p5_holonomy (U V : Matrix n n ℚ) (G : Matrix n n ℝ) (hG : G.PosDef)
    (hU : (U.map (Rat.castHom ℝ))ᵀ * G * U.map (Rat.castHom ℝ) = G)
    (hV : (V.map (Rat.castHom ℝ))ᵀ * G * V.map (Rat.castHom ℝ) = G)
    (hUV : U*V=1) (hVU : V*U=1) (h5 : U^5+V^5 = U+V+1) : False := by
  obtain ⟨r,hr,_,hroot⟩ := p5_outside_root
  exact no_rational_isometry_sum_annihilator U V G hG hU hV p5Q p5Q_monic p5Q_irreducible
    (fifth_annihilator U V hUV hVU h5) r hroot hr

end D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction
open Polynomial
namespace D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem finite_root_power (g : (ZMod 7)[X]) (hg : Irreducible g) :
    g ∣ X^(7^g.natDegree)-X := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have : FiniteDimensional (ZMod 7) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 7)
  let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = 7^g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
    have hdim : Module.finrank (ZMod 7) (AdjoinRoot g) = g.natDegree :=
      finrank_quotient_span_eq_natDegree
    rw [hdim]
  have hp := FiniteField.pow_card (AdjoinRoot.root g)
  rw [hcard] at hp
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  simpa using sub_eq_zero.mpr hp

private noncomputable def f6 : (ZMod 7)[X] := X^6+X^4+2*X^2+2*X+3
private theorem f6_deg : f6.natDegree=6 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold f6; compute_degree!
  · norm_num [f6, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
private theorem f6_monic : f6.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, f6_deg]
  norm_num [f6, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one]

private noncomputable def r1 : (ZMod 7)[X] := -X^5 - 2*X^3 - 2*X^2 - 3*X
private theorem step1 : f6 ∣ X^7-r1 := by
  refine ⟨X,?_⟩
  unfold f6 r1
  have h7 : (7 : (ZMod 7)[X])=0 := CharP.cast_eq_zero _ 7
  linear_combination (0) * h7
private theorem coprime1 (g : (ZMod 7)[X]) (h : g∣f6) (hr : g∣r1-X) : IsUnit g := by
  have he : f6*(-X^4 - 3*X^3 + X - 2) + (r1-X)*(-X^5 - 3*X^4 + X^3 - X^2 - 3*X - 2) = 1 := by
    unfold f6 r1
    have h7 : (7 : (ZMod 7)[X])=0 := CharP.cast_eq_zero _ 7
    linear_combination (X^7 + X^6 + X^5 - X^4 + X^3 + 2*X^2 + X - 1) * h7
  exact isUnit_of_dvd_one (he ▸ dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hr _))

private noncomputable def r2 : (ZMod 7)[X] := -2*X^5 + 2*X^4 + X^3 - X^2 - X + 3
private theorem step2 : f6 ∣ r1^7-r2 := by
  refine ⟨-X^29 + X^27 + X^25 + 2*X^24 + 3*X^22 + 2*X^21 - 2*X^20 - 2*X^19 - 3*X^18 - X^17 + X^16 + X^15 + X^14 - X^13 + X^12 - X^10 - 3*X^9 + 3*X^8 - 3*X^7 + 3*X^6 - 3*X^5 - 2*X^3 - 2*X^2 + X - 1,?_⟩
  unfold f6 r2 r1
  have h7 : (7 : (ZMod 7)[X])=0 := CharP.cast_eq_zero _ 7
  linear_combination (-2*X^33 - 2*X^32 - 15*X^31 - 24*X^30 - 88*X^29 - 157*X^28 - 408*X^27 - 721*X^26 - 1507*X^25 - 2511*X^24 - 4480*X^23 - 6865*X^22 - 10674*X^21 - 14822*X^20 - 20299*X^19 - 25215*X^18 - 30278*X^17 - 33151*X^16 - 34517*X^15 - 32491*X^14 - 28487*X^13 - 22141*X^12 - 15523*X^11 - 9072*X^10 - 4372*X^9 - 1459*X^8 - 311*X^7 + 2*X^5 + X^4 + X^3 + X^2) * h7
private theorem coprime2 (g : (ZMod 7)[X]) (h : g∣f6) (hr : g∣r2-X) : IsUnit g := by
  have he : f6*(-2*X^4 - 2*X^3 - 2*X^2 - 3*X + 2) + (r2-X)*(-X^5 - 2*X^4 - X^3 + 3*X^2 - X + 3) = 1 := by
    unfold f6 r2
    have h7 : (7 : (ZMod 7)[X])=0 := CharP.cast_eq_zero _ 7
    linear_combination (-X^8 - 2*X^7 + X^6 - 2*X^5 - 2*X^4 - 3*X^3 - 2*X + 2) * h7
  exact isUnit_of_dvd_one (he ▸ dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hr _))

private noncomputable def r3 : (ZMod 7)[X] := 2*X^5 + 3*X^4 + 2*X^2 + X
private theorem step3 : f6 ∣ r2^7-r3 := by
  refine ⟨-2*X^29 + 2*X^27 + 2*X^25 - 3*X^24 + X^22 - 3*X^21 + X^20 + 3*X^19 - X^18 + X^17 + 2*X^16 + X^15 - 2*X^14 - 3*X^13 - X^12 + X^11 - 3*X^10 - X^9 + 2*X^8 + 3*X^7 - 2*X^6 + 2*X^5 + 2*X^4 - 2*X^3 - 3*X^2 - X + 1,?_⟩
  unfold f6 r3 r2
  have h7 : (7 : (ZMod 7)[X])=0 := CharP.cast_eq_zero _ 7
  linear_combination (-18*X^35 + 128*X^34 - 320*X^33 + 192*X^32 + 544*X^31 - 607*X^30 - 1744*X^29 + 3906*X^28 - 73*X^27 - 6568*X^26 + 2260*X^25 + 12693*X^24 - 13162*X^23 - 10146*X^22 + 20874*X^21 + 7672*X^20 - 33839*X^19 + 8844*X^18 + 31030*X^17 - 17771*X^16 - 28335*X^15 + 30801*X^14 + 11127*X^13 - 26553*X^12 - 2800*X^11 + 22909*X^10 - 7251*X^9 - 10775*X^8 + 5984*X^7 + 5322*X^6 - 5320*X^5 - 351*X^4 + 1784*X^3 + X^2 - 729*X + 312) * h7
private theorem coprime3 (g : (ZMod 7)[X]) (h : g∣f6) (hr : g∣r3-X) : IsUnit g := by
  have he : f6*(X^4 - 2*X^3 + X^2 - X - 2) + (r3-X)*(3*X^5 - X^3 + 3*X - 2) = 1 := by
    unfold f6 r3
    have h7 : (7 : (ZMod 7)[X])=0 := CharP.cast_eq_zero _ 7
    linear_combination (X^10 + X^9 + X^6 - X^4 - X^2 - X - 1) * h7
  exact isUnit_of_dvd_one (he ▸ dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hr _))
private theorem residue2 : f6 ∣ X^(7^2)-r2 := by
  have h := dvd_trans step1 (sub_dvd_pow_sub_pow (X^7 : (ZMod 7)[X]) r1 7)
  have h' := dvd_add h step2
  convert h' using 1
  ring
private theorem residue3 : f6 ∣ X^(7^3)-r3 := by
  have h := dvd_trans residue2 (sub_dvd_pow_sub_pow (X^(7^2) : (ZMod 7)[X]) r2 7)
  have h' := dvd_add h step3
  convert h' using 1
  ring

private theorem f6_irreducible : Irreducible f6 := by
  apply (f6_monic.irreducible_iff_lt_natDegree_lt (by intro h; simpa [h] using f6_deg)).2
  intro q hq hd hdiv
  rw [Finset.mem_Ioc,f6_deg] at hd
  obtain ⟨g,hg,hgq⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu => hd.1.ne' (Polynomial.natDegree_eq_zero_of_isUnit hu)) hq.ne_zero
  have hgf := dvd_trans hgq hdiv
  have hpow := finite_root_power g hg
  have hdeg := hg.natDegree_pos
  have hle := Polynomial.natDegree_le_of_dvd hgq hq.ne_zero
  have hcases : g.natDegree=1 ∨ g.natDegree=2 ∨ g.natDegree=3 := by omega
  rcases hcases with he|he|he
  · rw [he] at hpow
    have h := dvd_sub hpow (dvd_trans hgf step1)
    apply hg.not_isUnit (coprime1 g hgf ?_)
    convert h using 1
    ring
  · rw [he] at hpow
    have h := dvd_sub hpow (dvd_trans hgf residue2)
    apply hg.not_isUnit (coprime2 g hgf ?_)
    convert h using 1
    ring
  · rw [he] at hpow
    have h := dvd_sub hpow (dvd_trans hgf residue3)
    apply hg.not_isUnit (coprime3 g hgf ?_)
    convert h using 1
    ring

/-- Primitive integer lift of the degree-six promised-real switch polynomial. -/
noncomputable def p6Z : ℤ[X] := C 5*X^6-C 30*X^4+C 45*X^2-C 4*X-C 13

private theorem p6Z_coeff6 : p6Z.coeff 6 = 5 := by
  norm_num [p6Z, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
private theorem p6Z_coeff1 : p6Z.coeff 1 = -4 := by
  norm_num [p6Z, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
private theorem p6Z_deg : p6Z.natDegree=6 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold p6Z; compute_degree!
  · rw [p6Z_coeff6]; norm_num
private theorem p6Z_lead : p6Z.leadingCoeff = 5 := by
  rw [leadingCoeff,p6Z_deg,p6Z_coeff6]
private theorem p6Z_primitive : p6Z.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro a ha
  have h5 := (C_dvd_iff_dvd_coeff a p6Z).mp ha 6
  have h4 := (C_dvd_iff_dvd_coeff a p6Z).mp ha 1
  rw [p6Z_coeff6] at h5
  rw [p6Z_coeff1] at h4
  have h1 := dvd_add h5 h4
  norm_num at h1
  exact isUnit_of_dvd_one h1

private theorem p6Z_mod7 : p6Z.map (Int.castRingHom (ZMod 7)) = C 5 * f6 := by
  simp [p6Z,f6,Polynomial.C_ofNat]
  ring_nf
  have h7 : (7 : (ZMod 7)[X])=0 := CharP.cast_eq_zero _ 7
  linear_combination (-5*X^4+5*X^2-2*X-4) * h7

private theorem p6Z_mod7_irred : Irreducible (p6Z.map (Int.castRingHom (ZMod 7))) := by
  rw [p6Z_mod7, irreducible_mul_iff]
  right
  refine ⟨f6_irreducible, isUnit_C.mpr ?_⟩
  apply isUnit_iff_ne_zero.mpr
  decide

/-- Primitive integral polynomial irreducibility lifts from the mod-prime
image when the leading coefficient does not vanish. -/
private theorem primitive_irred_of_mod7 {P : ℤ[X]} (hp : P.IsPrimitive)
    (hl : (Int.castRingHom (ZMod 7)) P.leadingCoeff ≠ 0)
    (hi : Irreducible (P.map (Int.castRingHom (ZMod 7)))) : Irreducible P := by
  let φ := Int.castRingHom (ZMod 7)
  refine ⟨fun h => hi.not_isUnit (IsUnit.map (Polynomial.mapRingHom φ) h),?_⟩
  intro a b hab
  have hmap : P.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hlead : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rw [← map_mul, ← leadingCoeff_mul, ← hab]
    exact hl
  rcases hi.isUnit_or_isUnit hmap with ha|hb
  · left
    have hdeg : (a.map φ).natDegree=a.natDegree := natDegree_map_eq_iff.mpr (Or.inl (left_ne_zero_of_mul hlead))
    have hd : a.natDegree=0 := by rw [← hdeg]; exact natDegree_eq_zero_of_isUnit ha
    have hc := eq_C_of_natDegree_eq_zero hd
    have hdvd : C (a.coeff 0) ∣ P := by rw [←hc,hab]; exact dvd_mul_right a b
    rw [hc]
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hp) _ hdvd)
  · right
    have hdeg : (b.map φ).natDegree=b.natDegree := natDegree_map_eq_iff.mpr (Or.inl (right_ne_zero_of_mul hlead))
    have hd : b.natDegree=0 := by rw [← hdeg]; exact natDegree_eq_zero_of_isUnit hb
    have hc := eq_C_of_natDegree_eq_zero hd
    have hdvd : C (b.coeff 0) ∣ P := by rw [←hc,hab]; exact dvd_mul_left b a
    rw [hc]
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hp) _ hdvd)

private theorem p6Z_irred : Irreducible p6Z := by
  apply primitive_irred_of_mod7 p6Z_primitive _ p6Z_mod7_irred
  rw [p6Z_lead]
  decide

private noncomputable def p6Q' : ℚ[X] := X^6 - C 6*X^4 + C 9*X^2 - C (4/5) * X - C (13/5)

private theorem p6Q'_irreducible : Irreducible p6Q' := by
  have h := (p6Z_primitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp p6Z_irred
  have hmap : p6Z.map (Int.castRingHom ℚ) = C 5 * p6Q' := by
    simp only [p6Z,p6Q',Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,mul_sub,mul_add,← mul_assoc,← C_mul]
    norm_num
  rw [algebraMap_int_eq,hmap, irreducible_mul_iff] at h
  rcases h with h|h
  · exact (h.1.not_isUnit (isUnit_C.mpr (by norm_num))).elim
  · exact h.1

theorem p6Q_irreducible : Irreducible p6Q := by
  have h : p6Q' = p6Q := by simp [p6Q',p6Q,Polynomial.C_ofNat]
  rw [←h]
  exact p6Q'_irreducible
end D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction

namespace D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
/-- Any irreducible polynomial with a root outside the positive-isometry sum
spectral interval is coprime to the actual rational matrix characteristic polynomial. -/
theorem exterior_annihilator_left_inverse (U V : Matrix n n ℚ)
    (G : Matrix n n ℝ) (hG : G.PosDef)
    (hU : (U.map (Rat.castHom ℝ))ᵀ * G * U.map (Rat.castHom ℝ) = G)
    (hV : (V.map (Rat.castHom ℝ))ᵀ * G * V.map (Rat.castHom ℝ) = G)
    (p : ℚ[X]) (hirr : Irreducible p)
    (r : ℝ) (hr : (p.map (Rat.castHom ℝ)).IsRoot r) (hout : 2 < r) :
    ∃ B : Matrix n n ℚ, B * aeval (U+V) p = 1 := by
  have hnd : ¬ p ∣ (U+V).charpoly := by
    intro hd
    have hc : (((U+V).map (Rat.castHom ℝ)).charpoly).IsRoot r := by
      rw [Matrix.charpoly_map]
      exact hr.dvd (Polynomial.map_dvd _ hd)
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hc
    obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hc
    rw [Matrix.sub_mulVec,sub_eq_zero] at hker
    have hs : (Matrix.scalar n r) *ᵥ v = r • v := by
      ext i
      simp [Matrix.scalar, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply]
    rw [hs] at hker
    have he : (U.map (Rat.castHom ℝ)+V.map (Rat.castHom ℝ)) *ᵥ v = r • v := by
      simpa [Matrix.map_add] using hker.symm
    have hb := isometry_sum_eigenvalue_bound G (U.map (Rat.castHom ℝ))
      (V.map (Rat.castHom ℝ)) hG (metricQ_isometry G _ hU) (metricQ_isometry G _ hV) r v hv he
    exact (not_lt_of_ge hb.2) hout
  have hc := (hirr.isCoprime_or_dvd (U+V).charpoly).resolve_right hnd
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨aeval (U+V) a,?_⟩
  have hh := congrArg (aeval (U+V)) hab
  simpa [Matrix.aeval_self_charpoly] using hh

omit [Nonempty n] in
/-- Sixth power expression from inverse transport holonomy. -/
theorem sixth_expansion (U V : Matrix n n ℚ) (hUV : U*V=1) (hVU : V*U=1) :
    U^6+V^6 = (U+V)^6-6*(U+V)^4+9*(U+V)^2-2 := by
  let X : Matrix n n ℚ := U+V
  have h2 : U^2+V^2 = X^2-2 := by
    have h := inverse_power_recurrence U V hUV hVU 0
    simp only [Nat.zero_add, pow_one, pow_zero] at h
    change X*X = U^2+V^2+(1+1) at h
    rw [show X^2 = X*X from pow_two X,h, one_add_one_eq_two, add_sub_cancel_right]
  have h3 : U^3+V^3 = X^3-3*X := by
    have h := inverse_power_recurrence U V hUV hVU 1
    simp only [Nat.reduceAdd,pow_one] at h
    change X*(U^2+V^2) = U^3+V^3+X at h
    rw [h2] at h
    calc U^3+V^3 = X*(X^2-2)-X := by rw [h]; abel
         _ = X^3-3*X := by noncomm_ring
  have h4 : U^4+V^4 = X^4-4*X^2+2 := by
    have h := inverse_power_recurrence U V hUV hVU 2
    norm_num only [Nat.reduceAdd] at h
    change X*(U^3+V^3) = U^4+V^4+(U^2+V^2) at h
    rw [h2,h3] at h
    calc U^4+V^4 = X*(X^3-3*X)-(X^2-2) := by rw [h]; abel
         _ = X^4-4*X^2+2 := by noncomm_ring
  have h5' : U^5+V^5 = X^5-5*X^3+5*X := by
    have h := inverse_power_recurrence U V hUV hVU 3
    norm_num only [Nat.reduceAdd] at h
    change X*(U^4+V^4) = U^5+V^5+(U^3+V^3) at h
    rw [h3,h4] at h
    calc U^5+V^5 = X*(X^4-4*X^2+2)-(X^3-3*X) := by rw [h]; abel
         _ = X^5-5*X^3+5*X := by noncomm_ring
  have h := inverse_power_recurrence U V hUV hVU 4
  norm_num only [Nat.reduceAdd] at h
  change X*(U^5+V^5) = U^6+V^6+(U^4+V^4) at h
  rw [h4,h5'] at h
  change U^6+V^6 = X^6-6*X^4+9*X^2-2
  calc U^6+V^6 = X*(X^5-5*X^3+5*X)-(X^4-4*X^2+2) := by rw [h]; abel
       _ = X^6-6*X^4+9*X^2-2 := by noncomm_ring

omit [Nonempty n] in
/-- Exact p6 switch identity on arbitrary rational inverse transports. -/
theorem sixth_switch_polynomial (U V J : Matrix n n ℚ) (hUV : U*V=1) (hVU : V*U=1)
    (h6 : U^6+V^6 = (4/5 : ℚ) • (U+V) + (3/5 : ℚ) • J) :
    aeval (U+V) p6Q = (3/5 : ℚ) • (J-1) := by
  let X : Matrix n n ℚ := U+V
  have h := sixth_expansion U V hUV hVU
  change U^6+V^6 = X^6-6*X^4+9*X^2-2 at h
  change U^6+V^6 = (4/5 : ℚ) • X + (3/5 : ℚ) • J at h6
  have h' := h.symm.trans h6
  change aeval X p6Q = _
  simp [p6Q, map_ofNat, Algebra.smul_def] at *
  -- rational scalar coefficients commute with every matrix
  have hA : (algebraMap ℚ (Matrix n n ℚ)) (13/5) = 2 +
      (algebraMap ℚ (Matrix n n ℚ)) (3/5) := by
    rw [← map_ofNat (algebraMap ℚ (Matrix n n ℚ)) 2, ← map_add]
    norm_num
  rw [hA]
  calc X^6-6*X^4+9*X^2-(algebraMap ℚ (Matrix n n ℚ)) (4/5)*X-
      (2+(algebraMap ℚ (Matrix n n ℚ)) (3/5)) =
      (X^6-6*X^4+9*X^2-2)-(algebraMap ℚ (Matrix n n ℚ)) (4/5)*X-
      (algebraMap ℚ (Matrix n n ℚ)) (3/5) := by noncomm_ring
    _ = _ := by rw [h']; noncomm_ring

omit [Nonempty n] in
/-- The literal #2121 rational switch forces the central-involution image to
be negative identity, without needing to choose a basis of its plus eigenspace. -/
theorem promised_real_switch_forces_negative (U V J : Matrix n n ℚ)
    (G : Matrix n n ℝ) (hG : G.PosDef)
    (hU : (U.map (Rat.castHom ℝ))ᵀ * G * U.map (Rat.castHom ℝ) = G)
    (hV : (V.map (Rat.castHom ℝ))ᵀ * G * V.map (Rat.castHom ℝ) = G)
    (hUV : U*V=1) (hVU : V*U=1) (hJ : J*J=1)
    (h6 : U^6+V^6 = (4/5 : ℚ) • (U+V) + (3/5 : ℚ) • J) : J = -1 := by
  obtain ⟨r,hr,_,hroot⟩ := p6_outside_root
  obtain ⟨B,hB⟩ := exterior_annihilator_left_inverse U V G hG hU hV p6Q p6Q_irreducible r hroot hr
  have hpoly := sixth_switch_polynomial U V J hUV hVU h6
  have hz : (aeval (U+V) p6Q)*(J+1) = 0 := by
    rw [hpoly, smul_mul_assoc]
    rw [sub_mul, mul_add, one_mul, mul_one, hJ]
    simp
    abel
  have hj : J+1 = 0 := by
    calc J+1 = 1*(J+1) := by simp
         _ = (B * aeval (U+V) p6Q)*(J+1) := by rw [hB]
         _ = 0 := by rw [mul_assoc,hz,mul_zero]
  exact eq_neg_of_add_eq_zero_left hj

end D5.S3.QuadraticForms.RationalCpsdPolynomialObstruction
