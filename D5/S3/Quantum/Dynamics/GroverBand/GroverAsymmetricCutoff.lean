/- GID: D5/S3/Quantum/Dynamics/GroverBand/GroverAsymmetricCutoff
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/GroverBand/GroverAsymmetricCutoff
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Sharp one-sided clipping threshold of the symmetric Grover lottery. -/

/-
proof_shape: clipping_threshold: content.
escape_witness: a positive interpolation functional at the signed maxima survives exactly until
the leftmost maximum is removed. At removal an interpolated odd direction gives a strict
decrease on the full compact band, and a small step preserves the probability weights.
admission_basis: escape-witness for Quantum Geometry Chapter 15.1 (#43978).
direct_frozen_dependencies: GroverRandomizedBand owns the ordinary-iteration lottery.
-/

import D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-! # One-sided clipping of the Grover angle coordinate -/

noncomputable section

namespace D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff

open Finset Polynomial Polynomial.Chebyshev Real Set
open scoped Polynomial
open D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand

private theorem coeff_reflect (P : ℝ[X]) (n : ℕ) :
    (P.comp (-X)).coeff n = (-1 : ℝ) ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [add_comp, coeff_add, hp, hq, mul_add]
  | monomial k c =>
    rw [monomial_comp, neg_pow, ← mul_assoc]
    rw [show (-1 : ℝ[X]) ^ k = Polynomial.C ((-1 : ℝ) ^ k) by simp]
    rw [← map_mul, coeff_C_mul_X_pow]
    by_cases h : n = k
    · subst n
      simp [mul_comm]
    · simp [coeff_monomial, h, Ne.symm h]

private theorem coeff_even_eq_zero {P : ℝ[X]}
    (hP : ∀ x, P.eval (-x) = -P.eval x) {n : ℕ} (hn : Even n) : P.coeff n = 0 := by
  have he : P.comp (-X) = -P := by
    apply Polynomial.funext
    intro x
    simpa only [eval_comp, eval_neg, eval_X] using hP x
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff n) he
  rw [coeff_reflect, coeff_neg, hn.neg_one_pow, one_mul] at hc
  linarith

private theorem factor_odd {P : ℝ[X]} (N : ℕ)
    (hP : ∀ x, P.eval (-x) = -P.eval x) (hdeg : P.natDegree ≤ 2 * N + 1) :
    ∃ R : ℝ[X], R.natDegree ≤ N ∧ P = X * expand ℝ 2 R := by
  let R := contract 2 (divX P)
  refine ⟨R, natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, ?_⟩
  · simp only [R, coeff_contract (by decide : (2 : ℕ) ≠ 0), coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
  · ext j
    cases j with
    | zero => simp [coeff_even_eq_zero hP (show Even 0 by decide)]
    | succ j =>
      rw [coeff_X_mul, coeff_expand (by decide : 0 < (2 : ℕ))]
      split_ifs with hd
      · obtain ⟨k, hk⟩ := hd
        rw [hk]
        simp [R, coeff_contract (by decide : (2 : ℕ) ≠ 0), coeff_divX,
          Nat.mul_comm]
      · exact coeff_even_eq_zero hP (n := j + 1) (by
          have ht : j % 2 ≠ 0 := fun he => hd (Nat.dvd_of_mod_eq_zero he)
          exact ⟨(j + 1) / 2, by omega⟩)

private def positiveNode (N : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  a * node (2 * N + 1) i

private def contact (N : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * positiveNode N a i

private theorem positiveNode_pos {N i : ℕ} (hi : i ≤ N) {a : ℝ} (ha : 0 < a) :
    0 < positiveNode N a i := by
  refine mul_pos ha (Real.cos_pos_of_mem_Ioo ?_)
  have hd : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  have hreal : (i : ℝ) ≤ N := by exact_mod_cast hi
  constructor
  · have hnonneg : 0 ≤ (i : ℝ) * π / ((2 * N + 1 : ℕ) : ℝ) := by positivity
    linarith [Real.pi_pos]
  · apply (div_lt_iff₀ hd).2
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hreal) Real.pi_pos.le, Real.pi_pos]

private theorem positiveNode_le {N i : ℕ} {a : ℝ} (ha : 0 < a) :
    positiveNode N a i ≤ a := by
  unfold positiveNode node
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one _) ha.le

private theorem positiveNode_anti {N i j : ℕ} (hj : j ≤ N) (hij : i < j)
    {a : ℝ} (ha : 0 < a) : positiveNode N a j < positiveNode N a i :=
  mul_lt_mul_of_pos_left (node_lt (hj.trans (by omega)) hij) ha

private theorem contact_eq_of_even (N : ℕ) (a : ℝ) {i : ℕ} (hi : Even i) :
    contact N a i = positiveNode N a i := by
  simp [contact, hi.neg_one_pow]

private theorem contact_eq_of_odd (N : ℕ) (a : ℝ) {i : ℕ} (hi : Odd i) :
    contact N a i = -positiveNode N a i := by
  simp [contact, hi.neg_one_pow]

private theorem contact_in_band {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N)
    {a b : ℝ} (ha : 0 < a) (hb : positiveNode N a 1 ≤ b) :
    contact N a i ∈ Set.Icc (-b) a := by
  rcases Nat.even_or_odd i with he | ho
  · rw [contact_eq_of_even N a he]
    exact ⟨by linarith [positiveNode_pos hi ha, positiveNode_pos hN ha], positiveNode_le ha⟩
  · rw [contact_eq_of_odd N a ho]
    have h1 : 1 ≤ i := by obtain ⟨k, hk⟩ := ho; omega
    have hs : positiveNode N a i ≤ positiveNode N a 1 := by
      rcases eq_or_lt_of_le h1 with he | ht
      · rw [← he]
      · exact (positiveNode_anti hi ht ha).le
    exact ⟨by linarith, by linarith [positiveNode_pos hi ha]⟩

private def squaredNode (N : ℕ) (a : ℝ) (i : ℕ) : ℝ := positiveNode N a i ^ 2

private theorem squaredNode_anti (N : ℕ) {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (squaredNode N a) (Finset.range (N + 1)) := by
  intro i hi j hj hij
  have hj' : j ≤ N := Finset.mem_range_succ_iff.mp hj
  have hp := positiveNode_pos hj' ha
  exact (sq_lt_sq₀ hp.le (hp.trans (positiveNode_anti hj' hij ha)).le).2
    (positiveNode_anti hj' hij ha)

private theorem signed_squared_denominator_pos (N : ℕ) {a : ℝ} (ha : 0 < a)
    {i : ℕ} (hi : i ≤ N) :
    0 < (-1 : ℝ) ^ i *
      ∏ j ∈ (Finset.range (N + 1)).erase i, (squaredNode N a i - squaredNode N a j) := by
  let v := squaredNode N a
  have hv := squaredNode_anti N ha
  have inRange {j : ℕ} (hj : j ≤ N) : j ∈ (↑(Finset.range (N + 1)) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range_succ_iff.mpr hj)
  have h₁ : 0 < ∏ j ∈ Finset.range i, (-1) * (v i - v j) := by
    apply Finset.prod_pos
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact mul_pos_of_neg_of_neg (by norm_num)
      (sub_neg.mpr (hv (inRange (hj'.le.trans hi)) (inRange hi) hj'))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h₁
  have h₂ : 0 < ∏ j ∈ Finset.Ioc i N, (v i - v j) := by
    apply Finset.prod_pos
    intro j hj
    obtain ⟨hij, hj'⟩ := Finset.mem_Ioc.mp hj
    exact sub_pos.mpr (hv (inRange hi) (inRange hj') hij)
  have hunion : (Finset.range (N + 1)).erase i = Finset.range i ∪ Finset.Ioc i N := by
    ext j
    simp
    omega
  have hdisjoint : Disjoint (Finset.range i) (Finset.Ioc i N) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact (Finset.mem_Ioc.mp hj').1.asymm (Finset.mem_range.mp hj)
  rw [hunion, Finset.prod_union hdisjoint, ← mul_assoc]
  exact mul_pos h₁ h₂

private def contactWeight (N : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  (Lagrange.basis (Finset.range (N + 1)) (squaredNode N a) i).eval 1 / contact N a i

private theorem contactWeight_pos (N : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {i : ℕ} (hi : i ≤ N) : 0 < contactWeight N a i := by
  have hnum : 0 < ∏ j ∈ (Finset.range (N + 1)).erase i, (1 - squaredNode N a j) := by
    apply Finset.prod_pos
    intro j hj
    have hj' := Finset.mem_range_succ_iff.mp (Finset.mem_erase.mp hj).2
    apply sub_pos.mpr
    simpa only [squaredNode, one_pow] using
      (sq_lt_sq₀ (positiveNode_pos hj' ha).le zero_le_one).2 ((positiveNode_le ha).trans_lt ha')
  have hd := inv_pos.mpr (signed_squared_denominator_pos N ha hi)
  rw [mul_inv, ← inv_pow, inv_neg_one] at hd
  simp only [contactWeight, Lagrange.basis, eval_prod, Lagrange.basisDivisor,
    eval_mul, eval_C, eval_sub, eval_X, Finset.prod_mul_distrib, Finset.prod_inv_distrib, contact]
  rw [div_eq_mul_inv, mul_inv, ← inv_pow, inv_neg_one]
  calc
    _ = (((-1 : ℝ) ^ i) *
        (∏ j ∈ (Finset.range (N + 1)).erase i, (squaredNode N a i - squaredNode N a j))⁻¹) *
        ((∏ j ∈ (Finset.range (N + 1)).erase i, (1 - squaredNode N a j)) *
          (positiveNode N a i)⁻¹) := by ring
    _ > 0 := mul_pos hd (mul_pos hnum (inv_pos.mpr (positiveNode_pos hi ha)))

private theorem contact_ne_zero (N : ℕ) {a : ℝ} (ha : 0 < a)
    {i : ℕ} (hi : i ≤ N) : contact N a i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (positiveNode_pos hi ha).ne'

private theorem contact_sq (N : ℕ) (a : ℝ) (i : ℕ) :
    contact N a i ^ 2 = squaredNode N a i := by
  have h : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [contact, mul_pow, h, one_mul, squaredNode]

private theorem eval_contact_sum (N : ℕ) {a : ℝ} (ha : 0 < a)
    {P : ℝ[X]} (hP : ∀ x, P.eval (-x) = -P.eval x) (hdeg : P.natDegree ≤ 2 * N + 1) :
    (∑ i ∈ Finset.range (N + 1), contactWeight N a i * P.eval (contact N a i)) =
      P.eval 1 := by
  obtain ⟨R, hR, rfl⟩ := factor_odd N hP hdeg
  have hi := (squaredNode_anti N ha).injOn
  have hdegR : R.degree < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le hR).trans_lt (by exact_mod_cast Nat.lt_succ_self N)
  have he := congrArg (eval 1) (Lagrange.eq_interpolate hi hdegR)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at he
  rw [eval_mul, eval_X, expand_eval, one_pow, one_mul, he]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [eval_mul, eval_X, expand_eval, contact_sq, contactWeight]
  field_simp [contact_ne_zero N ha (Finset.mem_range_succ_iff.mp hi')]

private theorem eq_of_contact_eval_eq (N : ℕ) {a : ℝ} (ha : 0 < a)
    {P Q : ℝ[X]} (hp : ∀ x, P.eval (-x) = -P.eval x) (hq : ∀ x, Q.eval (-x) = -Q.eval x)
    (hpdeg : P.natDegree ≤ 2 * N + 1) (hqdeg : Q.natDegree ≤ 2 * N + 1)
    (he : ∀ i ≤ N, P.eval (contact N a i) = Q.eval (contact N a i)) :
    P = Q := by
  obtain ⟨R, hR, rfl⟩ := factor_odd N hp hpdeg
  obtain ⟨S, hS, rfl⟩ := factor_odd N hq hqdeg
  have hdeg {U : ℝ[X]} (hu : U.natDegree ≤ N) :
      U.degree < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le hu).trans_lt (by exact_mod_cast Nat.lt_succ_self N)
  have heq : R = S := by
    apply eq_of_degrees_lt_of_eval_index_eq (Finset.range (N + 1))
      (squaredNode_anti N ha).injOn (hdeg hR) (hdeg hS)
    intro i hi
    have ht := he i (Finset.mem_range_succ_iff.mp hi)
    simp only [eval_mul, eval_X, expand_eval, contact_sq] at ht
    exact mul_left_cancel₀ (contact_ne_zero N ha (Finset.mem_range_succ_iff.mp hi)) ht
  rw [heq]

private theorem eval_contact_minimizer (N : ℕ) {a b m : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hN : 1 ≤ N) (hb : positiveNode N a 1 ≤ b)
    {P Q : ℝ[X]} (hp : ∀ x, P.eval (-x) = -P.eval x) (hq : ∀ x, Q.eval (-x) = -Q.eval x)
    (hpdeg : P.natDegree ≤ 2 * N + 1) (hqdeg : Q.natDegree ≤ 2 * N + 1)
    (hp1 : P.eval 1 = 1) (hq1 : Q.eval 1 = 1)
    (hQ : ∀ i ≤ N, Q.eval (contact N a i) = m)
    (hP : ∀ x ∈ Set.Icc (-b) a, P.eval x ≤ m) :
    P = Q := by
  have hs : (∑ i ∈ Finset.range (N + 1), contactWeight N a i *
      (m - P.eval (contact N a i))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [eval_contact_sum N ha hp hpdeg, hp1]
    have hqsum := eval_contact_sum N ha hq hqdeg
    rw [hq1] at hqsum
    rw [← hqsum, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hQ i (Finset.mem_range_succ_iff.mp hi)]
  have hnonneg (i : ℕ) (hi : i ∈ Finset.range (N + 1)) :
      0 ≤ contactWeight N a i * (m - P.eval (contact N a i)) := by
    have hk := Finset.mem_range_succ_iff.mp hi
    exact mul_nonneg (contactWeight_pos N ha ha' hk).le
      (sub_nonneg.mpr (hP _ (contact_in_band hN hk ha hb)))
  apply eq_of_contact_eval_eq N ha hp hq hpdeg hqdeg
  intro i hi
  rw [hQ i hi]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hs i
    (Finset.mem_range_succ_iff.mpr hi)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (contactWeight_pos N ha ha' hi).ne')).symm

private theorem compact_improving_direction {K : Set ℝ} (hK : IsCompact K)
    {f u : ℝ → ℝ} (hf : Continuous f) (hu : Continuous u) {m : ℝ}
    (hbound : ∀ x ∈ K, f x ≤ m)
    (hactive : ∀ x ∈ K, f x = m → u x < 0) :
    ∃ δ > 0, ∀ ε > 0, ε ≤ δ → ∀ x ∈ K, f x + ε * u x < m := by
  let L := K ∩ {x | 0 ≤ u x}
  have hL : IsCompact L := hK.inter_right (isClosed_le continuous_const hu)
  rcases L.eq_empty_or_nonempty with he | hne
  · refine ⟨1, zero_lt_one, fun ε hε _ x hx => ?_⟩
    have hux : u x < 0 := by
      by_contra! hh
      have hm : x ∈ L := ⟨hx, hh⟩
      simp [he] at hm
    linarith [hbound x hx, mul_neg_of_pos_of_neg hε hux]
  · obtain ⟨x₀, hx₀, hmax⟩ := hL.exists_isMaxOn hne hf.continuousOn
    have hxK : x₀ ∈ K := hx₀.1
    have hgap : 0 < m - f x₀ := by
      apply sub_pos.mpr
      apply lt_of_le_of_ne (hbound x₀ hxK)
      intro he
      exact (not_lt_of_ge hx₀.2) (hactive x₀ hxK he)
    obtain ⟨x₁, hx₁, humax⟩ := hK.exists_isMaxOn ⟨x₀, hxK⟩ hu.continuousOn
    let B := max 1 (u x₁)
    let δ := (m - f x₀) / (2 * B)
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    have hδ : 0 < δ := div_pos hgap (by positivity)
    refine ⟨δ, hδ, fun ε hε hεδ x hx => ?_⟩
    by_cases hux : u x < 0
    · linarith [hbound x hx, mul_neg_of_pos_of_neg hε hux]
    · have hxL : x ∈ L := ⟨hx, le_of_not_gt hux⟩
      have hfg : f x ≤ f x₀ := hmax hxL
      have hupper : u x ≤ B := (humax hx).trans (le_max_right _ _)
      have hεu : ε * u x ≤ δ * B :=
        (mul_le_mul_of_nonneg_left hupper hε.le).trans
          (mul_le_mul_of_nonneg_right hεδ hB.le)
      have hδB : δ * B = (m - f x₀) / 2 := by
        dsimp [δ]
        field_simp
      linarith

private theorem positiveNode_reflect {N k : ℕ} (hk : k ≤ 2 * N + 1) (a : ℝ) :
    positiveNode N a (2 * N + 1 - k) = -positiveNode N a k := by
  have hd : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hangle : ((2 * N + 1 - k : ℕ) : ℝ) * π / ((2 * N + 1 : ℕ) : ℝ) =
      π - (k : ℝ) * π / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp
  unfold positiveNode node
  rw [hangle, Real.cos_pi_sub, mul_neg]

private theorem eval_scaled_chebyshev_eq_one_iff (N : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval (x / a) = 1 ↔
      ∃ i ≤ N, x = contact N a i := by
  have hd : 2 * N + 1 ≠ 0 := by omega
  rw [eval_T_real_eq_one_iff hd]
  constructor
  · rintro ⟨k, hk, he, hx⟩
    have hs : x = positiveNode N a k := by
      rw [positiveNode, node, ← hx]
      field_simp
    by_cases h : k ≤ N
    · exact ⟨k, h, hs.trans (contact_eq_of_even N a he).symm⟩
    · have ho : Odd (2 * N + 1 - k) := by
        obtain ⟨j, hj⟩ := he
        exact ⟨N - j, by omega⟩
      refine ⟨2 * N + 1 - k, by omega, ?_⟩
      rw [contact_eq_of_odd N a ho, positiveNode_reflect hk, neg_neg]
      exact hs
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.even_or_odd i with he | ho
    · refine ⟨i, by omega, he, ?_⟩
      rw [contact_eq_of_even N a he, positiveNode, node, mul_comm a,
        mul_div_cancel_right₀ _ ha.ne']
    · have hi' : i ≤ 2 * N + 1 := by omega
      have he : Even (2 * N + 1 - i) := by
        obtain ⟨j, hj⟩ := ho
        exact ⟨N - j, by omega⟩
      refine ⟨2 * N + 1 - i, by omega, he, ?_⟩
      change contact N a i / a = node (2 * N + 1) (2 * N + 1 - i)
      rw [contact_eq_of_odd N a ho, ← positiveNode_reflect hi' a, positiveNode,
        mul_comm a, mul_div_cancel_right₀ _ ha.ne']

private theorem interpolate_contacts (N : ℕ) {a : ℝ} (ha : 0 < a) (v : ℕ → ℝ) :
    ∃ P : ℝ[X], (∀ x, P.eval (-x) = -P.eval x) ∧ P.natDegree ≤ 2 * N + 1 ∧
      ∀ i ≤ N, P.eval (contact N a i) = v i := by
  let R := Lagrange.interpolate (range (N + 1)) (squaredNode N a) (fun i => v i / contact N a i)
  have hinj := (squaredNode_anti N ha).injOn
  have hR : R.natDegree ≤ N := by
    apply natDegree_le_of_degree_le
    simpa [R] using Lagrange.degree_interpolate_le (fun i => v i / contact N a i) hinj
  refine ⟨X * expand ℝ 2 R, ?_, ?_, ?_⟩
  · intro x
    simp [expand_eval]
  · calc
      _ ≤ X.natDegree + (expand ℝ 2 R).natDegree := natDegree_mul_le
      _ ≤ 2 * N + 1 := by simp only [natDegree_X, natDegree_expand]; omega
  · intro i hi
    rw [eval_mul, eval_X, expand_eval, contact_sq]
    dsimp [R]
    rw [Lagrange.eval_interpolate_at_node (fun j => v j / contact N a j) hinj
      (Finset.mem_range_succ_iff.mpr hi)]
    field_simp [contact_ne_zero N ha hi]

private theorem direction_below_cutoff (N : ℕ) {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hN : 1 ≤ N) (hb : b < positiveNode N a 1) :
    ∃ P : ℝ[X], (∀ x, P.eval (-x) = -P.eval x) ∧ P.natDegree ≤ 2 * N + 1 ∧
      P.eval 1 = 0 ∧
      ∀ x ∈ Set.Icc (-b) a, (T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval (x / a) = 1 →
        P.eval x < 0 := by
  let S := range (N + 1)
  let W := contactWeight N a
  let v (i : ℕ) : ℝ := if i = 1 then (∑ j ∈ S.erase 1, W j) / W 1 else -1
  have hW : W 1 ≠ 0 := (contactWeight_pos N ha ha' hN).ne'
  have hmem : 1 ∈ S := mem_range_succ_iff.mpr hN
  obtain ⟨P, ho, hd, hv⟩ := interpolate_contacts N ha v
  refine ⟨P, ho, hd, ?_, ?_⟩
  · rw [← eval_contact_sum N ha ho hd]
    change (∑ i ∈ S, W i * P.eval (contact N a i)) = 0
    have hs : ∑ i ∈ S, W i * P.eval (contact N a i) = ∑ i ∈ S, W i * v i := by
      refine sum_congr rfl fun i hi => ?_
      rw [hv i (mem_range_succ_iff.mp hi)]
    rw [hs, ← add_sum_erase _ _ hmem]
    have he : ∑ i ∈ S.erase 1, W i * v i = -(∑ i ∈ S.erase 1, W i) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp [v, (mem_erase.mp hi).1]
    rw [he, show v 1 = (∑ i ∈ S.erase 1, W i) / W 1 by simp [v],
      mul_div_cancel₀ _ hW, add_neg_cancel]
  · intro x hx hq
    obtain ⟨i, hi, rfl⟩ := (eval_scaled_chebyshev_eq_one_iff N ha x).mp hq
    have hi1 : i ≠ 1 := by
      rintro rfl
      rw [contact_eq_of_odd N a (by decide : Odd 1)] at hx
      exact (not_le_of_gt hb) (by simpa using hx.1)
    rw [hv i hi]
    simp [v, hi1]

private def scaledChebyshev (N : ℕ) (a : ℝ) : ℝ[X] :=
  ((T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval a⁻¹)⁻¹ •
    dilated (2 * N + 1) a

private theorem eval_scaledChebyshev (N : ℕ) (a x : ℝ) :
    (scaledChebyshev N a).eval x =
      ((T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval a⁻¹)⁻¹ *
        (T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval (x / a) := by
  simp only [scaledChebyshev, dilated, eval_smul, smul_eq_mul, eval_comp, eval_mul, eval_C, eval_X]
  rw [div_eq_mul_inv, mul_comm a⁻¹ x]

private theorem scaledChebyshev_odd (N : ℕ) (a x : ℝ) :
    (scaledChebyshev N a).eval (-x) = -(scaledChebyshev N a).eval x := by
  rw [eval_scaledChebyshev, eval_scaledChebyshev, neg_div, T_eval_neg]
  simp

private theorem scaledChebyshev_degree (N : ℕ) {a : ℝ} (ha : 0 < a) :
    (scaledChebyshev N a).natDegree ≤ 2 * N + 1 := by
  unfold scaledChebyshev dilated
  refine (natDegree_smul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [natDegree_C_mul_X _ (inv_ne_zero ha.ne'), natDegree_T, Int.natAbs_natCast, mul_one]

private theorem scaledChebyshev_at_one (N : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (scaledChebyshev N a).eval 1 = 1 := by
  rw [eval_scaledChebyshev, one_div, inv_mul_cancel₀ (chebyshev_eval_inv_pos (2 * N + 1) ha ha').ne']

private theorem scaledChebyshev_le (N : ℕ) {a b x : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : b ≤ a) (hx : x ∈ Set.Icc (-b) a) :
    (scaledChebyshev N a).eval x ≤ ((T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval a⁻¹)⁻¹ := by
  have hx' : x / a ∈ Set.Icc (-1) 1 := by
    exact ⟨(le_div_iff₀ ha).2 (by linarith [hx.1]), (div_le_iff₀ ha).2 (by simpa using hx.2)⟩
  have hbound := (eval_T_real_mem_Icc (↑(2 * N + 1 : ℕ) : ℤ) hx').2
  rw [eval_scaledChebyshev]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hbound
    (inv_nonneg.mpr (chebyshev_eval_inv_pos (2 * N + 1) ha ha').le)

private theorem scaledChebyshev_unique (N : ℕ) {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hN : 1 ≤ N) (hb : positiveNode N a 1 ≤ b)
    {P : ℝ[X]} (hodd : ∀ x, P.eval (-x) = -P.eval x) (hdeg : P.natDegree ≤ 2 * N + 1)
    (hP1 : P.eval 1 = 1)
    (hbound : ∀ x ∈ Set.Icc (-b) a,
      P.eval x ≤ ((T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval a⁻¹)⁻¹) :
    P = scaledChebyshev N a := by
  refine eval_contact_minimizer N ha ha' hN hb hodd (scaledChebyshev_odd N a)
    hdeg (scaledChebyshev_degree N ha) hP1 (scaledChebyshev_at_one N ha ha') ?_ hbound
  intro i hi
  rw [eval_scaledChebyshev, (eval_scaled_chebyshev_eq_one_iff N ha _).mpr ⟨i, hi, rfl⟩, mul_one]

private theorem scaledChebyshev_improvement (N : ℕ) {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hN : 1 ≤ N) (hb : b < positiveNode N a 1) :
    ∃ P : ℝ[X], (∀ x, P.eval (-x) = -P.eval x) ∧ P.natDegree ≤ 2 * N + 1 ∧
      P.eval 1 = 0 ∧ ∃ δ > 0, ∀ ε > 0, ε ≤ δ → ∀ x ∈ Set.Icc (-b) a,
        (scaledChebyshev N a).eval x + ε * P.eval x <
          ((T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval a⁻¹)⁻¹ := by
  obtain ⟨P, ho, hd, h1, hv⟩ := direction_below_cutoff N ha ha' hN hb
  have hba : b ≤ a := hb.le.trans (positiveNode_le ha)
  refine ⟨P, ho, hd, h1, compact_improving_direction isCompact_Icc
    (scaledChebyshev N a).continuous P.continuous (fun _ hx => scaledChebyshev_le N ha ha' hba hx) ?_⟩
  intro x hx he
  apply hv x hx
  have hp := (inv_pos.mpr (chebyshev_eval_inv_pos (2 * N + 1) ha ha')).ne'
  rw [eval_scaledChebyshev] at he
  apply mul_left_cancel₀ hp
  rwa [mul_one]

private theorem exists_small_lottery_step {N : ℕ} {w v : Fin (N + 1) → ℝ}
    (hw : IsLottery w) (hwpos : ∀ i, 0 < w i) (hv : ∑ i, v i = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ δ ∧ IsLottery (fun i => w i + ε * v i) := by
  let B := 1 + ∑ i, |v i| / w i
  have hn (i : Fin (N + 1)) : 0 ≤ |v i| / w i := div_nonneg (abs_nonneg _) (hwpos i).le
  have hB : 0 < B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (s := univ) fun i _ => hn i]
  let ε := min δ B⁻¹
  have hε : 0 < ε := lt_min hδ (inv_pos.mpr hB)
  refine ⟨ε, hε, min_le_left _ _, fun i => ?_, ?_⟩
  · have hi : |v i| / w i ≤ B := by
      have hs := Finset.single_le_sum (f := fun j => |v j| / w j)
        (fun j _ => hn j) (mem_univ i)
      dsimp [B]
      linarith
    have huv : |v i| ≤ B * w i := (div_le_iff₀ (hwpos i)).mp hi
    have hsmall := mul_le_mul_of_nonneg_right (show ε ≤ B⁻¹ from min_le_right _ _) (abs_nonneg (v i))
    have habs : ε * |v i| ≤ w i := hsmall.trans (calc
      B⁻¹ * |v i| ≤ B⁻¹ * (B * w i) := mul_le_mul_of_nonneg_left huv (inv_nonneg.mpr hB.le)
      _ = w i := by rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul])
    have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (v i)) hε.le
    linarith
  · simp [sum_add_distrib, ← mul_sum, hw.2, hv]

private theorem score_eq (N : ℕ) {w : Fin (N + 1) → ℝ} (hw : IsLottery w)
    {a b x : ℝ} (ha' : a < 1) (hb : b ≤ a) (hx : x ∈ Set.Icc (-b) a) :
    success w (Real.arccos x / 2) = (1 - (lotteryPolynomial w).eval x) / 2 := by
  rw [success_eq hw, show 2 * (Real.arccos x / 2) = Real.arccos x by ring,
    Real.cos_arccos (by linarith [hx.1]) (hx.2.trans ha'.le)]

private theorem scaledChebyshev_at_endpoint (N : ℕ) {a : ℝ} (ha : 0 < a) :
    (scaledChebyshev N a).eval a = ((T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval a⁻¹)⁻¹ := by
  rw [eval_scaledChebyshev, div_self ha.ne', T_eval_one, mul_one]

/-- The first positive Chebyshev node after the right endpoint of the unit interval. -/
def clippingFactor (N : ℕ) : ℝ :=
  Real.cos (π / ((2 * N + 1 : ℕ) : ℝ))

/-- Removing the leftmost maximum is the exact threshold for improving the symmetric lottery. -/
theorem clipping_threshold (N : ℕ) (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    let d : ℕ := 2 * N + 1
    let q := (1 - ((T ℝ (d : ℤ)).eval a⁻¹)⁻¹) / 2
    let cutoff := a * clippingFactor N
    let w := optimalWeights N a
    let band := Set.Icc (-b) a
    IsLottery w ∧
    (∀ x ∈ band, q ≤ success w (Real.arccos x / 2)) ∧
    success w (Real.arccos a / 2) = q ∧
    (cutoff ≤ b → ∀ u, IsLottery u →
      ((∀ x ∈ band, q ≤ success u (Real.arccos x / 2)) ↔ u = w)) ∧
    (b < cutoff → ∃ u : Fin (N + 1) → ℝ, IsLottery u ∧
      ∃ r > q, ∀ x ∈ band, r ≤ success u (Real.arccos x / 2)) := by
  dsimp only
  let w := optimalWeights N a
  let D := (T ℝ (↑(2 * N + 1 : ℕ) : ℤ)).eval a⁻¹
  let q := (1 - D⁻¹) / 2
  let K := Set.Icc (-b) a
  have hc : a * clippingFactor N = positiveNode N a 1 := by
    simp [clippingFactor, positiveNode, node]
  rw [hc]
  have hw : IsLottery w := optimal_isLottery N ha ha'
  have hp : lotteryPolynomial w = scaledChebyshev N a := optimalPolynomial N ha ha'
  have hqa : a ∈ K := ⟨by linarith, le_rfl⟩
  have hbound : ∀ x ∈ K, q ≤ success w (Real.arccos x / 2) := by
    intro x hx
    rw [score_eq N hw ha' hba hx, hp]
    dsimp only [q, D]
    linarith [scaledChebyshev_le N ha ha' hba hx]
  refine ⟨hw, hbound, ?_, ?_, ?_⟩
  · rw [score_eq N hw ha' hba hqa, hp, scaledChebyshev_at_endpoint N ha]
  · intro h u hu
    refine ⟨?_, fun he => he.symm ▸ hbound⟩
    intro huq
    apply lotteryPolynomial_injective N
    rw [hp]
    apply scaledChebyshev_unique N ha ha' hN h (lotteryPolynomial_neg u)
      (lotteryPolynomial_natDegree u)
    · rw [lotteryPolynomial_eval_one, hu.2]
    · intro x hx
      have hux := huq x hx
      rw [score_eq N hu ha' hba hx] at hux
      linarith
  · intro h
    obtain ⟨P, hodd, hdeg, hp1, δ, hδ, hbetter⟩ :=
      scaledChebyshev_improvement N ha ha' hN h
    obtain ⟨v, hv⟩ := eq_lotteryPolynomial_of_odd N hodd hdeg
    have hvsum : ∑ i, v i = 0 := by rw [← lotteryPolynomial_eval_one, hv, hp1]
    obtain ⟨ε, hε, hεδ, hu⟩ :=
      exists_small_lottery_step hw (lottery_weights_pos N ha ha') hvsum hδ
    let u : Fin (N + 1) → ℝ := fun i => w i + ε * v i
    have huP : lotteryPolynomial u = scaledChebyshev N a + ε • P := by
      rw [lotteryPolynomial_add_smul, hp, hv]
    obtain ⟨y, hy, hymax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, hqa⟩ (lotteryPolynomial u).continuousOn
    have hycut : (lotteryPolynomial u).eval y < D⁻¹ := by
      rw [huP, eval_add, eval_smul, smul_eq_mul]
      exact hbetter ε hε hεδ y hy
    refine ⟨u, hu, (1 - (lotteryPolynomial u).eval y) / 2, ?_, ?_⟩
    · change q < (1 - (lotteryPolynomial u).eval y) / 2
      dsimp only [q]
      linarith
    · intro x hx
      have hue : IsLottery u := hu
      rw [score_eq N hue ha' hba hx]
      have hle : (lotteryPolynomial u).eval x ≤ (lotteryPolynomial u).eval y := hymax hx
      linarith

end D5.S3.Quantum.Dynamics.GroverBand.GroverAsymmetricCutoff
