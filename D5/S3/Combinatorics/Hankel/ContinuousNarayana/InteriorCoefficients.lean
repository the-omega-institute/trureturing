/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients
   mirror-E: none(waiver:symbolic-hankel-coefficient-expansion)
   anchors: []
   utility: none
   digest: Determinant-free sums of nonnegative scalar contributions to all shifted Narayana Hankel minor coefficients. -/

import D5.S3.Combinatorics.Hankel.ContinuousNarayana.FactorTerms
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.ReferenceWeights
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Interior coefficients of continuous Narayana Hankel minors

Each term chooses a common height set, an output chain for each index tuple,
and a matching and reference degree choices in each peeled interval.
The scalar weight is a product of edge, defect, and reference weights.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

open Polynomial
open scoped BigOperators

noncomputable section

private theorem eval_single (d : ℕ) (w : ℝ) : evalTerms [(d, w)] = monomial d w := by
  simp [evalTerms]

private def referenceTerms (θ : ℝ) (n : ℕ) : List Contribution :=
  sumTerms (Finset.range (n + 1)) fun d => [(d, referenceCoeff θ n d)]

private theorem leadingReference_eq_referencePolynomial {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    leadingReference (referenceRho θ) n = referencePolynomial θ n :=
  eq_referencePolynomial_of_recurrence hθ _ rfl rfl (leadingReference_step _) n

private theorem jacobiContinuant_eq_intervalContinuant (b : ℕ → ℝ) (s n : ℕ) :
    jacobiContinuant b s n = intervalContinuant b s n := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rw [jacobiContinuant, intervalContinuant]
  | one => rw [jacobiContinuant, intervalContinuant]
  | more n ih₀ ih₁ =>
    rw [jacobiContinuant, intervalContinuant_step_left, ih₀, ih₁]

/-- Each selected edge contributes one degree. The first edge determines the
reference prefix and the suffix on which the reference weights are reset. -/
def intervalTerms (θ : ℝ) (r s : ℕ) : ℕ → List Contribution
  | 0 => [(0, 1)]
  | n + 1 => referenceTerms θ (n + 1) ++
      sumTerms (Finset.univ : Finset (Fin n)) fun i =>
        mulTerms (mulTerms [(1, referenceRho θ (i.val + 1) - tailRho θ r (s + i.val + 1))]
          (referenceTerms θ i.val))
          (intervalTerms θ r (s + i.val + 2) (n - (i.val + 1)))
termination_by n => n
decreasing_by omega

private theorem eval_referenceTerms {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    evalTerms (referenceTerms θ n) = leadingReference (referenceRho θ) n := by
  simp [referenceTerms, leadingReference_eq_referencePolynomial hθ, referencePolynomial, eval_single]

theorem eval_intervalTerms {θ : ℝ} (hθ : 0 ≤ θ) (r s n : ℕ) :
    evalTerms (intervalTerms θ r s n) = intervalContinuant (tailRho θ r) s n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => simp [intervalTerms, intervalContinuant, eval_single]
    | succ n =>
      rw [intervalTerms, evalTerms_append, eval_referenceTerms hθ,
        evalTerms_sum, intervalContinuant_telescope (referenceRho θ) (tailRho θ r)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hrec := ih (n - (i.val + 1)) (by omega) (s + i.val + 2)
      simp only [evalTerms_mul, eval_single, eval_referenceTerms hθ, hrec,
        ← C_mul_X_pow_eq_monomial, pow_one, mul_comm (C _) X]

private theorem referenceTerms_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ)
    (t : Contribution) (ht : t ∈ referenceTerms θ n) : 0 ≤ t.2 := by
  obtain ⟨d, _, hd⟩ := mem_sumTerms.mp ht
  simp only [List.mem_singleton] at hd
  subst t
  exact referenceCoeff_nonneg hθ n d

private theorem mulTerms_nonneg {as bs : List Contribution}
    (ha : ∀ t ∈ as, 0 ≤ t.2) (hb : ∀ t ∈ bs, 0 ≤ t.2) :
    ∀ t ∈ mulTerms as bs, 0 ≤ t.2 := by
  intro t ht
  obtain ⟨a, ha', b, hb', rfl⟩ := mem_mulTerms.mp ht
  exact mul_nonneg (ha a ha') (hb b hb')

private theorem intervalTerms_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (r s n : ℕ) :
    ∀ t ∈ intervalTerms θ r s n, 0 ≤ t.2 := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => simp [intervalTerms]
    | succ n =>
      intro t ht
      rw [intervalTerms, List.mem_append] at ht
      rcases ht with ht | ht
      · exact referenceTerms_nonneg hθ _ t ht
      · obtain ⟨i, _, hi⟩ := mem_sumTerms.mp ht
        refine mulTerms_nonneg (mulTerms_nonneg ?_ (referenceTerms_nonneg hθ _))
          (ih _ (by omega) _) t hi
        intro a ha
        simp only [List.mem_singleton] at ha
        subst a
        simpa only [show s + i.val + 1 - s = i.val + 1 by omega] using
          referenceRho_sub_tailRho_nonneg hθ r (u := s) (e := s + i.val + 1) (by omega)

private theorem eval_intervalTerms_jacobi {θ : ℝ} (hθ : 0 ≤ θ) (r s n : ℕ) :
    evalTerms (intervalTerms θ r s n) = jacobiContinuant (tailRho θ r) s n := by
  rw [eval_intervalTerms hθ, jacobiContinuant_eq_intervalContinuant]

/-- Determinant-free contributions to a single shifted bordered factor. -/
def borderedTerms (θ : ℝ) (r : ℕ) {M k : ℕ} (p : Fin M)
    (I J : Fin k ↪o Fin (M + 1)) : List Contribution :=
  borderedFactorTerms (tailRho θ r) (intervalTerms θ r) p I J

theorem eval_borderedTerms {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {M k : ℕ} (p : Fin M)
    (I J : Fin k ↪o Fin (M + 1)) :
    evalTerms (borderedTerms θ r p I J) = matrixMinor (shiftedBordered (tailRho θ r) M p) I J :=
  eval_borderedFactorTerms _ _ (eval_intervalTerms_jacobi hθ r) p I J

private def prodTerms (xs : List (List Contribution)) : List Contribution :=
  xs.foldr mulTerms [(0, 1)]

private theorem evalTerms_prod (xs : List (List Contribution)) :
    evalTerms (prodTerms xs) = (xs.map evalTerms).prod := by
  induction xs with
  | nil => simp [prodTerms, eval_single]
  | cons x xs ih => simpa [prodTerms] using
      (evalTerms_mul x (prodTerms xs)).trans (congrArg (evalTerms x * ·) ih)

private theorem prodTerms_nonneg (xs : List (List Contribution))
    (hx : ∀ x ∈ xs, ∀ t ∈ x, 0 ≤ t.2) :
    ∀ t ∈ prodTerms xs, 0 ≤ t.2 := by
  induction xs with
  | nil => simp [prodTerms]
  | cons x xs ih =>
    exact mulTerms_nonneg (hx x (by simp)) (ih (fun y hy => hx y (by simp [hy])))

private def chainTerms (θ : ℝ) (r : ℕ) {n k : ℕ}
    (I J : Fin k ↪o Fin (n + 2)) (chain : Fin n → MinorIndex (n + 2) k) :
    List Contribution :=
  prodTerms (List.ofFn fun p : Fin (n + 1) =>
    borderedTerms θ r p
      (Fin.cons (α := fun _ => Fin k ↪o Fin (n + 2)) I (fun q => (chain q).embedding) p)
      (Fin.snoc (α := fun _ => Fin k ↪o Fin (n + 2)) (fun q => (chain q).embedding) J p))

/-- The sum of products over all increasing intermediate subsets of an output chain. -/
def outputTerms (θ : ℝ) (r : ℕ) {M k : ℕ}
    (I J : Fin k ↪o Fin (M + 1)) : List Contribution :=
  match M, I, J with
  | 0, _, _ => [(0, 1)]
  | _n + 1, I, J => sumTerms Finset.univ (chainTerms θ r I J)

theorem eval_outputTerms {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {M k : ℕ}
    (I J : Fin k ↪o Fin (M + 1)) :
    evalTerms (outputTerms θ r I J) = matrixMinor (outputMatrix (tailRho θ r) M) I J := by
  cases M with
  | zero => rw [outputTerms, output_minor_zero, eval_single, monomial_zero_left, C_1]
  | succ n =>
    rw [outputTerms, evalTerms_sum, output_minor_eq_chain_sum]
    apply Finset.sum_congr rfl
    intro chain _
    simp only [chainTerms, evalTerms_prod, List.map_ofFn, List.prod_ofFn, chainTerm,
      Function.comp_apply, eval_borderedTerms hθ]

private theorem outputTerms_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {M k : ℕ}
    (I J : Fin k ↪o Fin (M + 1)) :
    ∀ t ∈ outputTerms θ r I J, 0 ≤ t.2 := by
  cases M with
  | zero => simp [outputTerms]
  | succ n =>
    intro t ht
    obtain ⟨chain, _, hc⟩ := mem_sumTerms.mp ht
    refine prodTerms_nonneg _ ?_ t hc
    intro x hx
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
    exact borderedFactorTerms_nonneg _ _ (fun h hh => (tailRho_pos hθ r hh).le)
      (intervalTerms_nonneg hθ r) p _ _

/-- The moment of the Jacobi tail obtained by deleting the first `r` vertices. -/
def zengTailMoment (θ : ℝ) (r n : ℕ) : ℝ[X] :=
  hankelMoment (tailRho θ r) n

/-- The Hankel minor on arbitrary strictly increasing tuples of indices. -/
def zengHankelMinor (θ : ℝ) (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) : ℝ[X] :=
  (Matrix.of fun i j : Fin k => zengTailMoment θ r (I i + J j)).det

/-- Delete the first `k.choose 2` powers of `X` by iterating `divX`. -/
def normalizedHankelMinor (θ : ℝ) (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) : ℝ[X] :=
  (Polynomial.divX^[k.choose 2]) (zengHankelMinor θ r I J)

private def indexBound {k : ℕ} (I : Fin k ↪o ℕ) : ℕ :=
  Finset.univ.sup I

private theorem le_indexBound {k : ℕ} (I : Fin k ↪o ℕ) (i : Fin k) :
    I i ≤ indexBound I := Finset.le_sup (Finset.mem_univ i)

private def boundedIndices {k M : ℕ} (I : Fin k ↪o ℕ) (h : indexBound I ≤ M) :
    Fin k ↪o Fin (M + 1) :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin k => ⟨I i, by have := (le_indexBound I i).trans h; omega⟩)
    (fun _ _ hij => I.strictMono hij)

private def heightContribution {M k : ℕ} (b : ℕ → ℝ) (K : MinorIndex (M + 1) k) :
    Contribution :=
  (∑ a : Fin k, (K.embedding a).val,
    ∏ a : Fin k, ∏ h ∈ Finset.range (K.embedding a).val, b (h + 1))

private theorem eval_heightContribution {M k : ℕ} (b : ℕ → ℝ) (K : MinorIndex (M + 1) k) :
    evalTerms [heightContribution b K] = ∏ a : Fin k, heightWeight b (K.embedding a).val := by
  rw [eval_single, ← C_mul_X_pow_eq_monomial]
  simp only [heightContribution, heightWeight_eq_C_mul_X_pow, Finset.prod_mul_distrib,
    ← map_prod, Finset.prod_pow_eq_pow_sum]

/-- The common height sets are bounded by both endpoint tuples. For each set,
the two independently chosen chains contribute by multiplying their monomials. -/
def hankelTerms (θ : ℝ) (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) : List Contribution :=
  let M := max (indexBound I) (indexBound J)
  let I' := boundedIndices I (le_max_left (indexBound I) (indexBound J))
  let J' := boundedIndices J (le_max_right (indexBound I) (indexBound J))
  sumTerms (Finset.univ.filter (fun K : MinorIndex (M + 1) k =>
    ∀ a : Fin k, (K.embedding a).val ≤ min (indexBound I) (indexBound J))) fun K =>
    mulTerms (mulTerms [heightContribution (tailRho θ r) K]
      (outputTerms θ r I' K.embedding)) (outputTerms θ r J' K.embedding)

/-- Every Hankel minor is the sum of the monomials emitted by the two chains. -/
theorem zengHankelMinor_terms {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {k : ℕ}
    (I J : Fin k ↪o ℕ) :
    zengHankelMinor θ r I J = evalTerms (hankelTerms θ r I J) := by
  unfold hankelTerms
  dsimp only
  rw [evalTerms_sum]
  let M := max (indexBound I) (indexBound J)
  let I' := boundedIndices I (le_max_left (indexBound I) (indexBound J))
  let J' := boundedIndices J (le_max_right (indexBound I) (indexBound J))
  change ((hankelMatrix (tailRho θ r) M).submatrix I' J').det = _
  refine (hankelMinor_cauchyBinet_of_bounds (tailRho θ r) I'.toEmbedding J'.toEmbedding
    (indexBound I) (indexBound J) (le_indexBound I) (le_indexBound J)).trans ?_
  apply Finset.sum_congr rfl
  intro K _
  simp only [evalTerms_mul, eval_heightContribution, eval_outputTerms hθ, matrixMinor,
    MinorIndex.embedding]
  rfl

/-- Select the scalar weights of all contributions of degree `j`. -/
def coefficientTerms (j : ℕ) (ts : List Contribution) : ℝ :=
  (ts.map (fun t => if t.1 = j then t.2 else 0)).sum

private theorem coeff_evalTerms (j : ℕ) (ts : List Contribution) :
    (evalTerms ts).coeff j = coefficientTerms j ts := by
  induction ts with
  | nil => simp [evalTerms, coefficientTerms]
  | cons t ts ih =>
    change (monomial t.1 t.2 + evalTerms ts).coeff j =
      (if t.1 = j then t.2 else 0) + coefficientTerms j ts
    rw [coeff_add, coeff_monomial, ih]

theorem coeff_zengHankelMinor {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {k : ℕ}
    (I J : Fin k ↪o ℕ) (d : ℕ) :
    (zengHankelMinor θ r I J).coeff d = coefficientTerms d (hankelTerms θ r I J) := by
  rw [zengHankelMinor_terms hθ, coeff_evalTerms]

private theorem coeff_iterate_divX (p : ℝ[X]) (c j : ℕ) :
    ((Polynomial.divX^[c]) p).coeff j = p.coeff (j + c) := by
  induction c generalizing j with
  | zero => rfl
  | succ c ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

/-- The same scalar sum gives every normalized coefficient, including the
interior coefficients, by shifting the selected degree by `k.choose 2`. -/
theorem coeff_normalizedHankelMinor {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {k : ℕ}
    (I J : Fin k ↪o ℕ) (j : ℕ) :
    (normalizedHankelMinor θ r I J).coeff j =
      coefficientTerms (j + k.choose 2) (hankelTerms θ r I J) := by
  rw [normalizedHankelMinor, coeff_iterate_divX, coeff_zengHankelMinor hθ]

private theorem heightContribution_degree {M k : ℕ} (b : ℕ → ℝ) (K : MinorIndex (M + 1) k) :
    k.choose 2 ≤ (heightContribution b K).1 := by
  have h : ∀ i : Fin k, i.val ≤ (K.embedding i).val := by
    cases k with
    | zero => intro i; exact i.elim0
    | succ k =>
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hlt : (K.embedding i.castSucc).val < (K.embedding i.succ).val :=
          K.embedding.strictMono Fin.castSucc_lt_succ
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
  have hsum : (∑ i : Fin k, i.val) = k.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id, Nat.choose_two_right]
  change k.choose 2 ≤ ∑ i : Fin k, (K.embedding i).val
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => h i

/-- Every summand survives division by the forced power of `X` with a natural
degree and has nonnegative scalar weight. -/
theorem hankelTerms_degree_and_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {k : ℕ}
    (I J : Fin k ↪o ℕ) :
    ∀ t ∈ hankelTerms θ r I J, k.choose 2 ≤ t.1 ∧ 0 ≤ t.2 := by
  intro t ht
  unfold hankelTerms at ht
  dsimp only at ht
  obtain ⟨K, _, hK⟩ := mem_sumTerms.mp ht
  obtain ⟨ab, hab, c, hc, rfl⟩ := mem_mulTerms.mp hK
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mulTerms.mp hab
  simp only [List.mem_singleton] at ha
  subst a
  refine ⟨?_, mul_nonneg (mul_nonneg ?_ (outputTerms_nonneg hθ r _ _ _ hb))
    (outputTerms_nonneg hθ r _ _ _ hc)⟩
  · have h := heightContribution_degree (tailRho θ r) K
    change k.choose 2 ≤ (heightContribution (tailRho θ r) K).1 + b.1 + c.1
    omega
  · change 0 ≤ ∏ i : Fin k, ∏ h ∈ Finset.range (K.embedding i).val, tailRho θ r (h + 1)
    exact Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun h _ => (tailRho_pos hθ r (Nat.succ_pos h)).le

/-- Iterating `divX` divides the minor exactly by the forced monomial. -/
theorem zengHankelMinor_eq_X_pow_mul_normalized {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) {k : ℕ}
    (I J : Fin k ↪o ℕ) :
    zengHankelMinor θ r I J = X ^ k.choose 2 * normalizedHankelMinor θ r I J := by
  apply Polynomial.ext
  intro j
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · rw [normalizedHankelMinor, coeff_iterate_divX, Nat.sub_add_cancel hj]
  · have hzero (ts : List Contribution) (h : ∀ t ∈ ts, k.choose 2 ≤ t.1) :
        coefficientTerms j ts = 0 := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        have ht := h t (by simp)
        have hne : t.1 ≠ j := by omega
        change (if t.1 = j then t.2 else 0) + coefficientTerms j ts = 0
        rw [ite_eq_right hne, zero_add]
        exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [coeff_zengHankelMinor hθ]
    exact hzero _ (fun t ht => (hankelTerms_degree_and_nonneg hθ r I J t ht).1)

end

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
