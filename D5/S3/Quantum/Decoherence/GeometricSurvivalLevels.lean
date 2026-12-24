/- GID: D5/S3/Quantum/Decoherence/GeometricSurvivalLevels
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/GeometricSurvivalLevels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finitely many energy levels keep a geometric survival law only for a bounded time. -/
import D5.S3.Quantum.Entanglement.ChoiKiemKye.ConstructionReduction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Quantum.Decoherence.GeometricSurvivalLevels

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

variable {n T : ℕ} {p : Fin n → ℝ} {z : Fin n → ℂ} {x : ℝ}

/-- A probability vector `p` on `n` phases `z` whose return amplitudes
`a t = ∑ k, p k * z k ^ t` satisfy `|a t| ^ 2 = x ^ t` for `1 ≤ t ≤ T`. -/
structure GeometricSurvival (p : Fin n → ℝ) (z : Fin n → ℂ) (x : ℝ) (T : ℕ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  sum_eq_one : ∑ k, p k = 1
  norm_eq_one : ∀ k, ‖z k‖ = 1
  law : ∀ t, 1 ≤ t → t ≤ T → Complex.normSq (∑ k, (p k : ℂ) * z k ^ t) = x ^ t

/-- The comparison matrix: `1` on the diagonal and `-√x ^ |i - j|` off the diagonal. -/
noncomputable def comparisonMatrix (x : ℝ) (T : ℕ) : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ :=
  Matrix.of fun i j => if i = j then 1 else -√x ^ ((i : ℤ) - (j : ℤ)).natAbs

private theorem mul_conj_of_norm {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

private theorem law_zero (h : GeometricSurvival p z x T) {t : ℕ} (ht : t ≤ T) :
    Complex.normSq (∑ k, (p k : ℂ) * z k ^ t) = x ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · simp [← Complex.ofReal_sum, h.sum_eq_one]
  · exact h.law t h0 ht

private theorem ratio_nonneg (h : GeometricSurvival p z x T) (hT : 1 ≤ T) : 0 ≤ x := by
  have := h.law 1 le_rfl hT
  rw [pow_one] at this
  exact this ▸ Complex.normSq_nonneg _

/-- The entries of the Gram matrix of the orbit have the prescribed modulus. -/
private theorem gram_normSq (h : GeometricSurvival p z x T) (i j : Fin (T + 1)) :
    Complex.normSq (∑ k, (p k : ℂ) * (z k ^ (i : ℕ) * conj (z k) ^ (j : ℕ))) =
      x ^ ((i : ℤ) - (j : ℤ)).natAbs := by
  have key : ∀ a b : ℕ, a ≤ b → b ≤ T →
      Complex.normSq (∑ k, (p k : ℂ) * (z k ^ b * conj (z k) ^ a)) = x ^ (b - a) := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left, ← law_zero h (by omega : d ≤ T)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, mul_right_comm (z k ^ a), ← mul_pow, mul_conj_of_norm (h.norm_eq_one k), one_pow,
      one_mul]
  rcases le_total (j : ℕ) (i : ℕ) with hij | hij
  · rw [key _ _ hij (by omega)]
    congr 1
    omega
  · rw [← Complex.normSq_conj, map_sum]
    have : ∑ k, conj ((p k : ℂ) * (z k ^ (i : ℕ) * conj (z k) ^ (j : ℕ))) =
        ∑ k, (p k : ℂ) * (z k ^ (j : ℕ) * conj (z k) ^ (i : ℕ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
      ring
    rw [this, key _ _ hij (by omega)]
    congr 1
    omega

/-- A weighted sum of squared moduli of polynomials is the quadratic form of the moment matrix. -/
private theorem weighted_normSq {ι : Type*} [Fintype ι] (q : ι → ℝ) (u : ι → ℂ)
    (v : Fin (T + 1) → ℂ) :
    ((∑ k, q k * Complex.normSq (∑ j, v j * u k ^ (j : ℕ)) : ℝ) : ℂ) =
      ∑ i, ∑ j, v i * conj (v j) * ∑ k, (q k : ℂ) * (u k ^ (i : ℕ) * conj (u k) ^ (j : ℕ)) := by
  push_cast
  simp_rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow]
  ring

/-- The two-sided geometric row sum. -/
private theorem row_sum (y : ℝ) (i : Fin (T + 1)) :
    (1 - y) * ∑ j : Fin (T + 1), y ^ ((i : ℤ) - (j : ℤ)).natAbs =
      1 + y - y ^ ((i : ℕ) + 1) - y ^ (T - i + 1) := by
  have key : ∀ d m : ℕ, (1 - y) * ∑ j ∈ Finset.range (m + d + 1), y ^ ((m : ℤ) - (j : ℤ)).natAbs =
      1 + y - y ^ (m + 1) - y ^ (d + 1) := by
    intro d m
    induction d with
    | zero =>
      have base : (1 - y) * ∑ j ∈ Finset.range (m + 1), y ^ (m - j) = 1 - y ^ (m + 1) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
          have : ∑ j ∈ Finset.range (m + 1), y ^ (m + 1 - j) =
              y * ∑ j ∈ Finset.range (m + 1), y ^ (m - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← pow_succ']
            congr 1
            have := Finset.mem_range.mp hj
            omega
          rw [this]
          linear_combination y * ih
      have : ∑ j ∈ Finset.range (m + 0 + 1), y ^ ((m : ℤ) - (j : ℤ)).natAbs =
          ∑ j ∈ Finset.range (m + 1), y ^ (m - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        congr 1
        have := Finset.mem_range.mp hj
        omega
      rw [this, base]
      ring
    | succ d ih =>
      rw [← add_assoc, Finset.sum_range_succ, mul_add, ih]
      have : ((m : ℤ) - ((m + d + 1 : ℕ) : ℤ)).natAbs = d + 1 := by omega
      rw [this]
      ring
  obtain ⟨i, hi⟩ := i
  have := key (T - i) i
  rw [show i + (T - i) + 1 = T + 1 by omega] at this
  rw [← this, Finset.sum_range]

/-- The test vector solving `∑ j, x ^ |i - j| * y j = 1`. -/
private noncomputable def testVector (x : ℝ) (T : ℕ) (j : Fin (T + 1)) : ℝ :=
  ((1 - x) + (if j = 0 then x else 0) + if j = Fin.last T then x else 0) / (1 + x)

private theorem testVector_row (hx : 0 ≤ x) (i : Fin (T + 1)) :
    ∑ j : Fin (T + 1), x ^ ((i : ℤ) - (j : ℤ)).natAbs * testVector x T j = 1 := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have hr := row_sum x i
  have h0 : ((i : ℤ) - (((0 : Fin (T + 1)) : ℕ) : ℤ)).natAbs = i := by simp
  have hl : ((i : ℤ) - ((Fin.last T : ℕ) : ℤ)).natAbs = T - i := by
    rw [Fin.val_last]
    omega
  simp_rw [testVector, mul_div_assoc', ← Finset.sum_div, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h0, hl, ← Finset.sum_mul]
  rw [div_eq_one_iff_eq h1]
  linear_combination hr

private theorem testVector_sum (hx : 0 ≤ x) :
    ∑ j, testVector x T j = 1 + T * (1 - x) / (1 + x) := by
  have h1 : (1 + x) ≠ 0 := by positivity
  simp_rw [testVector, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- **Horizon bound.** If `n` levels keep the survival law `|a t| ^ 2 = x ^ t` through time `T`,
then `(∑ k, p k ^ 2) (1 + T (1 - x) / (1 + x)) ≤ 1`, and therefore
`T (1 - x) ≤ (n - 1) (1 + x)`. For `1 ≤ T` the law itself gives `0 ≤ x`; for `T = 0` the last
inequality fails at `n = 2`, `x = -2`. -/
theorem horizon_bound (h : GeometricSurvival p z x T) (hx : 0 ≤ x) :
    (∑ k, p k ^ 2) * (1 + T * (1 - x) / (1 + x)) ≤ 1 ∧
      T * (1 - x) ≤ (n - 1) * (1 + x) := by
  set c : ℝ := 1 + T * (1 - x) / (1 + x) with hc
  have h1 : 0 < 1 + x := by positivity
  have hs0 : 0 ≤ ∑ k, p k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  -- the quadratic form of the kernel at the test vector is its coordinate sum
  have hform : ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), testVector x T i * testVector x T j *
      x ^ ((i : ℤ) - (j : ℤ)).natAbs = c := by
    rw [hc, ← testVector_sum hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (mul_one (testVector x T i))
    refine Eq.trans ?_ (congrArg (testVector x T i * ·) (testVector_row hx i))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the same form is a nonnegative combination of squared moduli over pairs of levels
  have hpair : ∑ kl : Fin n × Fin n, (p kl.1 * p kl.2) *
      Complex.normSq (∑ j, (testVector x T j : ℂ) * (z kl.1 * conj (z kl.2)) ^ (j : ℕ)) = c := by
    rw [← hform]
    apply Complex.ofReal_injective
    rw [weighted_normSq (fun kl : Fin n × Fin n => p kl.1 * p kl.2)
      (fun kl => z kl.1 * conj (z kl.2)) (fun j => (testVector x T j : ℂ))]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, ← gram_normSq h i j, ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum, Fintype.sum_prod_type, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have hdiag : (∑ k, p k ^ 2) * c ^ 2 ≤ c := by
    refine le_trans ?_ (le_of_eq hpair)
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun l _ =>
      mul_nonneg (mul_nonneg (h.nonneg k) (h.nonneg l)) (Complex.normSq_nonneg _))
      (Finset.mem_univ k))
    simp only [mul_conj_of_norm (h.norm_eq_one k), one_pow, mul_one]
    rw [← Complex.ofReal_sum, testVector_sum hx, Complex.normSq_ofReal, ← hc]
    ring
  have hfirst : (∑ k, p k ^ 2) * c ≤ 1 := by
    rcases le_or_gt c 0 with hc0 | hc0
    · nlinarith
    · nlinarith
  refine ⟨hfirst, ?_⟩
  have hcs : 1 ≤ (n : ℝ) * ∑ k, p k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
    simpa [h.sum_eq_one] using this
  have hn : c ≤ n := by
    rcases le_or_gt c 0 with hc0 | hc0
    · exact hc0.trans (Nat.cast_nonneg n)
    · nlinarith [mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg (α := ℝ) n)]
  have : T * (1 - x) / (1 + x) ≤ n - 1 := by linarith
  rwa [div_le_iff₀ h1] at this

/-- **Matrix criterion.** If the comparison matrix of order `T + 1` is positive definite, a system
keeping the survival law through time `T` has at least `T + 1` levels. -/
theorem levels_of_comparisonMatrix_posDef (h : GeometricSurvival p z x T)
    (hM : (comparisonMatrix x T).PosDef) : T + 1 ≤ n := by
  by_contra hn
  have hker := LinearMap.ker_ne_bot_of_finrank_lt
    (f := (Matrix.of fun (k : Fin n) (j : Fin (T + 1)) => z k ^ (j : ℕ)).mulVecLin)
    (by simpa using hn)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hzero : ∀ k, ∑ j, v j * z k ^ (j : ℕ) = 0 := by
    intro k
    have := congrFun (LinearMap.mem_ker.mp hv) k
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hsum := weighted_normSq p z v
  simp only [hzero, map_zero, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero] at hsum
  have ha0 : (fun i => ‖v i‖) ≠ 0 := by
    intro h0
    apply hv0
    funext i
    exact norm_eq_zero.mp (congrFun h0 i)
  have hpos := hM.dotProduct_mulVec_pos ha0
  have hle : star (fun i => ‖v i‖) ⬝ᵥ (comparisonMatrix x T *ᵥ fun i => ‖v i‖) ≤
      ∑ i, ∑ j, (v i * conj (v j) *
        ∑ k, (p k : ℂ) * (z k ^ (i : ℕ) * conj (z k) ^ (j : ℕ))).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    by_cases hij : i = j
    · subst hij
      have hA : ∑ k, (p k : ℂ) * (z k ^ (i : ℕ) * conj (z k) ^ (i : ℕ)) = 1 := by
        simp_rw [← mul_pow, mul_conj_of_norm (h.norm_eq_one _), one_pow, mul_one]
        rw [← Complex.ofReal_sum, h.sum_eq_one, Complex.ofReal_one]
      rw [hA, mul_one, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp [comparisonMatrix, sq]
    · have hT : 1 ≤ T := by
        by_contra hT
        exact hij (Fin.ext (by omega))
      have hnorm : ‖∑ k, (p k : ℂ) * (z k ^ (i : ℕ) * conj (z k) ^ (j : ℕ))‖ =
          √x ^ ((i : ℤ) - (j : ℤ)).natAbs := by
        rw [Complex.norm_def, gram_normSq h i j]
        refine (Real.sqrt_eq_iff_mul_self_eq (pow_nonneg (ratio_nonneg h hT) _)
          (pow_nonneg (Real.sqrt_nonneg x) _)).mpr ?_
        rw [← mul_pow, Real.mul_self_sqrt (ratio_nonneg h hT)]
      have hre := (abs_le.mp (Complex.abs_re_le_norm (v i * conj (v j) *
        ∑ k, (p k : ℂ) * (z k ^ (i : ℕ) * conj (z k) ^ (j : ℕ))))).1
      rw [norm_mul, norm_mul, hnorm, RCLike.norm_conj] at hre
      refine le_trans (le_of_eq ?_) hre
      simp only [comparisonMatrix, Matrix.of_apply, ite_eq_right hij]
      ring
  have hre0 := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.zero_re] at hre0
  linarith

private theorem comparisonMatrix_isHermitian (x : ℝ) (T : ℕ) :
    (comparisonMatrix x T).IsHermitian := by
  ext i j
  simp only [comparisonMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    congr 2
    omega

/-- **Range of the criterion.** The comparison matrices of all orders are positive definite
exactly for `x ≤ 1 / 9`. (For `x ≤ 0` the square root is `0` and the matrix is the identity.) -/
theorem comparisonMatrix_posDef_iff :
    (∀ T, (comparisonMatrix x T).PosDef) ↔ x ≤ 1 / 9 := by
  have hr0 : 0 ≤ √x := Real.sqrt_nonneg x
  constructor
  · intro hM
    by_contra hx
    have hr : 1 / 3 < √x := by
      rw [show (1 / 3 : ℝ) = √(1 / 9) by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (not_le.mp hx)
    generalize hrdef : √x = r at hr hr0
    have hform : ∀ T : ℕ, 0 < ∑ i : Fin (T + 1),
        (2 - ∑ j : Fin (T + 1), r ^ ((i : ℤ) - (j : ℤ)).natAbs) := by
      intro T
      have hpos := (hM T).dotProduct_mulVec_pos (x := fun _ => 1)
        (fun h0 => one_ne_zero (congrFun h0 0))
      refine lt_of_lt_of_eq hpos ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, one_mul, mul_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      have : ∀ j, comparisonMatrix x T i j + r ^ ((i : ℤ) - (j : ℤ)).natAbs =
          if i = j then 2 else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij
          norm_num [comparisonMatrix]
        · simp [comparisonMatrix, hij, hrdef]
      simp [this]
    rcases le_or_gt 1 r with h1 | h1
    · have := hform 1
      simp [Fin.sum_univ_two] at this
      linarith
    · -- the total sum is at most `((T + 1) (1 - 3 r) + 2 r / (1 - r)) / (1 - r)`
      have hr1 : 0 < 1 - r := by linarith
      have hgeom : ∀ N : ℕ, ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
        intro N
        rw [le_div_iff₀ hr1]
        have := geom_sum_mul r N
        nlinarith [pow_nonneg hr0 N]
      obtain ⟨T, hT⟩ := exists_nat_gt (2 * r / (1 - r) / (3 * r - 1))
      have hbound : (1 - r) * ∑ i : Fin (T + 1),
          (2 - ∑ j : Fin (T + 1), r ^ ((i : ℤ) - (j : ℤ)).natAbs) ≤
          (T + 1) * (1 - 3 * r) + 2 * r / (1 - r) := by
        rw [Finset.mul_sum]
        have hterm : ∀ i : Fin (T + 1),
            (1 - r) * (2 - ∑ j : Fin (T + 1), r ^ ((i : ℤ) - (j : ℤ)).natAbs) =
              (1 - 3 * r) + (r * r ^ (i : ℕ) + r * r ^ (T - i)) := by
          intro i
          have := row_sum r i
          rw [pow_succ, pow_succ] at this
          linear_combination -this
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs1 : ∑ i : Fin (T + 1), r ^ (i : ℕ) ≤ 1 / (1 - r) := by
          rw [← Finset.sum_range (fun i => r ^ i)]
          exact hgeom _
        have hs2 : ∑ i : Fin (T + 1), r ^ (T - i) ≤ 1 / (1 - r) := by
          rw [← Finset.sum_range (fun i => r ^ (T - i))]
          have := Finset.sum_range_reflect (fun i => r ^ i) (T + 1)
          simp only [Nat.add_sub_cancel] at this
          rw [this]
          exact hgeom _
        have hsplit : 2 * r / (1 - r) = r * (1 / (1 - r)) + r * (1 / (1 - r)) := by ring
        rw [hsplit]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith [mul_le_mul_of_nonneg_left hs1 hr0, mul_le_mul_of_nonneg_left hs2 hr0]
      have hpos := mul_pos hr1 (hform T)
      rw [div_lt_iff₀ (by linarith)] at hT
      linarith
  · intro hx T
    have hr : √x ≤ 1 / 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hrow : ∀ i : Fin (T + 1), ∑ j ∈ Finset.univ.erase i,
        √x ^ ((i : ℤ) - (j : ℤ)).natAbs < 1 := by
      intro i
      have hsum := row_sum (√x) i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, Int.natAbs_zero,
        pow_zero] at hsum
      rcases hr0.eq_or_lt with h0 | h0
      · rw [← h0, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _)] at hsum
        rw [← h0]
        linarith
      · have h1 : 0 < √x ^ ((i : ℕ) + 1) := pow_pos h0 _
        have h2 : 0 < √x ^ (T - i + 1) := pow_pos h0 _
        nlinarith
    have hC : ((comparisonMatrix x T).map Complex.ofReal).PosDef := by
      refine D5.S3.Quantum.Entanglement.ChoiKiemKye.ConstructionReduction.Path.scaled_dominance_posDef
        ((comparisonMatrix_isHermitian x T).map _ fun _ => (Complex.conj_ofReal _).symm)
        (fun _ => 1) (fun _ => one_ne_zero) fun i => ?_
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j hj => ?_)
        (lt_of_lt_of_eq (hrow i) (by simp [comparisonMatrix]))
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [comparisonMatrix, hij, abs_of_nonneg hr0]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (comparisonMatrix_isHermitian x T) fun v hv => ?_
    have := hC.dotProduct_mulVec_pos (x := fun i => (v i : ℂ)) (fun h0 => hv (by
      funext i
      exact Complex.ofReal_eq_zero.mp (congrFun h0 i)))
    rw [← Complex.zero_lt_real]
    refine lt_of_lt_of_eq this ?_
    simp [dotProduct, Matrix.mulVec, Complex.conj_ofReal]

/-- Real parts of the powers of a phase satisfy the Chebyshev recursion. -/
private theorem re_pow_add_two {u : ℂ} (hu : u * conj u = 1) (t : ℕ) :
    (u ^ (t + 2)).re = 2 * u.re * (u ^ (t + 1)).re - (u ^ t).re := by
  have h1 : u ^ (t + 2) = ((2 * u.re : ℝ) : ℂ) * u ^ (t + 1) - u ^ t := by
    rw [← Complex.add_conj]
    linear_combination -(u ^ t) * hu
  rw [h1, Complex.sub_re, Complex.re_ofReal_mul]

/-- Survival probability of three levels in terms of the three phase differences. -/
private theorem normSq_three {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (q₀ q₁ q₂ : ℝ) :
    Complex.normSq (q₀ * a + q₁ * b + q₂ * c) =
      (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) + 2 * q₁ * q₂ * (b * conj c).re + 2 * q₂ * q₀ * (c * conj a).re +
        2 * q₀ * q₁ * (a * conj b).re := by
  have sq_norm : ∀ {u : ℂ}, ‖u‖ = 1 → u.re * u.re + u.im * u.im = 1 := by
    intro u hu
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu]
    norm_num
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination q₀ ^ 2 * sq_norm ha + q₁ ^ 2 * sq_norm hb + q₂ ^ 2 * sq_norm hc

/-- The cosines of three phase differences that add up to zero satisfy the Gram relation. -/
private theorem gram_relation {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    1 - (b * conj c).re ^ 2 - (c * conj a).re ^ 2 - (a * conj b).re ^ 2 +
      2 * (b * conj c).re * (c * conj a).re * (a * conj b).re = 0 := by
  have sq_norm : ∀ {u : ℂ}, ‖u‖ = 1 → u.re * u.re + u.im * u.im = 1 := by
    intro u hu
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have h1 := sq_norm ha
  have h2 := sq_norm hb
  have h3 := sq_norm hc
  have key : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) *
        (c.re * c.re + c.im * c.im) -
      (a.re * a.re + a.im * a.im) * (b * conj c).re ^ 2 -
      (b.re * b.re + b.im * b.im) * (c * conj a).re ^ 2 -
      (c.re * c.re + c.im * c.im) * (a * conj b).re ^ 2 +
      2 * (b * conj c).re * (c * conj a).re * (a * conj b).re = 0 := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1, h2, h3] at key
  linear_combination key

/-- The moments `∑ w (1 - y) y ^ j` of three nodes forced by the survival law. -/
private theorem moments {s x w₁ w₂ w₃ y₁ y₂ y₃ : ℝ} (h0 : s + w₁ + w₂ + w₃ = 1)
    (h1 : s + w₁ * y₁ + w₂ * y₂ + w₃ * y₃ = x)
    (h2 : s + w₁ * (2 * y₁ ^ 2 - 1) + w₂ * (2 * y₂ ^ 2 - 1) + w₃ * (2 * y₃ ^ 2 - 1) = x ^ 2)
    (h3 : s + w₁ * (4 * y₁ ^ 3 - 3 * y₁) + w₂ * (4 * y₂ ^ 3 - 3 * y₂) +
      w₃ * (4 * y₃ ^ 3 - 3 * y₃) = x ^ 3) :
    w₁ * (1 - y₁) + w₂ * (1 - y₂) + w₃ * (1 - y₃) = 1 - x ∧
      w₁ * (1 - y₁) * y₁ + w₂ * (1 - y₂) * y₂ + w₃ * (1 - y₃) * y₃ = -(x - 1) ^ 2 / 2 ∧
      w₁ * (1 - y₁) * y₁ ^ 2 + w₂ * (1 - y₂) * y₂ ^ 2 + w₃ * (1 - y₃) * y₃ ^ 2 =
        -(x - 1) * (x ^ 2 - x + 2) / 4 := by
  refine ⟨by linear_combination h0 - h1, by linear_combination h1 - (h2 + h0) / 2,
    by linear_combination (h2 + h0) / 2 - (h3 + 3 * h1) / 4⟩

/-- Eliminating the symmetric functions of three phase differences leaves one real quadratic. -/
private theorem three_level_quadratic {s x w₁ w₂ w₃ y₁ y₂ y₃ : ℝ} (h0 : s + w₁ + w₂ + w₃ = 1)
    (h1 : s + w₁ * y₁ + w₂ * y₂ + w₃ * y₃ = x)
    (h2 : s + w₁ * (2 * y₁ ^ 2 - 1) + w₂ * (2 * y₂ ^ 2 - 1) + w₃ * (2 * y₃ ^ 2 - 1) = x ^ 2)
    (h3 : s + w₁ * (4 * y₁ ^ 3 - 3 * y₁) + w₂ * (4 * y₂ ^ 3 - 3 * y₂) +
      w₃ * (4 * y₃ ^ 3 - 3 * y₃) = x ^ 3)
    (h4 : s + w₁ * (8 * y₁ ^ 4 - 8 * y₁ ^ 2 + 1) + w₂ * (8 * y₂ ^ 4 - 8 * y₂ ^ 2 + 1) +
      w₃ * (8 * y₃ ^ 4 - 8 * y₃ ^ 2 + 1) = x ^ 4)
    (h5 : s + w₁ * (16 * y₁ ^ 5 - 20 * y₁ ^ 3 + 5 * y₁) +
      w₂ * (16 * y₂ ^ 5 - 20 * y₂ ^ 3 + 5 * y₂) +
      w₃ * (16 * y₃ ^ 5 - 20 * y₃ ^ 3 + 5 * y₃) = x ^ 5)
    (hrel : 1 - y₁ ^ 2 - y₂ ^ 2 - y₃ ^ 2 + 2 * y₁ * y₂ * y₃ = 0) :
    (x - 1) ^ 2 * (x + 1) * (4 * (y₁ + y₂ + y₃) ^ 2 + (6 - 2 * x) * (y₁ + y₂ + y₃) +
      x ^ 2 - x + 2) = 0 := by
  obtain ⟨m0, m1, m2⟩ := moments h0 h1 h2 h3
  have m3 : w₁ * (1 - y₁) * y₁ ^ 3 + w₂ * (1 - y₂) * y₂ ^ 3 + w₃ * (1 - y₃) * y₃ ^ 3 =
      -(x - 1) ^ 2 * (x ^ 2 + 3) / 8 := by
    linear_combination (h3 + 3 * h1) / 4 - (h4 + 4 * h2 + 3 * h0) / 8
  have m4 : w₁ * (1 - y₁) * y₁ ^ 4 + w₂ * (1 - y₂) * y₂ ^ 4 + w₃ * (1 - y₃) * y₃ ^ 4 =
      -(x - 1) * (x ^ 4 - x ^ 3 + 4 * x ^ 2 - 4 * x + 6) / 16 := by
    linear_combination (h4 + 4 * h2 + 3 * h0) / 8 - (h5 + 5 * h3 + 10 * h1) / 16
  generalize he : y₁ + y₂ + y₃ = e
  generalize he3 : y₁ * y₂ * y₃ = e₃
  have he2 : y₁ * y₂ + y₂ * y₃ + y₃ * y₁ = (e ^ 2 - 1) / 2 - e₃ := by
    rw [← he, ← he3]
    linear_combination hrel / 2
  -- Vieta relations between consecutive moments
  have v0 : -(x - 1) ^ 2 * (x ^ 2 + 3) / 8 - e * (-(x - 1) * (x ^ 2 - x + 2) / 4) +
      ((e ^ 2 - 1) / 2 - e₃) * (-(x - 1) ^ 2 / 2) - e₃ * (1 - x) = 0 := by
    rw [← m0, ← m1, ← m2, ← m3, ← he2, ← he, ← he3]
    ring
  have v1 : -(x - 1) * (x ^ 4 - x ^ 3 + 4 * x ^ 2 - 4 * x + 6) / 16 -
      e * (-(x - 1) ^ 2 * (x ^ 2 + 3) / 8) +
      ((e ^ 2 - 1) / 2 - e₃) * (-(x - 1) * (x ^ 2 - x + 2) / 4) - e₃ * (-(x - 1) ^ 2 / 2) = 0 := by
    rw [← m1, ← m2, ← m3, ← m4, ← he2, ← he, ← he3]
    ring
  linear_combination -16 * (x - 1) * (x + 1) * v1 + 8 * x * (x - 1) * (x + 1) * v0

/-- The survival law of three levels in terms of the powers of the three phase differences. -/
private theorem three_level_law {p : Fin 3 → ℝ} {z : Fin 3 → ℂ} (h : GeometricSurvival p z x T)
    {t : ℕ} (ht : t ≤ T) :
    (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + 2 * p 1 * p 2 * ((z 1 * conj (z 2)) ^ t).re +
      2 * p 2 * p 0 * ((z 2 * conj (z 0)) ^ t).re +
      2 * p 0 * p 1 * ((z 0 * conj (z 1)) ^ t).re = x ^ t := by
  have hn : ∀ k, ‖z k ^ t‖ = 1 := fun k => by rw [norm_pow, h.norm_eq_one, one_pow]
  rw [← law_zero h ht, Fin.sum_univ_three, normSq_three (hn 0) (hn 1) (hn 2)]
  simp only [mul_pow, map_pow]

private theorem cheb_two {u : ℂ} (hu : u * conj u = 1) : (u ^ 2).re = 2 * u.re ^ 2 - 1 := by
  have := re_pow_add_two hu 0
  simp only [zero_add, pow_one, pow_zero, Complex.one_re] at this
  linear_combination this

private theorem cheb_three {u : ℂ} (hu : u * conj u = 1) :
    (u ^ 3).re = 4 * u.re ^ 3 - 3 * u.re := by
  have := re_pow_add_two hu 1
  simp only [Nat.reduceAdd, pow_one] at this
  linear_combination this + 2 * u.re * cheb_two hu

private theorem cheb_four {u : ℂ} (hu : u * conj u = 1) :
    (u ^ 4).re = 8 * u.re ^ 4 - 8 * u.re ^ 2 + 1 := by
  linear_combination re_pow_add_two hu 2 + 2 * u.re * cheb_three hu - cheb_two hu

private theorem cheb_five {u : ℂ} (hu : u * conj u = 1) :
    (u ^ 5).re = 16 * u.re ^ 5 - 20 * u.re ^ 3 + 5 * u.re := by
  linear_combination re_pow_add_two hu 3 + 2 * u.re * cheb_four hu - cheb_three hu

private theorem mul_conj_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    a * conj b * conj (a * conj b) = 1 :=
  mul_conj_of_norm (by rw [norm_mul, RCLike.norm_conj, ha, hb, one_mul])

private theorem three_levels {p : Fin 3 → ℝ} {z : Fin 3 → ℂ} (h : GeometricSurvival p z x T)
    (hx : x ≠ 1) : T ≤ 4 := by
  by_contra hT
  have hx0 := ratio_nonneg h (by omega)
  have c₁ := mul_conj_unit (h.norm_eq_one 1) (h.norm_eq_one 2)
  have c₂ := mul_conj_unit (h.norm_eq_one 2) (h.norm_eq_one 0)
  have c₃ := mul_conj_unit (h.norm_eq_one 0) (h.norm_eq_one 1)
  have e0 := three_level_law h (t := 0) (by omega)
  have e1 := three_level_law h (t := 1) (by omega)
  have e2 := three_level_law h (t := 2) (by omega)
  have e3 := three_level_law h (t := 3) (by omega)
  have e4 := three_level_law h (t := 4) (by omega)
  have e5 := three_level_law h (t := 5) (by omega)
  simp only [pow_zero, Complex.one_re, mul_one] at e0
  simp only [pow_one] at e1
  rw [cheb_two c₁, cheb_two c₂, cheb_two c₃] at e2
  rw [cheb_three c₁, cheb_three c₂, cheb_three c₃] at e3
  rw [cheb_four c₁, cheb_four c₂, cheb_four c₃] at e4
  rw [cheb_five c₁, cheb_five c₂, cheb_five c₃] at e5
  have hq := three_level_quadratic e0 e1 e2 e3 e4 e5
    (gram_relation (h.norm_eq_one 0) (h.norm_eq_one 1) (h.norm_eq_one 2))
  have hne : (x - 1) ^ 2 * (x + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hx)) (by positivity)
  have hq' := (mul_eq_zero.mp hq).resolve_left hne
  generalize (z 1 * conj (z 2)).re + (z 2 * conj (z 0)).re + (z 0 * conj (z 1)).re = e at hq'
  -- a real root exists only for `x ≤ 1 / 3`, against the horizon bound
  have hthird : x ≤ 1 / 3 := by
    by_contra hlt
    nlinarith [sq_nonneg (4 * e + 3 - x), mul_pos (sub_pos.mpr (not_le.mp hlt))
      (by linarith : 0 < 1 + x)]
  have hb := (horizon_bound h hx0).2
  have hT5 : (5 : ℝ) ≤ T := by exact_mod_cast (by omega : 5 ≤ T)
  norm_num at hb
  nlinarith

private theorem two_levels {p : Fin 3 → ℝ} {z : Fin 3 → ℂ} (h : GeometricSurvival p z x T)
    (hx : x ≠ 1) (hp : p 0 = 0) : T ≤ 2 := by
  by_contra hT
  have hx0 := ratio_nonneg h (by omega)
  have c₁ := mul_conj_unit (h.norm_eq_one 1) (h.norm_eq_one 2)
  have c₂ := mul_conj_unit (h.norm_eq_one 2) (h.norm_eq_one 0)
  have c₃ := mul_conj_unit (h.norm_eq_one 0) (h.norm_eq_one 1)
  have e0 := three_level_law h (t := 0) (by omega)
  have e1 := three_level_law h (t := 1) (by omega)
  have e2 := three_level_law h (t := 2) (by omega)
  have e3 := three_level_law h (t := 3) (by omega)
  simp only [pow_zero, Complex.one_re, mul_one] at e0
  simp only [pow_one] at e1
  rw [cheb_two c₁, cheb_two c₂, cheb_two c₃] at e2
  rw [cheb_three c₁, cheb_three c₂, cheb_three c₃] at e3
  obtain ⟨m0, m1, m2⟩ := moments e0 e1 e2 e3
  simp only [hp, mul_zero, zero_mul, add_zero] at m0 m1 m2
  have hz : (x - 1) ^ 2 * (x + 1) = 0 := by
    generalize 2 * p 1 * p 2 * (1 - (z 1 * conj (z 2)).re) = m at m0 m1 m2
    generalize (z 1 * conj (z 2)).re = y at m1 m2
    have hy : m * (m * y ^ 2) = (m * y) ^ 2 := by ring
    rw [m2, m1, m0] at hy
    linear_combination 4 * hy
  exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hx)) (by positivity) hz

/-- A level of weight zero can be added. -/
private theorem add_empty_level (h : GeometricSurvival p z x T) :
    GeometricSurvival (vecCons 0 p) (vecCons 1 z) x T where
  nonneg k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simpa using h.nonneg k
  sum_eq_one := by simpa [Fin.sum_univ_succ] using h.sum_eq_one
  norm_eq_one k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simpa using h.norm_eq_one k
  law t h1 h2 := by simpa [Fin.sum_univ_succ] using h.law t h1 h2

/-- **Two and three levels.** For `x ≠ 1`, at most two levels keep the survival law at most
through time `2`, and at most three levels at most through time `4`. For `x = 1` a single
stationary level keeps the law forever. -/
theorem horizon_of_few_levels (h : GeometricSurvival p z x T) (hx : x ≠ 1) :
    (n ≤ 2 → T ≤ 2) ∧ (n ≤ 3 → T ≤ 4) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simpa using h.sum_eq_one
  have h2 : n ≤ 2 → T ≤ 2 := by
    intro hn2
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact two_levels (add_empty_level (add_empty_level h)) hx rfl
    · exact two_levels (add_empty_level h) hx rfl
  refine ⟨h2, fun hn3 => ?_⟩
  rcases Nat.lt_or_ge 2 n with h3 | h3
  · obtain rfl : n = 3 := by omega
    exact three_levels h hx
  · exact (h2 h3).trans (by norm_num)

end D5.S3.Quantum.Decoherence.GeometricSurvivalLevels
