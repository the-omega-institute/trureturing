/- GID: D5/S3/Geometry/Orthogonality/RationalHalfFidelityPlanarOptimality
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/RationalHalfFidelityPlanarOptimality
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Four fixed rational projective probes are optimal for planar half fidelity. -/

import D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Exact fixed projective probe count for uniform rational half fidelity on the plane. -/

namespace D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality

open Matrix
open scoped Matrix
open D5.S3.Geometry.Orthogonality.RationalHalfFidelity

private abbrev Plane := Fin 2 → ℚ
private abbrev Gate := Matrix (Fin 2) (Fin 2) ℚ
private abbrev Passes (A : Gate) (x : Plane) : Prop := HalfAt (quadraticProbe A) x

/-- The determinant of the two column vectors. A nonzero value certifies distinct rays. -/
private def wedge (p q : Plane) : ℚ := p 0 * q 1 - p 1 * q 0

private theorem wedge_swap (p q : Plane) : wedge q p = -wedge p q := by
  unfold wedge
  ring

private theorem wedge_self (p : Plane) : wedge p p = 0 := by
  unfold wedge
  ring

private theorem wedge_ne_swap {p q : Plane} (h : wedge p q ≠ 0) : wedge q p ≠ 0 := by
  simpa [wedge_swap p q] using h

private theorem dot_coords (p q : Plane) :
    p ⬝ᵥ q = p 0 * q 0 + p 1 * q 1 := Fin.sum_univ_two _

private theorem dot_self_ne_zero {p : Plane} (hp : p ≠ 0) : p ⬝ᵥ p ≠ 0 := by
  intro h
  rw [dot_coords] at h
  have h₀ : p 0 = 0 := by nlinarith only [h, sq_nonneg (p 1)]
  have h₁ : p 1 = 0 := by nlinarith only [h, sq_nonneg (p 0)]
  apply hp
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem left_ne_zero {p q : Plane} (h : wedge p q ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact h (by simp [wedge])

private theorem no_common_perpendicular {p q r : Plane} (hpq : wedge p q ≠ 0)
    (hr : r ≠ 0) (hq : q ⬝ᵥ r = 0) : p ⬝ᵥ r ≠ 0 := by
  intro hp
  have h : wedge p q * (r ⬝ᵥ r) = wedge p r * (q ⬝ᵥ r) - wedge q r * (p ⬝ᵥ r) := by
    simp only [dot_coords, wedge]
    ring
  rw [hp, hq, mul_zero, mul_zero, sub_self] at h
  exact (mul_ne_zero hpq (dot_self_ne_zero hr)) h

private def plusTurn : Gate := !![1, -1; 1, 1]

private theorem plusTurn_det : plusTurn.det = 2 := by
  norm_num [plusTurn, Matrix.det_fin_two_of]

private theorem plusTurn_mulVec (y : Plane) :
    (plusTurn *ᵥ y) 0 = y 0 - y 1 ∧ (plusTurn *ᵥ y) 1 = y 0 + y 1 := by
  constructor <;> simp [plusTurn, Matrix.mulVec, vecHead, vecTail, sub_eq_add_neg]

/-- After the plus turn, the half-fidelity equation factors into the parallel
and perpendicular conditions on the intermediate vector. -/
private theorem passes_after_turn (D : Gate) (x : Plane) :
    Passes (plusTurn * D) x ↔ (x ⬝ᵥ (D *ᵥ x)) * wedge x (D *ᵥ x) = 0 := by
  unfold Passes HalfAt quadraticProbe
  dsimp only
  rw [← mulVec_mulVec]
  generalize D *ᵥ x = y
  obtain ⟨h₀, h₁⟩ := plusTurn_mulVec y
  simp only [dot_coords, h₀, h₁, wedge]
  constructor <;> intro h
  · linear_combination -h / 4
  · linear_combination -4 * h

/-- The intermediate map has action
`x ↦ a · wedge(x,q) · p + b · wedge(p,x) · q`.
Clearing the basis determinant keeps the witness entirely polynomial. -/
private def diagonalMap (p q : Plane) (a b : ℚ) : Gate :=
  !![a * p 0 * q 1 - b * q 0 * p 1, -a * p 0 * q 0 + b * q 0 * p 0;
     a * p 1 * q 1 - b * q 1 * p 1, -a * p 1 * q 0 + b * q 1 * p 0]

private theorem diagonalMap_apply (p q x : Plane) (a b : ℚ) (i : Fin 2) :
    (diagonalMap p q a b *ᵥ x) i = a * wedge x q * p i + b * wedge p x * q i := by
  fin_cases i <;> simp [diagonalMap, Matrix.mulVec, vecHead, vecTail, wedge] <;> ring

private theorem diagonalMap_det (p q : Plane) (a b : ℚ) :
    (diagonalMap p q a b).det = a * b * wedge p q ^ 2 := by
  rw [diagonalMap, Matrix.det_fin_two_of]
  unfold wedge
  ring

private theorem diagonalMap_wedge (p q x : Plane) (a b : ℚ) :
    wedge x (diagonalMap p q a b *ᵥ x) = (b - a) * wedge p x * wedge x q := by
  simp only [wedge, diagonalMap_apply]
  ring

private theorem diagonalMap_dot (p q x : Plane) (a b : ℚ) :
    x ⬝ᵥ (diagonalMap p q a b *ᵥ x) =
      a * wedge x q * (p ⬝ᵥ x) + b * wedge p x * (q ⬝ᵥ x) := by
  simp only [dot_coords, diagonalMap_apply]
  ring

/-- If the two eigenvalues are distinct and the first is nonzero, some input
among `p + q`, `p + 2 • q`, and `p + 3 • q` fails. -/
private theorem fails_some_input {p q : Plane} {a b : ℚ} (hpq : wedge p q ≠ 0)
    (ha : a ≠ 0) (hab : b ≠ a) :
    ∃ t : ℚ, (t = 1 ∨ t = 2 ∨ t = 3) ∧
      p + t • q ≠ 0 ∧ ¬ Passes (plusTurn * diagonalMap p q a b) (p + t • q) := by
  by_contra h
  have sample (t : ℚ) (ht : t = 1 ∨ t = 2 ∨ t = 3) :
      a * (p ⬝ᵥ p) + (a + b) * (p ⬝ᵥ q) * t + b * (q ⬝ᵥ q) * t ^ 2 = 0 := by
    let x := p + t • q
    have hpx : wedge p x = t * wedge p q := by
      simp [x, wedge, Pi.smul_apply, smul_eq_mul]
      ring
    have hxq : wedge x q = wedge p q := by
      simp [x, wedge, Pi.smul_apply, smul_eq_mul]
      ring
    have hx : x ≠ 0 := left_ne_zero (hxq.symm ▸ hpq)
    have hpass : Passes (plusTurn * diagonalMap p q a b) x := by
      by_contra hfail
      exact h ⟨t, ht, hx, hfail⟩
    have hprod := (passes_after_turn _ x).mp hpass
    rw [diagonalMap_wedge, hpx, hxq] at hprod
    have ht₀ : t ≠ 0 := by rcases ht with rfl | rfl | rfl <;> norm_num
    have hdot : x ⬝ᵥ (diagonalMap p q a b *ᵥ x) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right
        (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (mul_ne_zero ht₀ hpq)) hpq)
    rw [diagonalMap_dot, hpx, hxq] at hdot
    have hfactor :
        a * wedge p q * (p ⬝ᵥ x) + b * (t * wedge p q) * (q ⬝ᵥ x) =
          wedge p q *
            (a * (p ⬝ᵥ p) + (a + b) * (p ⬝ᵥ q) * t + b * (q ⬝ᵥ q) * t ^ 2) := by
      simp [x, smul_eq_mul]
      ring
    rw [hfactor] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hpq
  have hconstant : a * (p ⬝ᵥ p) = 0 := by
    linear_combination 3 * sample 1 (Or.inl rfl) - 3 * sample 2 (Or.inr (Or.inl rfl)) +
      sample 3 (Or.inr (Or.inr rfl))
  exact (mul_ne_zero ha (dot_self_ne_zero (left_ne_zero hpq))) hconstant

private theorem ordered_three (p q r : Plane)
    (hpq : wedge p q ≠ 0) (hpr : wedge p r ≠ 0) (hqr : wedge q r ≠ 0)
    (hpr_dot : p ⬝ᵥ r ≠ 0) (hqr_dot : q ⬝ᵥ r ≠ 0) :
    ∃ A : Gate, IsUnit A ∧ Passes A p ∧ Passes A q ∧ Passes A r ∧
      ∃ x : Plane, x ≠ 0 ∧ ¬ Passes A x := by
  let a := wedge p r * (q ⬝ᵥ r)
  let b := -wedge r q * (p ⬝ᵥ r)
  let D := diagonalMap p q a b
  have ha : a ≠ 0 := mul_ne_zero hpr hqr_dot
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (wedge_ne_swap hqr)) hpr_dot
  have hr_dot : r ⬝ᵥ (D *ᵥ r) = 0 := by
    rw [diagonalMap_dot]
    dsimp only [a, b]
    ring
  have hab : b ≠ a := by
    intro heq
    rw [diagonalMap_dot, heq] at hr_dot
    have hfactor :
        a * wedge r q * (p ⬝ᵥ r) + a * wedge p r * (q ⬝ᵥ r) =
          a * wedge p q * (r ⬝ᵥ r) := by
      simp only [wedge, dot_coords]
      ring
    exact (mul_ne_zero (mul_ne_zero ha hpq)
      (dot_self_ne_zero (left_ne_zero (wedge_ne_swap hpr)))) (hfactor ▸ hr_dot)
  obtain ⟨t, _, hx, hfail⟩ := fails_some_input hpq ha hab
  refine ⟨plusTurn * D, ?_, ?_, ?_, ?_, p + t • q, hx, hfail⟩
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [det_mul, plusTurn_det, diagonalMap_det]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hpq)))
  · apply (passes_after_turn D p).mpr
    rw [diagonalMap_wedge, wedge_self]
    simp only [mul_zero, zero_mul]
  · apply (passes_after_turn D q).mpr
    rw [diagonalMap_wedge, wedge_self]
    simp only [mul_zero]
  · exact (passes_after_turn D r).mpr (by rw [hr_dot, zero_mul])

/-- Any three distinct rational projective directions admit an invertible
counterexample to uniform half fidelity. The witness input is nonzero. -/
private theorem three_probes (p q r : Plane)
    (hpq : wedge p q ≠ 0) (hpr : wedge p r ≠ 0) (hqr : wedge q r ≠ 0) :
    ∃ A : Gate, IsUnit A ∧ Passes A p ∧ Passes A q ∧ Passes A r ∧
      ∃ x : Plane, x ≠ 0 ∧ ¬ Passes A x := by
  by_cases hpr_dot : p ⬝ᵥ r = 0
  · have hqp_dot := no_common_perpendicular hqr (left_ne_zero hpq)
      ((dotProduct_comm r p).trans hpr_dot)
    have hqr_dot := no_common_perpendicular (wedge_ne_swap hpq)
      (left_ne_zero (wedge_ne_swap hpr)) hpr_dot
    obtain ⟨A, hA, hp, hr, hq, hfail⟩ :=
      ordered_three p r q hpr hpq (wedge_ne_swap hqr)
        (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
    exact ⟨A, hA, hp, hq, hr, hfail⟩
  · by_cases hqr_dot : q ⬝ᵥ r = 0
    · have hpq_dot := no_common_perpendicular hpr (left_ne_zero (wedge_ne_swap hpq))
        ((dotProduct_comm r q).trans hqr_dot)
      obtain ⟨A, hA, hq, hr, hp, hfail⟩ :=
        ordered_three q r p hqr (wedge_ne_swap hpq) (wedge_ne_swap hpr)
          (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
      exact ⟨A, hA, hp, hq, hr, hfail⟩
    · exact ordered_three p q r hpq hpr hqr hpr_dot hqr_dot

private theorem two_probes (p q : Plane) (hpq : wedge p q ≠ 0) :
    ∃ A : Gate, IsUnit A ∧ Passes A p ∧ Passes A q ∧
      ∃ x : Plane, x ≠ 0 ∧ ¬ Passes A x := by
  have h₁ : wedge p (p + q) = wedge p q := by
    simp only [wedge, Pi.add_apply]
    ring
  have h₂ : wedge q (p + q) = -wedge p q := by
    simp only [wedge, Pi.add_apply]
    ring
  obtain ⟨A, hA, hp, hq, _, hfail⟩ :=
    three_probes p q (p + q) hpq (h₁ ▸ hpq) (h₂ ▸ neg_ne_zero.mpr hpq)
  exact ⟨A, hA, hp, hq, hfail⟩

private theorem one_probe (p : Plane) (hp : p ≠ 0) :
    ∃ A : Gate, IsUnit A ∧ Passes A p ∧ ∃ x : Plane, x ≠ 0 ∧ ¬ Passes A x := by
  let q : Plane := ![-p 1, p 0]
  have h : wedge p q = p ⬝ᵥ p := by
    simp [wedge, q]
  obtain ⟨A, hA, hpass, _, hfail⟩ := two_probes p q (h ▸ dot_self_ne_zero hp)
  exact ⟨A, hA, hpass, hfail⟩

/-- A fixed set of at most three rational rays always has an invertible counterexample,
including the empty set. The hypotheses specify distinct nonzero representatives. -/
private theorem at_most_three_probes {n : ℕ} (hn : n ≤ 3) (probes : Fin n → Plane)
    (nonzero : ∀ i, probes i ≠ 0)
    (distinct : ∀ i j, i ≠ j → wedge (probes i) (probes j) ≠ 0) :
    ∃ A : Gate, IsUnit A ∧ (∀ i, Passes A (probes i)) ∧
      ∃ x : Plane, x ≠ 0 ∧ ¬ Passes A x := by
  interval_cases n
  · obtain ⟨A, hA, _, _, hfail⟩ := two_probes ![1, 0] ![0, 1] (by norm_num [wedge])
    exact ⟨A, hA, fun i => Fin.elim0 i, hfail⟩
  · obtain ⟨A, hA, h₀, hfail⟩ := one_probe (probes 0) (nonzero 0)
    exact ⟨A, hA, fun i => by simpa only [Fin.eq_zero i] using h₀, hfail⟩
  · obtain ⟨A, hA, h₀, h₁, hfail⟩ := two_probes (probes 0) (probes 1)
      (distinct 0 1 (by decide))
    exact ⟨A, hA, fun i => by fin_cases i <;> assumption, hfail⟩
  · obtain ⟨A, hA, h₀, h₁, h₂, hfail⟩ := three_probes (probes 0) (probes 1) (probes 2)
      (distinct 0 1 (by decide)) (distinct 0 2 (by decide)) (distinct 1 2 (by decide))
    exact ⟨A, hA, fun i => by fin_cases i <;> assumption, hfail⟩

-- The finite-coordinate theorem uses one orientation of the sole coordinate pair.
private theorem four_probes (A : Gate) :
    (Passes A ![1, 0] ∧ Passes A ![0, 1] ∧ Passes A ![1, 1] ∧ Passes A ![1, 2]) ↔
      ∀ x : Plane, Passes A x := by
  constructor
  · rintro ⟨h₀, h₁, hsum, hdouble⟩
    apply (RationalHalfFidelityProbeSlopes.finite_test.2 A 0 (Equiv.refl (Fin 2))).mp
    constructor
    · intro i
      fin_cases i
      · convert h₀ using 2
        ext j
        fin_cases j <;> simp [Pi.single]
      · convert h₁ using 2
        ext j
        fin_cases j <;> simp [Pi.single]
    · intro i j hij t ht
      have hi : i = 0 := by
        fin_cases i
        · rfl
        · fin_cases j <;> exact (by decide : ¬ (_ : Fin 2) < _) hij |>.elim
      have hj : j = 1 := by
        subst i
        fin_cases j
        · exact (by decide : ¬ (0 : Fin 2) < 0) hij |>.elim
        · rfl
      subst i
      subst j
      rcases ht with rfl | rfl
      · convert hsum using 2
        ext k
        fin_cases k <;> simp [Pi.single]
      · convert hdouble using 2
        ext k
        fin_cases k <;> simp [Pi.single]
  · intro h
    exact ⟨h _, h _, h _, h _⟩

/-- A choice of one nonzero representative for each of a family of distinct rational rays. -/
private def RayFamily {n : ℕ} (probes : Fin n → Plane) : Prop :=
  (∀ i, probes i ≠ 0) ∧ (∀ i j, i ≠ j → wedge (probes i) (probes j) ≠ 0)

/-- Four specified inputs detect the equation on the whole plane. At most three
fixed rays admit an invertible counterexample. Together these bounds give
the least cardinality of a determining family. -/
def PlanarProbeLaw (read : Matrix (Fin 2) (Fin 2) ℚ → (Fin 2 → ℚ) → ℚ × ℚ) : Prop :=
  (∀ A : Matrix (Fin 2) (Fin 2) ℚ,
    (HalfAt (read A) ![1, 0] ∧ HalfAt (read A) ![0, 1] ∧
      HalfAt (read A) ![1, 1] ∧ HalfAt (read A) ![1, 2]) ↔
    ∀ x : Fin 2 → ℚ, HalfAt (read A) x) ∧
  (∀ n : ℕ, n ≤ 3 → ∀ probes : Fin n → (Fin 2 → ℚ), RayFamily probes →
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, IsUnit A ∧ (∀ i, HalfAt (read A) (probes i)) ∧
      ∃ x : Fin 2 → ℚ, x ≠ 0 ∧ ¬ HalfAt (read A) x) ∧
  IsLeast {n : ℕ | ∃ probes : Fin n → (Fin 2 → ℚ), RayFamily probes ∧
    ∀ A : Matrix (Fin 2) (Fin 2) ℚ, (∀ i, HalfAt (read A) (probes i)) →
      ∀ x : Fin 2 → ℚ, HalfAt (read A) x} 4

/-- Four is the exact minimum number of fixed nonadaptive rational ray probes
for the half-fidelity equation of rational planar matrices. -/
theorem optimality : PlanarProbeLaw (quadraticProbe (ι := Fin 2)) := by
  refine ⟨four_probes, ?_, ?_⟩
  · intro n hn probes directions
    exact at_most_three_probes hn probes directions.1 directions.2
  · constructor
    · let probes : Fin 4 → Plane := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]
      have distinct : ∀ i j, i ≠ j → wedge (probes i) (probes j) ≠ 0 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          (first | exact (hij rfl).elim | norm_num [probes, wedge])
      have nonzero (i : Fin 4) : probes i ≠ 0 := by
        by_cases hi : i = 0
        · exact left_ne_zero (distinct i 1 (by simp [hi]))
        · exact left_ne_zero (distinct i 0 hi)
      refine ⟨probes, ⟨nonzero, distinct⟩, ?_⟩
      intro A h
      exact (four_probes A).mp ⟨h 0, h 1, h 2, h 3⟩
    · rintro n ⟨probes, directions, determines⟩
      by_contra! hn
      obtain ⟨A, _, hpass, x, _, hfail⟩ :=
        at_most_three_probes (by omega) probes directions.1 directions.2
      exact hfail (determines A hpass x)

end D5.S3.Geometry.Orthogonality.RationalHalfFidelityPlanarOptimality
