/- GID: D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveCharpoly
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveCharpoly
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A unit eigenvector at five determines the real flat Gram characteristic polynomial. -/

import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Polynomial
open scoped BigOperators Classical
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram (ordered_gram_anchored_blocks)

namespace D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly

/-- Equal range Grams have the same domain characteristic polynomial up to their
difference in dimensions, including when the common range is larger than both domains. -/
private theorem charpoly_of_equal_range_grams {m n ρ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ m ℝ) (G : Matrix ρ n ℝ) (h : G * Gᵀ = A * Aᵀ)
    (hcard : Fintype.card m ≤ Fintype.card n) :
    (Gᵀ * G).charpoly = X ^ (Fintype.card n - Fintype.card m) * (Aᵀ * A).charpoly := by
  apply (isRegular_X_pow (Fintype.card ρ)).left.eq_iff.mp
  calc
    X ^ Fintype.card ρ * (Gᵀ * G).charpoly =
        X ^ Fintype.card n * (G * Gᵀ).charpoly :=
      (Matrix.charpoly_mul_comm' G Gᵀ).symm
    _ = X ^ (Fintype.card n - Fintype.card m) *
        (X ^ Fintype.card m * (A * Aᵀ).charpoly) := by
      rw [h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hcard]
    _ = X ^ Fintype.card ρ *
        (X ^ (Fintype.card n - Fintype.card m) * (Aᵀ * A).charpoly) := by
      rw [Matrix.charpoly_mul_comm' A Aᵀ]
      ring

/-- A signed wedge spectrum with multiplicities 4, 3, 3 gives this shifted
characteristic polynomial. The zero-parameter case follows by coalescing the roots. -/
private theorem product_shifted_signed_values (value : Fin 10 → ℝ) (q : ℝ) (hq : 0 < q)
    (hval : ∀ i, value i = 0 ∨ value i = q ∨ value i = -q)
    (hp : (Finset.univ.filter (fun i => value i = q)).card = 3)
    (hn : (Finset.univ.filter (fun i => value i = -q)).card = 3) :
    (∏ i, (X - C (2 - value i))) =
      (X - C 2) ^ 4 * (X - C (2 - q)) ^ 3 * (X - C (2 + q)) ^ 3 := by
  classical
  have hn0 : -q ≠ 0 := neg_ne_zero.mpr hq.ne'
  have hsign : q ≠ -q := by linarith
  let roots : Finset ℝ := {0, q, -q}
  have himage : ∀ i ∈ (Finset.univ : Finset (Fin 10)), value i ∈ roots := by
    intro i _
    simpa [roots] using hval i
  have h0 : (0 : ℝ) ∉ ({q, -q} : Finset ℝ) := by
    simp [Ne.symm hq.ne', Ne.symm hn0]
  have hpm : q ∉ ({-q} : Finset ℝ) := by simp [hsign]
  have hc : (Finset.univ.filter (fun i => value i = 0)).card = 4 := by
    have hcount := Finset.sum_fiberwise_of_maps_to' himage (fun _ : ℝ => (1 : ℕ))
    simp only [roots, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, Finset.sum_insert h0, Finset.sum_insert hpm, Finset.sum_singleton,
      hp, hn] at hcount
    omega
  rw [← Finset.prod_fiberwise_of_maps_to' himage (fun x : ℝ => X - C (2 - x))]
  simp only [Finset.prod_const, hc, hp, hn, roots, sub_zero, sub_neg_eq_add,
    Finset.prod_insert h0, Finset.prod_insert hpm, Finset.prod_singleton]
  ring

private theorem shifted_wedge_charpoly
    (Q : Matrix (Fin 10) (Fin 10) ℝ) (hHerm : Q.IsHermitian) (q : ℝ) (hq0 : 0 ≤ q)
    (hvalues : ∀ i, hHerm.eigenvalues i = 0 ∨ hHerm.eigenvalues i = q ∨ hHerm.eigenvalues i = -q)
    (hcounts : 0 < q →
      (Finset.univ.filter (fun i => hHerm.eigenvalues i = q)).card = 3 ∧
      (Finset.univ.filter (fun i => hHerm.eigenvalues i = -q)).card = 3) :
    (((2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)) - Q).charpoly =
      (X - C 2)^4 * (X - C (2-q))^3 * (X - C (2+q))^3 := by
  let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Q
  change S.charpoly = _
  let U := hHerm.eigenvectorUnitary
  let vals := hHerm.eigenvalues
  let f := Unitary.conjStarAlgAut ℝ (Matrix (Fin 10) (Fin 10) ℝ) (star U)
  have hdQ : f Q = diagonal vals := by
    simpa [f, U, vals] using hHerm.conjStarAlgAut_star_eigenvectorUnitary
  have hdS : f S = diagonal (fun i => 2 - vals i) := by
    rw [show S = (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Q by rfl,
      map_sub, map_smul, map_one, hdQ, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_sub]
    have hs : (2 : ℝ) • (fun _ : Fin 10 => (1 : ℝ)) = fun _ => 2 := by
      funext i
      simp
    rw [hs]
  have hChar : (f S).charpoly = S.charpoly := by
    change (Unitary.conjStarAlgAut ℝ _ (star U) S).charpoly = _
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp
  rw [← hChar, hdS, Matrix.charpoly_diagonal]
  by_cases hz : q = 0
  · have hzero (i) : vals i = 0 := by simpa [vals, hz] using hvalues i
    simp [hzero, hz]
    ring
  · have hq : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hz)
    obtain ⟨hthree, hminus⟩ := hcounts hq
    exact product_shifted_signed_values vals q hq hvalues hthree hminus

variable {ρ : Type*} [Fintype ρ]

-- Use the polynomial semiring instance projected by Matrix.charpoly.
local notation "RealCharpoly" => @Polynomial ℝ (Real.commRing.toCommSemiring.toSemiring)

private theorem anchor_scalar_charpoly :
    (((5 : ℝ) • (1 : Matrix Unit Unit ℝ))).charpoly = X - C 5 := by
  rw [show ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) = Matrix.diagonal (fun _ : Unit => (5 : ℝ)) by
    ext i j
    cases i
    cases j
    simp, Matrix.charpoly_diagonal]
  simp

private theorem anchor_small_card : Fintype.card (Unit ⊕ Fin 10) = 11 := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]

private theorem anchor_large_card : Fintype.card (Fin 5 × Fin 5) = 25 := by
  rw [Fintype.card_prod, Fintype.card_fin]

private theorem anchor_size : Fintype.card (Unit ⊕ Fin 10) ≤ Fintype.card (Fin 5 × Fin 5) := by
  rw [anchor_small_card, anchor_large_card]
  decide

private theorem anchor_difference :
    Fintype.card (Fin 5 × Fin 5) - Fintype.card (Unit ⊕ Fin 10) = 14 := by
  rw [anchor_small_card, anchor_large_card]

private theorem concrete_equal_range
    (A : Matrix ρ (Unit ⊕ Fin 10) ℝ) (G : Matrix ρ (Fin 5 × Fin 5) ℝ)
    (hRange : G * Gᵀ = A * Aᵀ) :
    (Gᵀ * G).charpoly = X^14 * (Aᵀ * A).charpoly := by
  have hEq := charpoly_of_equal_range_grams A G hRange anchor_size
  rw [hEq, anchor_difference]

private theorem concrete_block
    (A : Matrix ρ (Unit ⊕ Fin 10) ℝ) (S : Matrix (Fin 10) (Fin 10) ℝ)
    (hAtA : Aᵀ * A = fromBlocks ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0 S) :
    (Aᵀ * A).charpoly = (X - C 5) * S.charpoly := by
  have hC := congrArg (fun M : Matrix (Unit ⊕ Fin 10) (Unit ⊕ Fin 10) ℝ => M.charpoly) hAtA
  have hT := Matrix.charpoly_fromBlocks_zero₁₂ ((5 : ℝ) • (1 : Matrix Unit Unit ℝ))
    (0 : Matrix (Fin 10) Unit ℝ) S
  exact hC.trans (hT.trans (congrArg (· * S.charpoly) anchor_scalar_charpoly))

private theorem compose_charpoly (P Q S : RealCharpoly)
    (hP : P = X^14 * Q) (hQ : Q = (X - C 5) * S) :
    P = X^14 * (X - C 5) * S := by
  rw [hP, hQ, mul_assoc]

private theorem rectangular_gram_charpoly
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (S : Matrix (Fin 10) (Fin 10) ℝ)
    (A : Matrix ρ (Unit ⊕ Fin 10) ℝ)
    (hAA : G * Gᵀ = A * Aᵀ)
    (hAtA : Aᵀ * A = fromBlocks ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0 S) :
    (Gᵀ * G).charpoly = X^14 * (X - C 5) * S.charpoly := by
  exact compose_charpoly (Gᵀ * G).charpoly (Aᵀ * A).charpoly S.charpoly
    (concrete_equal_range A G hAA) (concrete_block A S hAtA)

private theorem finish_anchored_charpoly (P Q : RealCharpoly) (q : ℝ)
    (hGram : P = X^14 * (X - C 5) * Q)
    (hShift : Q = (X - C 2)^4 * (X - C (2-q))^3 * (X - C (2+q))^3) :
    P = X^14 * (X - C 5) * (X - C 2)^4 * (X - C (2-q))^3 * (X - C (2+q))^3 := by
  rw [hGram, hShift]
  simp only [mul_assoc]

/-- An eigenvalue-five anchor fixes the full characteristic polynomial of the
raw five-by-five flat-product Gram, in terms of a parameter in the interval [0,2]. -/
theorem ordered_gram_anchored_charpoly
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (v : Fin 5 × Fin 5 → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2 ∧ (Gᵀ * G).charpoly =
      X^14 * (X - C 5) * (X - C 2)^4 * (X - C (2-q))^3 * (X - C (2+q))^3 := by
  obtain ⟨q, Q, hQ, hq0, hq2, hvalues, hcounts, _, A, hAA, hAtA⟩ :=
    ordered_gram_anchored_blocks G v hv heigen h
  let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Q
  have hGram := rectangular_gram_charpoly G S A hAA.symm hAtA
  have hShift := shifted_wedge_charpoly Q hQ q hq0 hvalues hcounts
  exact ⟨q, hq0, hq2, finish_anchored_charpoly (Gᵀ * G).charpoly S.charpoly q hGram hShift⟩

#print axioms ordered_gram_anchored_charpoly

end D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly
