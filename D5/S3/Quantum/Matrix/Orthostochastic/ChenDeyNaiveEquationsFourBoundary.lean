/- GID: D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The complete real order-four naive orthostochastic boundary is orthostochastic. -/
import D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section
open Matrix Finset
open scoped RealInnerProductSpace
namespace D5.S3.Quantum.Matrix.Orthostochastic.ChenDeyNaiveEquationsFourBoundary
open D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive

private theorem completeRows {B A : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hA : ∀ i ≠ 0, ∀ j, (A i j)^2 = B i j)
    (hGram : ∀ i ≠ 0, ∀ k ≠ 0, ∑ j, A i j * A k j = if i = k then 1 else 0) :
    IsOrthostochastic B := by
  classical
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => WithLp.toLp 2 (A i)
  let S : Set (Fin 4) := {i | i ≠ 0}
  have hv : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i k
    have hi : (i : Fin 4) ≠ 0 := i.property
    have hk : (k : Fin 4) ≠ 0 := k.property
    simpa [PiLp.inner_apply, v, Set.domRestrict, RCLike.inner_apply, mul_comm,
      Subtype.ext_iff] using hGram i hi k hk
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let U : Matrix (Fin 4) (Fin 4) ℝ := fun i j => b i j
  have hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    simpa [U, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using b.inner_eq_ite i k
  have hs : ∀ i ≠ 0, ∀ j, (U i j)^2 = B i j := by
    intro i hi j
    have he := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w j) (hb i hi)
    simpa [U, v] using (he ▸ hA i hi j)
  refine ⟨U, hU, ?_⟩
  have hD := mem_doublyStochastic_iff_sum.mp hB
  have hCol : ∀ j, ∑ i, (U i j)^2 = 1 := by
    intro j
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j j)
      ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hU)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using he
  ext i j
  have he : B i j = (U i j)^2 := by
    by_cases hi : i = 0
    · subst i
      have h1 := hCol j
      have h2 := hD.2.2 j
      simp only [Fin.sum_univ_four] at h1 h2
      have h3 := hs 1 (by decide) j
      have h4 := hs 2 (by decide) j
      have h5 := hs 3 (by decide) j
      linarith
    · exact (hs i hi j).symm
  simpa [RHLinalg.normSqMatrix, Real.norm_eq_abs, sq_abs] using he


/-- A column with exactly three nonzero entries is sufficient for an orthostochastic
lift, using only its three local column-naive equations. The zero is placed first. -/
theorem supportThreeFirstColumn {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hz : B 0 0 = 0) (hp : ∀ i ≠ 0, 0 < B i 0)
    (hN : ∀ j, 0 < j → ColumnNaive B 0 j) :
    IsOrthostochastic B := by
  classical
  have hD := mem_doublyStochastic_iff_sum.mp hB
  let u : Fin 4 → ℝ := fun i => Real.sqrt (B i 0)
  have hu0 : u 0 = 0 := by simp [u, hz]
  have hup : ∀ i ≠ 0, 0 < u i := fun i hi => Real.sqrt_pos.2 (hp i hi)
  have huSq : ∀ i, u i ^ 2 = B i 0 := fun i => Real.sq_sqrt (hD.1 i 0)
  have hn : ∀ j : {j : Fin 4 // j ≠ 0}, ColumnNaive B 0 j := by
    intro j
    exact hN j (Fin.pos_iff_ne_zero.mpr j.property)
  choose ε hε hsum using hn
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if hj : j = 0 then u i else ε ⟨j,hj⟩ i * Real.sqrt (B i j)
  have hA0 : ∀ i, A i 0 = u i := by intro i; simp [A]
  have hAsq : ∀ i j, (A i j)^2 = B i j := by
    intro i j
    by_cases hj : j = 0
    · subst j
      rw [hA0, huSq]
    · have he := hε ⟨j,hj⟩ i
      rcases he with he | he <;> simp [A, hj, he, Real.sq_sqrt (hD.1 i j)]
  have hCol : ∀ j, ∑ k, u k * A k j = if j = 0 then 1 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [hA0, ite_true]
      simp_rw [← pow_two, huSq]
      exact hD.2.2 0
    · have he := hsum ⟨j,hj⟩
      simp only [hj, ite_false]
      convert he using 1
      apply sum_congr rfl
      intro k _
      simp only [A, u, dite_eq_right hj, Real.sqrt_mul (hD.1 k 0)]
      ring
  let G : Fin 4 → Fin 4 → ℝ := fun i k => ∑ j, A i j * A k j
  have hGsym : ∀ i k, G i k = G k i := by
    intro i k
    simp [G, mul_comm]
  have hGdiag : ∀ i, G i i = 1 := by
    intro i
    simp only [G]
    simp_rw [← pow_two, hAsq]
    exact hD.2.1 i
  have hKer : ∀ i, ∑ k, G i k * u k = u i := by
    intro i
    calc
      _ = ∑ j, A i j * (∑ k, u k * A k j) := by
        simp only [G, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro j _
        ring
      _ = u i := by simp [hCol, hA0]
  have e1 : G 1 2 * u 2 + G 1 3 * u 3 = 0 := by
    have h := hKer 1
    simp only [Fin.sum_univ_four, hu0, mul_zero, zero_add, hGdiag, one_mul] at h
    linarith
  have e2 : G 1 2 * u 1 + G 2 3 * u 3 = 0 := by
    have h := hKer 2
    simp only [Fin.sum_univ_four, hu0, mul_zero, zero_add, hGdiag, one_mul] at h
    rw [hGsym 2 1] at h
    linarith
  have e3 : G 1 3 * u 1 + G 2 3 * u 2 = 0 := by
    have h := hKer 3
    simp only [Fin.sum_univ_four, hu0, mul_zero, zero_add, hGdiag, one_mul] at h
    rw [hGsym 3 1, hGsym 3 2] at h
    linarith
  have f1 := congrArg (fun z : ℝ => z * u 1) e1
  have f2 := congrArg (fun z : ℝ => z * u 2) e2
  have f3 := congrArg (fun z : ℝ => z * u 3) e3
  have g12 : G 1 2 = 0 := by
    have h : G 1 2 * (u 1 * u 2) = 0 := by nlinarith [f1, f2, f3]
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (mul_pos (hup 1 (by decide)) (hup 2 (by decide))))
  have g13 : G 1 3 = 0 := by
    have h : G 1 3 * (u 1 * u 3) = 0 := by nlinarith [f1, f2, f3]
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (mul_pos (hup 1 (by decide)) (hup 3 (by decide))))
  have g23 : G 2 3 = 0 := by
    have h : G 2 3 * (u 2 * u 3) = 0 := by nlinarith [f1, f2, f3]
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (mul_pos (hup 2 (by decide)) (hup 3 (by decide))))
  have g21 := (hGsym 2 1).trans g12
  have g31 := (hGsym 3 1).trans g13
  have g32 := (hGsym 3 2).trans g23
  apply completeRows hB (fun i _ j => hAsq i j)
  intro i hi k hk
  change G i k = _
  fin_cases i <;> fin_cases k <;> simp_all



/-- A unit singleton first column, with its supported entry in row 1, lifts
from the local row-naive equation of rows 2 and 3. -/
theorem supportOneFirstColumn {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hunit : B 1 0 = 1) (hN : RowNaive B 2 3) :
    IsOrthostochastic B := by
  classical
  have hD := mem_doublyStochastic_iff_sum.mp hB
  have hrow : ∀ j, B 1 j = if j = 0 then 1 else 0 := by
    intro j
    have hs := hD.2.1 1
    simp only [Fin.sum_univ_four, hunit] at hs
    have h1 : B 1 1 = 0 := by linarith [hD.1 1 1, hD.1 1 2, hD.1 1 3]
    have h2 : B 1 2 = 0 := by linarith [hD.1 1 1, hD.1 1 2, hD.1 1 3]
    have h3 : B 1 3 = 0 := by linarith [hD.1 1 1, hD.1 1 2, hD.1 1 3]
    fin_cases j <;> simp [hunit, h1, h2, h3]
  have hz2 : B 2 0 = 0 := by
    have hs := hD.2.2 0
    simp only [Fin.sum_univ_four, hunit] at hs
    linarith [hD.1 0 0, hD.1 2 0, hD.1 3 0]
  have hz3 : B 3 0 = 0 := by
    have hs := hD.2.2 0
    simp only [Fin.sum_univ_four, hunit] at hs
    linarith [hD.1 0 0, hD.1 2 0, hD.1 3 0]
  obtain ⟨ε, he, hs⟩ := hN
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if i = 1 then (if j = 0 then 1 else 0)
    else if i = 2 then Real.sqrt (B 2 j) else ε j * Real.sqrt (B 3 j)
  have hA1 : ∀ j, A 1 j = if j = 0 then 1 else 0 := by intro j; simp [A]
  have hA2 : ∀ j, A 2 j = Real.sqrt (B 2 j) := by intro j; simp [A]
  have hA3 : ∀ j, A 3 j = ε j * Real.sqrt (B 3 j) := by intro j; simp [A]
  have hAsq : ∀ i ≠ 0, ∀ j, (A i j)^2 = B i j := by
    intro i hi j
    fin_cases i
    · exact (hi rfl).elim
    · change (A 1 j)^2 = B 1 j
      rw [hA1, hrow]; split <;> norm_num
    · change (A 2 j)^2 = B 2 j
      rw [hA2, Real.sq_sqrt (hD.1 2 j)]
    · change (A 3 j)^2 = B 3 j
      rw [hA3]; rcases he j with he' | he' <;>
        simp [he', Real.sq_sqrt (hD.1 3 j)]
  let G : Fin 4 → Fin 4 → ℝ := fun i k => ∑ j, A i j * A k j
  have hgSym : ∀ i k, G i k = G k i := by intro i k; simp [G, mul_comm]
  have hgDiag : ∀ i ≠ 0, G i i = 1 := by
    intro i hi
    simp only [G]
    simp_rw [← pow_two, hAsq i hi]
    exact hD.2.1 i
  have g12 : G 1 2 = 0 := by simp [G, hA1, hA2, hz2]
  have g13 : G 1 3 = 0 := by simp [G, hA1, hA3, hz3]
  have g23 : G 2 3 = 0 := by
    calc
      _ = ∑ j, ε j * Real.sqrt (B 2 j * B 3 j) := by
        apply sum_congr rfl
        intro j _
        rw [hA2, hA3, Real.sqrt_mul (hD.1 2 j)]
        ring
      _ = 0 := hs
  have g21 := (hgSym 2 1).trans g12
  have g31 := (hgSym 3 1).trans g13
  have g32 := (hgSym 3 2).trans g23
  apply completeRows hB hAsq
  intro i hi k hk
  change G i k = _
  fin_cases i <;> fin_cases k <;> simp_all


/-- A first column supported only on rows 0 and 1 also yields a real lift.
The local column equations determine their proportional compression, and only
the row-naive equation of the two unsupported rows is used for completion. -/
theorem supportTwoFirstColumn {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hz2 : B 2 0 = 0) (hz3 : B 3 0 = 0)
    (hN : ∀ j, 0 < j → ColumnNaive B 0 j)
    (hR : RowNaive B 2 3) :
    IsOrthostochastic B := by
  classical
  have hD := mem_doublyStochastic_iff_sum.mp hB
  have hunit : B 0 0 + B 1 0 = 1 := by
    have h := hD.2.2 0
    simpa [Fin.sum_univ_four, hz2, hz3] using h
  have hprod : ∀ j ≠ 0, B 0 0 * B 0 j = B 1 0 * B 1 j := by
    intro j hj
    obtain ⟨ε, he, hs⟩ := hN j (Fin.pos_iff_ne_zero.mpr hj)
    have h := hs
    simp only [Fin.sum_univ_four, hz2, hz3, zero_mul, Real.sqrt_zero, mul_zero,
      add_zero] at h
    have h0 := he 0
    have h1 := he 1
    have sq0 := Real.sq_sqrt (mul_nonneg (hD.1 0 0) (hD.1 0 j))
    have sq1 := Real.sq_sqrt (mul_nonneg (hD.1 1 0) (hD.1 1 j))
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rw [h0,h1] at h <;>
      have hs' := congrArg (fun x : ℝ => x^2) h <;>
      nlinarith [Real.sqrt_nonneg (B 0 0 * B 0 j), Real.sqrt_nonneg (B 1 0 * B 1 j)]
  have hB0 : ∀ j ≠ 0, B 0 j = B 1 0 * (B 0 j + B 1 j) := by
    intro j hj
    calc
      _ = (B 0 0 + B 1 0) * B 0 j := by rw [hunit, one_mul]
      _ = _ := by nlinarith [hprod j hj]
  have hB1 : ∀ j ≠ 0, B 1 j = B 0 0 * (B 0 j + B 1 j) := by
    intro j hj
    calc
      _ = (B 0 0 + B 1 0) * B 1 j := by rw [hunit, one_mul]
      _ = _ := by nlinarith [hprod j hj]
  let C : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if i = 0 then (if j = 0 then 0 else B 0 j + B 1 j)
    else if i = 1 then (if j = 0 then 1 else 0) else B i j
  have hC0 : ∀ j, C 0 j = if j = 0 then 0 else B 0 j + B 1 j := by
    intro j; simp [C]
  have hC1 : ∀ j, C 1 j = if j = 0 then 1 else 0 := by intro j; simp [C]
  have hC2 : ∀ j, C 2 j = B 2 j := by intro j; simp [C]
  have hC3 : ∀ j, C 3 j = B 3 j := by intro j; simp [C]
  have hC : C ∈ doublyStochastic ℝ (Fin 4) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [C]
      split_ifs
      · norm_num
      · exact add_nonneg (hD.1 0 j) (hD.1 1 j)
      · norm_num
      · norm_num
      · exact hD.1 i j
    · intro i
      fin_cases i
      · change (∑ j, C 0 j) = 1
        have h0 := hD.2.1 0
        have h1 := hD.2.1 1
        simp only [Fin.sum_univ_four] at h0 h1 ⊢
        simp [hC0]
        linarith
      · change (∑ j, C 1 j) = 1
        simp [hC1]
      · change (∑ j, C 2 j) = 1
        simpa [hC2] using hD.2.1 2
      · change (∑ j, C 3 j) = 1
        simpa [hC3] using hD.2.1 3
    · intro j
      simp only [Fin.sum_univ_four, hC0, hC1, hC2, hC3]
      by_cases hj : j = 0
      · subst j
        simp [hz2, hz3]
      · simp [hj]
        have h := hD.2.2 j
        simpa [Fin.sum_univ_four] using h
  have hCR : RowNaive C 2 3 := by
    simpa [RowNaive, hC2, hC3] using hR
  obtain ⟨U,hU,hCU⟩ := supportOneFirstColumn hC (by simp [hC1]) hCR
  have hUsq : ∀ i j, (U i j)^2 = C i j := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hCU
    simpa [RHLinalg.normSqMatrix, Real.norm_eq_abs, sq_abs] using h.symm
  let a := Real.sqrt (B 0 0)
  let b := Real.sqrt (B 1 0)
  have ha : a^2 = B 0 0 := Real.sq_sqrt (hD.1 0 0)
  have hb : b^2 = B 1 0 := Real.sq_sqrt (hD.1 1 0)
  have hab : a^2 + b^2 = 1 := by rw [ha,hb,hunit]
  let L : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if i = 0 then (if j = 0 then b else if j = 1 then a else 0)
    else if i = 1 then (if j = 0 then -a else if j = 1 then b else 0)
    else if i = j then 1 else 0
  have hL : L ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [L] <;> nlinarith
  let O := L * U
  have hO : O ∈ Matrix.orthogonalGroup (Fin 4) ℝ := mul_mem hL hU
  have hO0 : ∀ j, O 0 j = b * U 0 j + a * U 1 j := by
    intro j
    rw [show O = L*U from rfl, Matrix.mul_apply]
    simp [L, Fin.sum_univ_four]
  have hO1 : ∀ j, O 1 j = -a * U 0 j + b * U 1 j := by
    intro j
    rw [show O = L*U from rfl, Matrix.mul_apply]
    simp [L, Fin.sum_univ_four]
  have hO2 : ∀ j, O 2 j = U 2 j := by
    intro j
    rw [show O = L*U from rfl, Matrix.mul_apply]
    simp [L]
  have hO3 : ∀ j, O 3 j = U 3 j := by
    intro j
    rw [show O = L*U from rfl, Matrix.mul_apply]
    simp [L]
  have hUz0 : U 0 0 = 0 := by
    have h := hUsq 0 0
    rw [hC0] at h
    simp at h
    exact h
  have hUz1 : ∀ j ≠ 0, U 1 j = 0 := by
    intro j hj
    have h := hUsq 1 j
    rw [hC1] at h
    simp [hj] at h
    exact h
  have hOsq0 : ∀ j, (O 0 j)^2 = B 0 j := by
    intro j
    rw [hO0]
    by_cases hj : j = 0
    · subst j
      rw [hUz0, mul_zero, zero_add, mul_pow, ha, hUsq, hC1]
      norm_num
    · rw [hUz1 j hj, mul_zero, add_zero, mul_pow, hb, hUsq, hC0]
      simpa [hj] using (hB0 j hj).symm
  have hOsq1 : ∀ j, (O 1 j)^2 = B 1 j := by
    intro j
    rw [hO1]
    by_cases hj : j = 0
    · subst j
      rw [hUz0, mul_zero, zero_add, mul_pow, hb, hUsq, hC1]
      norm_num
    · rw [hUz1 j hj, mul_zero, add_zero, mul_pow, neg_sq, ha, hUsq, hC0]
      simpa [hj] using (hB1 j hj).symm
  refine ⟨O,hO,?_⟩
  ext i j
  have he : (O i j)^2 = B i j := by
    fin_cases i
    · exact hOsq0 j
    · exact hOsq1 j
    · change (O 2 j)^2 = B 2 j; rw [hO2, hUsq, hC2]
    · change (O 3 j)^2 = B 3 j; rw [hO3, hUsq, hC3]
  simpa [RHLinalg.normSqMatrix, Real.norm_eq_abs, sq_abs] using he.symm


private def permute (B : Matrix (Fin 4) (Fin 4) ℝ)
    (σ τ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => B (σ i) (τ j)

private theorem permuteDS {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (σ τ : Equiv.Perm (Fin 4)) :
    permute B σ τ ∈ doublyStochastic ℝ (Fin 4) := by
  have h := mem_doublyStochastic_iff_sum.mp hB
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => h.1 _ _,fun i => ?_,fun j => ?_⟩
  · change (∑ j, B (σ i) (τ j)) = 1
    rw [Equiv.sum_comp τ (B (σ i))]
    exact h.2.1 (σ i)
  · change (∑ i, B (σ i) (τ j)) = 1
    rw [Equiv.sum_comp σ (fun i => B i (τ j))]
    exact h.2.2 (τ j)

private theorem naiveDistinct {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : SatisfiesNaive B) {i j : Fin 4} (hij : i ≠ j) :
    ColumnNaive B i j ∧ RowNaive B i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hN i j h
  · obtain ⟨hc,hr⟩ := hN j i h
    exact ⟨by simpa [ColumnNaive,mul_comm] using hc,
      by simpa [RowNaive,mul_comm] using hr⟩

private theorem permuteNaive {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : SatisfiesNaive B) (σ τ : Equiv.Perm (Fin 4)) :
    SatisfiesNaive (permute B σ τ) := by
  intro i j hij
  have hneq := ne_of_lt hij
  obtain ⟨ε,hε,hs⟩ := (naiveDistinct hN (τ.injective.ne hneq)).1
  obtain ⟨δ,hδ,ht⟩ := (naiveDistinct hN (σ.injective.ne hneq)).2
  constructor
  · refine ⟨fun k => ε (σ k),fun k => hε _,?_⟩
    change (∑ k, ε (σ k) * Real.sqrt (B (σ k) (τ i) * B (σ k) (τ j))) = 0
    rw [Equiv.sum_comp σ (fun k => ε k * Real.sqrt (B k (τ i) * B k (τ j)))]
    exact hs
  · refine ⟨fun k => δ (τ k),fun k => hδ _,?_⟩
    change (∑ k, δ (τ k) * Real.sqrt (B (σ i) (τ k) * B (σ j) (τ k))) = 0
    rw [Equiv.sum_comp τ (fun k => δ k * Real.sqrt (B (σ i) k * B (σ j) k))]
    exact ht

private theorem unpermuteLift {B : Matrix (Fin 4) (Fin 4) ℝ}
    {σ τ : Equiv.Perm (Fin 4)} (h : IsOrthostochastic (permute B σ τ)) :
    IsOrthostochastic B := by
  obtain ⟨U,hU,hBU⟩ := h
  let V := permute U σ.symm τ.symm
  have hV : V ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, V, permute]
    rw [τ.symm.sum_comp (fun j => U (σ.symm i) j * U (σ.symm k) j)]
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (σ.symm i) (σ.symm k))
      ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp hU)
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using he
  refine ⟨V,hV,?_⟩
  ext i j
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M (σ.symm i) (τ.symm j)) hBU
  simpa [V,permute,RHLinalg.normSqMatrix] using he

private theorem supportOrder (s : Finset (Fin 4)) (hn : s ≠ ∅) (hf : s ≠ univ) :
    ∃ σ : Equiv.Perm (Fin 4), (∀ i, σ i ∈ s ↔ i = 1) ∨
      (∀ i, σ i ∈ s ↔ i = 0 ∨ i = 1) ∨ (∀ i, σ i ∈ s ↔ i ≠ 0) := by
  revert s
  decide +kernel

/-- Every real nonnegative four-by-four doubly stochastic matrix satisfying
the actual twelve naive equations and having any zero entry is orthostochastic. -/
theorem boundary {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hN : SatisfiesNaive B)
    (hz : ∃ i j, B i j = 0) : IsOrthostochastic B := by
  classical
  obtain ⟨i,j,hij⟩ := hz
  have hD := mem_doublyStochastic_iff_sum.mp hB
  let s : Finset (Fin 4) := univ.filter (fun k => 0 < B k j)
  have hs : ∀ k, k ∈ s ↔ 0 < B k j := by intro k; simp [s]
  have hne : s ≠ ∅ := by
    intro he
    have h0 : ∀ k, B k j = 0 := by
      intro k
      apply le_antisymm _ (hD.1 k j)
      apply not_lt.mp
      intro hp
      have hm := (hs k).2 hp
      simp [he] at hm
    have h := hD.2.2 j
    simp [h0] at h
  have hfull : s ≠ univ := by
    intro he
    have hm : i ∈ s := by simp [he]
    simpa [hij] using (hs i).1 hm
  obtain ⟨σ,hσ⟩ := supportOrder s hne hfull
  let τ := Equiv.swap 0 j
  let C := permute B σ τ
  have hC : C ∈ doublyStochastic ℝ (Fin 4) := permuteDS hB σ τ
  have hCN : SatisfiesNaive C := permuteNaive hN σ τ
  have hCD := mem_doublyStochastic_iff_sum.mp hC
  have hp : ∀ k, 0 < C k 0 ↔ σ k ∈ s := by
    intro k
    simp [C,permute,τ,hs]
  have hc0 : ∀ k, σ k ∉ s → C k 0 = 0 := by
    intro k hk
    exact le_antisymm (not_lt.mp (fun h => hk ((hp k).1 h))) (hCD.1 k 0)
  apply unpermuteLift (σ:=σ) (τ:=τ)
  change IsOrthostochastic C
  rcases hσ with h1 | h2 | h3
  · have hz0 := hc0 0 (by simp [h1])
    have hz2 := hc0 2 (by simp [h1])
    have hz3 := hc0 3 (by simp [h1])
    have hunit : C 1 0 = 1 := by
      have h := hCD.2.2 0
      simpa [Fin.sum_univ_four,hz0,hz2,hz3] using h
    exact supportOneFirstColumn hC hunit (hCN 2 3 (by decide)).2
  · have hz2 := hc0 2 (by simp [h2])
    have hz3 := hc0 3 (by simp [h2])
    exact supportTwoFirstColumn hC hz2 hz3 (fun k hk => (hCN 0 k hk).1)
      (hCN 2 3 (by decide)).2
  · have hz0 := hc0 0 (by simp [h3])
    exact supportThreeFirstColumn hC hz0 (fun k hk => (hp k).2 ((h3 k).2 hk))
      (fun k hk => (hCN 0 k hk).1)


end D5.S3.Quantum.Matrix.Orthostochastic.ChenDeyNaiveEquationsFourBoundary
