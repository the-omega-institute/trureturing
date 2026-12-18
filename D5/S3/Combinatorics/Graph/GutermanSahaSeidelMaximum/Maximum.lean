/- GID: D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/Maximum
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The sharp p-Seidel energy bound and both exact equality characterizations. -/
/- proof_shape: content
   escape_witness: Sharp moment comparison and equality in the signed eigenvector rows.
   admission_basis: open-problem-resolution (#45576; Proved). -/
import D5.S3.Combinatorics.Graph.GutermanSahaSeidelMaximum.PowerMoments
import D5.S3.Combinatorics.Graph.KyFanGap.MandalMehatariDasSeidelMinimum
import D5.S3.Weil.ZetaLinear.HermitianPosPart

/-! # The sharp maximum of the real p-Seidel energy -/

namespace D5.S3.Combinatorics.Graph.GutermanSahaSeidelMaximum
open Matrix Finset
open scoped MatrixOrder
open D5.S3.Combinatorics.Graph.KyFanGap.MandalMehatariDasSeidelMinimum.MandalMehatariDasSeidel (seidel)
private theorem abs_psd_entry {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (i j : ι) :
    |A i j| ≤ Real.sqrt (A i i) * Real.sqrt (A j j) := by
  classical
  letI := Fintype.ofFinite ι
  let B := CFC.sqrt A
  have hB : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hBA : B * Bᵀ = A := by
    rw [hB.isSymm.eq, ← pow_two]
    exact CFC.sq_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA)
  have hentry (i j : ι) : A i j = ∑ k, B i k * B j k := by
    rw [← hBA, Matrix.mul_apply]
    rfl
  rw [hentry i j, hentry i i, hentry j j]
  simp_rw [← sq]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

private theorem abs_sub_le_of_abs_le {a b z : ℝ} (hz : 0 ≤ z)
    (ha : |a| ≤ z) (hb : |b| ≤ z) : |a-b| ≤ z - z⁻¹*a*b := by
  rcases hz.eq_or_lt with rfl | hz
  · have ha0 := abs_eq_zero.mp (le_antisymm ha (abs_nonneg a))
    have hb0 := abs_eq_zero.mp (le_antisymm hb (abs_nonneg b))
    simp [ha0, hb0]
  · rw [abs_le] at ha hb ⊢
    have h₁ := mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ z+b by linarith [hb.1])
    have h₂ := mul_nonneg (show 0 ≤ z+a by linarith [ha.1]) (sub_nonneg.mpr hb.2)
    have hz' : z * (z⁻¹*a*b) = a*b := by field_simp
    constructor
    · apply le_of_mul_le_mul_left _ hz
      simp only [mul_neg, mul_sub, hz']
      nlinarith
    · apply le_of_mul_le_mul_left _ hz
      simp only [mul_sub, hz']
      nlinarith

/-- The real hollow-matrix case of Einollahzadeh’s entrywise trace-norm bound. -/
private theorem entrywise_sum_abs_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hollow : ∀ i, A i i = 0) :
    2 * (∑ i, ∑ j, |A i j|) ≤ (Fintype.card ι : ℝ) * ∑ i, |hA.eigenvalues i| := by
  let P := RHLinalg.hermPosPart hA
  let N := RHLinalg.hermNegPart hA
  have hP : P.PosSemidef := RHLinalg.hermPosPart_posSemidef hA
  have hN : N.PosSemidef := RHLinalg.hermNegPart_posSemidef hA
  have hentry (i j : ι) : A i j = P i j - N i j :=
    congrArg (fun B : Matrix ι ι ℝ => B i j) (RHLinalg.hermPosPart_sub_hermNegPart hA).symm
  have hdiag (i : ι) : N i i = P i i := by linarith [hentry i i, hollow i]
  let c (i : ι) := Real.sqrt (P i i)
  let w (i : ι) := (c i)⁻¹
  have hcs (i j : ι) : |A i j| ≤ c i*c j - w i*(P i j*N i j*w j) := by
    rw [hentry i j]
    have hbound := abs_sub_le_of_abs_le (z := c i*c j) (by dsimp [c]; positivity)
      (abs_psd_entry hP i j) (by simpa only [hdiag] using abs_psd_entry hN i j)
    simpa only [_root_.mul_inv_rev, w, mul_assoc, mul_left_comm, mul_comm] using hbound
  have hschur : 0 ≤ ∑ i, ∑ j, w i*(P i j*N i j*w j) := by
    have h := (hP.hadamard hN).dotProduct_mulVec_nonneg w
    simpa only [dotProduct, mulVec, star_trivial, hadamard_apply, mul_sum] using h
  have habs : (∑ i, ∑ j, |A i j|) ≤ (∑ i, c i)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, (c i*c j - w i*(P i j*N i j*w j)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hcs i j
      _ = (∑ i, c i)^2 - ∑ i, ∑ j, w i*(P i j*N i j*w j) := by
        simp_rw [sum_sub_distrib, ← mul_sum]
        rw [← sum_mul, pow_two]
      _ ≤ _ := sub_le_self _ hschur
  have hcs' : (∑ i, c i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, P i i := by
    simpa [c, Real.sq_sqrt (hP.diag_nonneg)] using
      (sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) c)
  have htrace : ∑ i, |hA.eigenvalues i| = 2 * ∑ i, P i i := by
    calc
      _ = (∑ i, (hA.eigenvalues i)⁺) + ∑ i, (hA.eigenvalues i)⁻ := by
        simp_rw [← sum_add_distrib, posPart_add_negPart]
      _ = _ := by
        rw [← RHLinalg.rtrace_hermPosPart hA, ← RHLinalg.rtrace_hermNegPart hA]
        change RCLike.re P.trace + RCLike.re N.trace = _
        simp [trace, Matrix.diag, hdiag, two_mul]
  rw [htrace, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (habs.trans hcs') (by norm_num)

/-- The p-energy of the existing Seidel matrix, with algebraic multiplicities. -/
noncomputable def pEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) : ℝ :=
  ((seidel G).charpoly.roots.map (fun x => |x| ^ p)).sum

/-- Diagonal sign switching of the hollow all-ones matrix, up to global sign. -/
def IsSignedSwitch {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (ε : ℝ) (d : Fin n → ℝ), (ε = 1 ∨ ε = -1) ∧ (∀ i, d i = 1 ∨ d i = -1) ∧
    seidel G = ε • (diagonal d * (Matrix.of (fun _ _ => (1 : ℝ)) - 1) * diagonal d)

/-- A Boolean partition specifies either a complete bipartite graph or two disjoint cliques.
Either part may be empty. -/
def IsTwoPart {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∃ c : Fin n → Bool, ∀ i j, G.Adj i j ↔ c i ≠ c j) ∨
    (∃ c : Fin n → Bool, ∀ i j, G.Adj i j ↔ i ≠ j ∧ c i = c j)

open Classical in
private theorem seidel_entry {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    seidel G i j = if i = j then 0 else if G.Adj i j then -1 else 1 := by
  classical
  by_cases hij : i = j
  · subst j
    simp [seidel, SimpleGraph.adjMatrix_apply]
  · by_cases h : G.Adj i j <;> norm_num [seidel, SimpleGraph.adjMatrix_apply, hij, h]

private theorem seidel_hermitian {n : ℕ} (G : SimpleGraph (Fin n)) : (seidel G).IsHermitian := by
  classical
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext i j
  simp only [transpose_apply, seidel_entry, eq_comm (a := j) (b := i), G.adj_comm j i]

private theorem abs_seidel_entry {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    |seidel G i j| = if i = j then 0 else 1 := by
  classical
  rw [seidel_entry]
  split_ifs <;> norm_num

private theorem row_abs_sum {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (∑ j, |seidel G i j|) = (n : ℝ) - 1 := by
  classical
  have hentry (j : Fin n) : |seidel G i j| = 1 - (if i = j then 1 else 0) := by
    rw [abs_seidel_entry]
    split_ifs <;> norm_num
  simp [hentry, sum_sub_distrib]

private theorem second_moment {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ k, |(seidel_hermitian G).eigenvalues k| ^ 2) = (n : ℝ)*((n : ℝ) - 1) := by
  rw [show (∑ k, |(seidel_hermitian G).eigenvalues k| ^ 2) =
    ∑ k, ((seidel_hermitian G).eigenvalues k) ^ 2 by simp only [sq_abs],
    ← RHLinalg.frobSq_hermitian_eq_sum_sq_eigenvalues]
  change ((seidel G)ᴴ * seidel G).trace = _
  simp only [(seidel_hermitian G).eq, trace, Matrix.diag, Matrix.mul_apply]
  have hsym (i j : Fin n) : seidel G j i = seidel G i j := (seidel_hermitian G).isSymm.apply i j
  have hsq (i j : Fin n) : seidel G i j * seidel G j i = |seidel G i j| := by
    classical
    rw [abs_seidel_entry, hsym i j, seidel_entry]
    split_ifs <;> norm_num
  simp_rw [hsq, row_abs_sum]
  simp
  ring

private theorem first_moment {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    2*((n : ℝ) - 1) ≤ ∑ k, |(seidel_hermitian G).eigenvalues k| := by
  have h := entrywise_sum_abs_le_eigenvalues (seidel_hermitian G)
    (fun i => by classical simp [seidel_entry])
  simp only [row_abs_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast (show 0 < n by omega))
  linear_combination h

private theorem eigenvector {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧
      ∀ i, (∑ j, seidel G i j * v j) = (seidel_hermitian G).eigenvalues k * v i := by
  let h := seidel_hermitian G
  refine ⟨(h.eigenvectorBasis k).ofLp, ?_, ?_⟩
  · exact fun hz => (h.eigenvectorBasis.toBasis.ne_zero k) (by simpa using hz)
  · intro i
    exact congrFun (h.mulVec_eigenvectorBasis k) i

private theorem max_coordinate {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ i, 0 < |v i| ∧ ∀ j, |v j| ≤ |v i| := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact ⟨j, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' hn (fun j => |v j|)
  have hle j : |v j| ≤ |v i| := hi ▸ le_sup' (fun j => |v j|) (mem_univ j)
  refine ⟨i, (abs_nonneg _).lt_of_ne' (fun hz => hv (funext fun j => ?_)), hle⟩
  exact abs_eq_zero.mp (le_antisymm ((hle j).trans_eq hz) (abs_nonneg _))

private theorem row_bound {n : ℕ} (G : SimpleGraph (Fin n))
    {v : Fin n → ℝ} {eigenvalue : ℝ} {i : Fin n} (hi : ∀ j, |v j| ≤ |v i|)
    (hev : (∑ j, seidel G i j * v j) = eigenvalue * v i) :
    |eigenvalue| * |v i| ≤ ∑ j, |seidel G i j| * |v j| ∧
      (∑ j, |seidel G i j| * |v j|) ≤ ((n : ℝ) - 1) * |v i| := by
  constructor
  · rw [← abs_mul, ← hev]
    simpa only [abs_mul] using (abs_sum_le_sum_abs (fun j => seidel G i j * v j) univ)
  · rw [← row_abs_sum G i, sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j) (abs_nonneg _)

private theorem eigenvalue_bound {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin n) :
    |(seidel_hermitian G).eigenvalues k| ≤ (n : ℝ) - 1 := by
  obtain ⟨v, hv, hev⟩ := eigenvector G k
  obtain ⟨i, hi, hmax⟩ := max_coordinate hv
  obtain ⟨hlo, hhi⟩ := row_bound G hmax (hev i)
  exact le_of_mul_le_mul_right (hlo.trans hhi) hi

private theorem sign_of_abs_one {x : ℝ} (hx : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases le_total 0 x with h | h
  · exact Or.inl (by simpa [abs_of_nonneg h] using hx)
  · exact Or.inr (by rw [abs_of_nonpos h] at hx; linarith)

private theorem switch_matrix_iff {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (d : Fin n → ℝ) :
    seidel G = ε • (diagonal d * (Matrix.of (fun _ _ => (1 : ℝ)) - 1) * diagonal d) ↔
      ∀ i j : Fin n, i ≠ j → seidel G i j = ε*d i*d j := by
  have hentry (i j : Fin n) : (ε • (diagonal d *
      (Matrix.of (fun _ _ => (1 : ℝ)) - 1) * diagonal d) : Matrix (Fin n) (Fin n) ℝ) i j =
      if i = j then 0 else ε*d i*d j := by
    simp only [Matrix.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal,
      Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
    split_ifs <;> ring
  constructor
  · intro h i j hij
    exact (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) h).trans (by simp [hentry, hij])
  · intro h
    ext i j
    rw [hentry]
    by_cases hij : i = j
    · simp [seidel_entry, hij]
    · simpa [hij] using h i j hij

private theorem signed_switch_of_extreme {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (k : Fin n)
    (hk : |(seidel_hermitian G).eigenvalues k| = (n : ℝ) - 1) : IsSignedSwitch G := by
  classical
  let M : ℝ := (n : ℝ) - 1
  let eigenvalue := (seidel_hermitian G).eigenvalues k
  obtain ⟨v, hv, hev⟩ := eigenvector G k
  obtain ⟨i, hi, hmax⟩ := max_coordinate hv
  obtain ⟨hlo, hhi⟩ := row_bound G hmax (hev i)
  have hsame (j : Fin n) : |v j| = |v i| := by
    by_cases hj : j = i
    · simp [hj]
    have hsum : (∑ a, |seidel G i a| * |v a|) = ∑ a, |seidel G i a| * |v i| := by
      rw [← sum_mul, row_abs_sum]
      exact le_antisymm hhi (hk ▸ hlo)
    have hterm := (sum_eq_sum_iff_of_le (fun a _ =>
      mul_le_mul_of_nonneg_left (hmax a) (abs_nonneg (seidel G i a)))).mp hsum j (mem_univ j)
    simpa [abs_seidel_entry, Ne.symm hj] using hterm
  have hM : 0 < M := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [M]
    linarith
  let ε := eigenvalue / M
  let d (j : Fin n) := v j / |v i|
  have hε : ε = 1 ∨ ε = -1 := sign_of_abs_one (by
    dsimp [ε, eigenvalue]
    rw [abs_div, hk, abs_of_pos hM, div_self hM.ne'])
  have hd (j : Fin n) : d j = 1 ∨ d j = -1 := sign_of_abs_one (by
    dsimp [d]
    rw [abs_div, abs_abs, hsame, div_self hi.ne'])
  have hε₂ : ε * ε = 1 := by rcases hε with h | h <;> norm_num [h]
  have hd₂ (j : Fin n) : d j * d j = 1 := by rcases hd j with h | h <;> norm_num [h]
  have hEigen : eigenvalue = ε*M := (div_mul_cancel₀ eigenvalue hM.ne').symm
  have hrow (a : Fin n) :
      (∑ b, ε*d a*(seidel G a b * d b)) = M := by
    rw [← mul_sum]
    have hvrow : (∑ b, seidel G a b * d b) = eigenvalue*d a := by
      simp_rw [d, ← mul_div_assoc, ← sum_div, hev, mul_div_assoc]
      rfl
    rw [hvrow, hEigen]
    calc
      _ = (ε*ε)*(d a*d a)*M := by ring
      _ = M := by simp [hε₂, hd₂]
  have hsign (a b : Fin n) (hab : a ≠ b) : seidel G a b = ε*d a*d b := by
    have hsum : (∑ j, ε*d a*(seidel G a j * d j)) =
        ∑ j, |seidel G a j| := (hrow a).trans (row_abs_sum G a).symm
    have hle (j : Fin n) : ε*d a*(seidel G a j*d j) ≤ |seidel G a j| := by
      have he : |ε| = 1 := by rcases hε with he | he <;> norm_num [he]
      have hdabs (b : Fin n) : |d b| = 1 := by rcases hd b with hb | hb <;> norm_num [hb]
      simpa [abs_mul, he, hdabs] using le_abs_self (ε*d a*(seidel G a j*d j))
    have ht := (sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum b (mem_univ b)
    rw [abs_seidel_entry, ite_eq_right hab] at ht
    calc
      seidel G a b = (ε*d a*d b)*(ε*d a*(seidel G a b*d b)) := by
        calc
          _ = (ε*ε)*(d a*d a)*(d b*d b)*seidel G a b := by simp [hε₂, hd₂]
          _ = _ := by ring
      _ = _ := by rw [ht, mul_one]
  exact ⟨ε, d, hε, hd, (switch_matrix_iff G ε d).mpr hsign⟩

private theorem signed_switch_iff_two_part {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsSignedSwitch G ↔ IsTwoPart G := by
  classical
  constructor
  · rintro ⟨ε, d, hε, hd, hS⟩
    let c (i : Fin n) : Bool := decide (d i = -1)
    have hcolor (i : Fin n) : d i = if c i then -1 else 1 := by
      rcases hd i with h | h <;> norm_num [c, h]
    have hij' (i j : Fin n) (hij : i ≠ j) :=
      (switch_matrix_iff G ε d).mp hS i j hij
    rcases hε with rfl | rfl
    · left
      refine ⟨c, fun i j => ?_⟩
      by_cases hij : i = j
      · subst j
        simp
      have h := hij' i j hij
      rw [seidel_entry, ite_eq_right hij, hcolor i, hcolor j] at h
      cases hi : c i <;> cases hj : c j <;> by_cases ha : G.Adj i j <;>
        (norm_num [hi, hj, ha] at h <;> simp [ha])
    · right
      refine ⟨c, fun i j => ?_⟩
      by_cases hij : i = j
      · subst j
        simp
      have h := hij' i j hij
      rw [seidel_entry, ite_eq_right hij, hcolor i, hcolor j] at h
      cases hi : c i <;> cases hj : c j <;> by_cases ha : G.Adj i j <;>
        (norm_num [hi, hj, ha] at h <;> simp [ha, hij])
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · let d (i : Fin n) : ℝ := if c i then -1 else 1
      refine ⟨1, d, Or.inl rfl, fun i => by cases hi : c i <;> simp [d, hi], ?_⟩
      apply (switch_matrix_iff G 1 d).mpr
      intro i j hij
      rw [seidel_entry, ite_eq_right hij, hc]
      cases hi : c i <;> cases hj : c j <;> norm_num [d, hi, hj]
    · let d (i : Fin n) : ℝ := if c i then -1 else 1
      refine ⟨-1, d, Or.inr rfl, fun i => by cases hi : c i <;> simp [d, hi], ?_⟩
      apply (switch_matrix_iff G (-1) d).mpr
      intro i j hij
      rw [seidel_entry, ite_eq_right hij, hc]
      cases hi : c i <;> cases hj : c j <;> norm_num [d, hi, hj, hij]

open Polynomial in
private theorem centered_charpoly {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    (ε • (Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) - 1)).charpoly =
      (X - C (ε*((n : ℝ) - 1))) * (X + C ε)^(n-1) := by
  have hmatrix : ε • (Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) - 1) =
      vecMulVec (fun _ : Fin n => ε) (fun _ : Fin n => 1) - scalar (Fin n) ε := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply, vecMulVec_apply, Matrix.scalar_apply, diagonal_apply, mul_one]
    split_ifs <;> ring
  rw [hmatrix, charpoly_sub_scalar, charpoly_vecMulVec]
  simp only [Fintype.card_fin, dotProduct, mul_one, sum_const, card_univ, nsmul_eq_mul,
    Polynomial.smul_eq_C_mul, sub_comp, pow_comp, X_comp, mul_comp, C_comp]
  conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  simp only [Nat.sub_add_cancel (show 1 ≤ n by omega)]
  simp only [map_mul, map_sub, map_one]
  ring

private theorem energy_of_signed_switch {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    (G : SimpleGraph (Fin n)) (h : IsSignedSwitch G) :
    pEnergy G p = ((n : ℝ) - 1)^p + ((n : ℝ) - 1) := by
  obtain ⟨ε, d, hε, hd, hS⟩ := h
  let D := diagonal d
  have hDD : D*D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rcases hd i with h | h <;> norm_num [h]
  have hpoly : (seidel G).charpoly =
      (ε • (Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) - 1)).charpoly := by
    rw [hS, ← smul_mul_assoc, ← mul_smul_comm]
    change (D * (ε • (Matrix.of (fun _ _ => (1 : ℝ)) - 1)) * D).charpoly = _
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hDD, one_mul]
  rw [pEnergy, hpoly, centered_charpoly hn, Polynomial.roots_mul (by
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _ (Polynomial.X_add_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow,
    Polynomial.roots_X_add_C]
  have hM : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have habs : |ε| = 1 := by rcases hε with h | h <;> norm_num [h]
  simp [Multiset.nsmul_singleton, abs_mul, habs, abs_of_nonneg hM, Nat.cast_sub (show 1 ≤ n by omega)]

/-- Guterman and Saha's Question 5.1. Both equality characterizations allow empty parts and
therefore also apply to the edgeless graph. The complete graph attains the bound in the
source's domain for every order at least two. -/
theorem result {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p) (G : SimpleGraph (Fin n)) :
    pEnergy G p ≤ ((n : ℝ) - 1)^p + ((n : ℝ) - 1) ∧
      (pEnergy G p = ((n : ℝ) - 1)^p + ((n : ℝ) - 1) ↔ IsSignedSwitch G) ∧
      (pEnergy G p = ((n : ℝ) - 1)^p + ((n : ℝ) - 1) ↔ IsTwoPart G) ∧
      pEnergy (⊤ : SimpleGraph (Fin n)) p = ((n : ℝ) - 1)^p + ((n : ℝ) - 1) := by
  have hEnergy : pEnergy G p = ∑ k, |(seidel_hermitian G).eigenvalues k|^p := by
    rw [pEnergy, (seidel_hermitian G).roots_charpoly_eq_eigenvalues, Multiset.map_map]
    rfl
  have hmoment := power_sum_le hn hp (fun k => |(seidel_hermitian G).eigenvalues k|)
    (fun _ => abs_nonneg _) (eigenvalue_bound G) (first_moment hn G) (second_moment G)
  have heq : pEnergy G p = ((n : ℝ) - 1)^p + ((n : ℝ) - 1) ↔ IsSignedSwitch G := by
    constructor
    · intro h
      have hnodes := hmoment.2.mp (hEnergy ▸ h)
      have hmax : ∃ k, |(seidel_hermitian G).eigenvalues k| = (n : ℝ) - 1 := by
        by_cases htwo : n = 2
        · let k : Fin n := ⟨0, by omega⟩
          refine ⟨k, (hnodes k).elim (fun hk => ?_) id⟩
          norm_num [htwo]; exact hk
        · by_contra! hnone
          have hone (k : Fin n) : |(seidel_hermitian G).eigenvalues k| = 1 :=
            (hnodes k).resolve_right (hnone k)
          have hs := second_moment G
          simp [hone] at hs
          have hn' : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
          exact (ne_of_gt (mul_lt_mul_of_pos_left (show 1 < (n : ℝ) - 1 by linarith)
            (show 0 < (n : ℝ) by linarith))) (by simpa using hs.symm)
      obtain ⟨k, hk⟩ := hmax
      exact signed_switch_of_extreme hn G k hk
    · exact energy_of_signed_switch hn p G
  refine ⟨hEnergy ▸ hmoment.1, heq, heq.trans (signed_switch_iff_two_part G), ?_⟩
  apply energy_of_signed_switch hn p _
  apply (signed_switch_iff_two_part _).mpr
  exact Or.inr ⟨fun _ => true, by simp⟩

end D5.S3.Combinatorics.Graph.GutermanSahaSeidelMaximum
