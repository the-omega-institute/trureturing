/- GID: D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact finite regions for fixed-marginal environment reset. -/

import D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper
import D5.S3.Quantum.ProcessReconstruction.PureDistance

/-! # Exact finite regions under environment reset -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker Matrix MatrixOrder InnerProductSpace
open D5.S3.Quantum.Entanglement.ConicalDesignConcurrenceComparability (traceNorm_isometry traceNorm_smul_nonneg)
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open private exists_orthogonal_unit trace_test_nonneg from
  D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
open private trace_outer psd_fin_two traceNorm_sq_fin_two
  exists_pure_mixture traceNorm_finset_sum_le from
  D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper

namespace D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance

noncomputable section

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]

omit [Fintype S] [DecidableEq S] in
private theorem pure_state_upper (a x : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (hx : star x ⬝ᵥ x = 1) :
    traceNorm (LabelResetBandwidth.pure x - LabelResetBandwidth.pure a) ≤
      2 * Real.sqrt (((1 - LabelResetBandwidth.pure a) *
        LabelResetBandwidth.pure x).trace.re) := by
  let u : EuclideanSpace ℂ E := WithLp.toLp 2 a
  let v : EuclideanSpace ℂ E := WithLp.toLp 2 x
  have hunit (y : E → ℂ) (hy : star y ⬝ᵥ y = 1) :
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ E)‖ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ E)
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hy] at h
    change (1 : ℂ) = (Complex.ofReal ‖(WithLp.toLp 2 y : EuclideanSpace ℂ E)‖) ^ 2 at h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hb := UnitaryReconstruction.traceNorm_pure_sub_le v u (hunit x hx) (hunit a ha)
  have hr : ((1 - LabelResetBandwidth.pure a) * LabelResetBandwidth.pure x).trace.re =
      1 - ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_outer, hx, Complex.sub_re,
      Complex.one_re]
    congr 1
    change ((vecMulVec a (star a) * vecMulVec x (star x)).trace).re = _
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
      dotProduct_comm a (star x), smul_eq_mul]
    rw [show ⟪u, v⟫_ℂ = star a ⬝ᵥ x by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]
    rw [star_dotProduct (v := x) (w := a), Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hr]
  exact hb

private theorem rank_one_comparison_upper (a : E → ℂ) (ha : star a ⬝ᵥ a = 1)
    (A : Matrix E E ℂ) (hA : A.PosSemidef) (htr : A.trace = 1) :
    traceNorm (A - LabelResetBandwidth.pure a) ≤
      2 * Real.sqrt (((1 - LabelResetBandwidth.pure a) * A).trace.re) := by
  let q : Matrix E E ℂ := 1 - LabelResetBandwidth.pure a
  obtain ⟨p, v, hp, hs, hv, hAeq⟩ := exists_pure_mixture A hA htr
  let Y (j : E) := LabelResetBandwidth.pure (v j)
  let x (j : E) := (q * Y j).trace.re
  have hq : q.IsHermitian :=
    isHermitian_one.sub (posSemidef_vecMulVec_self_star a).isHermitian
  have hqq : q * q = q := by
    dsimp only [q]
    have hh : LabelResetBandwidth.pure a * LabelResetBandwidth.pure a =
        LabelResetBandwidth.pure a := by
      simp [LabelResetBandwidth.pure, Matrix.vecMulVec_mul_vecMulVec, ha]
    noncomm_ring [hh]
  have hx (j : E) : 0 ≤ x j :=
    trace_test_nonneg hq hqq (posSemidef_vecMulVec_self_star (v j))
  have he : (q * A).trace.re = ∑ j, p j * x j := by
    rw [hAeq]
    simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
      Complex.mul_re, x, Y]
  have hs' : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hs
  have hd : A - LabelResetBandwidth.pure a =
      ∑ j, (p j : ℂ) • (Y j - LabelResetBandwidth.pure a) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs', one_smul]
    rw [hAeq]
  change traceNorm (A - LabelResetBandwidth.pure a) ≤ 2 * Real.sqrt (q * A).trace.re
  rw [he, hd]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun j => p j * Real.sqrt (x j)) (f := p) (g := fun j => p j * x j)
    (fun j _ => hp j) (fun j _ => mul_nonneg (hp j) (hx j))
    (fun j _ => by rw [mul_pow, Real.sq_sqrt (hx j)]; ring_nf; exact le_rfl)
  rw [hs, one_mul] at hcs
  calc
    _ ≤ ∑ j, traceNorm ((p j : ℂ) • (Y j - LabelResetBandwidth.pure a)) :=
      traceNorm_finset_sum_le Finset.univ _
    _ ≤ ∑ j, 2 * (p j * Real.sqrt (x j)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [traceNorm_smul_nonneg _ _ (hp j), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pure_state_upper a (v j) ha (hv j)) (hp j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs) (by norm_num)

/-- A scalar system has the square-root upper bound for every fixed unit environment vector. -/
theorem scalar_system_upper_bound [Subsingleton S] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (X : DensityState (S × E)) :
    distance a ha X ≤ Real.sqrt (leakage a X) := by
  have hne : Nonempty (S × E) := by
    by_contra! h
    have ht := X.prop.2
    change (∑ i : S × E, CStarMatrix.ofMatrix.symm X.val i i) = (1 : ℂ) at ht
    simp at ht
  obtain ⟨⟨i, _⟩⟩ := hne
  let A := CStarMatrix.ofMatrix.symm X.val
  let M := A.submatrix (fun j => (i, j)) (fun j => (i, j))
  let V : Matrix (S × E) E ℂ := fun x j => (1 : Matrix E E ℂ) x.2 j
  let p := LabelResetBandwidth.pure a
  have hV : Vᴴ * V = 1 := by
    ext j k
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Matrix.conjTranspose_apply]
      simp [V, Matrix.one_apply, apply_ite (star : ℂ → ℂ), eq_comm]
    · intro l _ h
      exact (h (Subsingleton.elim _ _)).elim
    · simp
  have hconj (B : Matrix E E ℂ) : V * B * Vᴴ = B.submatrix Prod.snd Prod.snd := by
    ext j k
    have hl (l : E) : (V * B) j l = B j.2 l := by
      rw [Matrix.mul_apply]
      simp [V, Matrix.one_apply, ite_mul]
    rw [Matrix.mul_apply]
    simp only [hl, Matrix.conjTranspose_apply]
    simp [V, Matrix.one_apply, apply_ite (star : ℂ → ℂ), mul_ite]
  have hlift : M.submatrix Prod.snd Prod.snd = A := by
    ext j k
    rcases j with ⟨j, x⟩
    rcases k with ⟨k, y⟩
    have hj : j = i := Subsingleton.elim _ _
    have hk : k = i := Subsingleton.elim _ _
    subst j k
    rfl
  have htrace (B : Matrix E E ℂ) : (B.submatrix Prod.snd Prod.snd : Matrix (S × E) _ ℂ).trace =
      B.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single i (fun j _ h => (h (Subsingleton.elim _ _)).elim) (by simp)]
  have hMt : M.trace = 1 := by rw [← htrace, hlift]; exact X.prop.2
  have hP : (retained a : Matrix (S × E) (S × E) ℂ) = p.submatrix Prod.snd Prod.snd := by
    ext j k
    simp [retained, p, Matrix.one_apply, Subsingleton.elim j.1 k.1]
  have hR : partialTraceRight A = 1 := by
    ext j k
    have hj : j = i := Subsingleton.elim _ _
    have hk : k = i := Subsingleton.elim _ _
    subst j k
    rw [Matrix.one_apply_eq]
    exact hMt
  have he : leakage a X = ((1 - p) * M).trace.re := by
    change ((1 - retained a) * A).trace.re = _
    rw [hP, ← hlift, ← htrace ((1 - p) * M)]
    congr 2
    ext ⟨j, x⟩ k
    have hj : j = i := Subsingleton.elim _ _
    subst j
    rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single i]
    · simp [Matrix.sub_apply, Matrix.one_apply]
    · intro l _ h
      exact (h (Subsingleton.elim _ _)).elim
    · simp
  have hd : distance a ha X = traceNorm (M - p) / 2 := by
    change traceNorm (A - partialTraceRight A ⊗ₖ p) / 2 = _
    rw [hR]
    change traceNorm (A - retained a) / 2 = _
    rw [hP, ← hlift]
    change traceNorm ((M - p).submatrix Prod.snd Prod.snd : Matrix (S × E) _ ℂ) / 2 = _
    rw [← hconj, traceNorm_isometry V hV]
  rw [he, hd]
  have hm := rank_one_comparison_upper a ha M ((density_posSemidef X).submatrix _) hMt
  linarith

omit [Fintype S] [DecidableEq E] in
private def jointKet (i : S) (a : E → ℂ) : S × E → ℂ :=
  fun x => if x.1 = i then a x.2 else 0

omit [DecidableEq E] in
private theorem jointKet_dot (i j : S) (a b : E → ℂ) :
    star (jointKet i a) ⬝ᵥ jointKet j b = if i = j then star a ⬝ᵥ b else 0 := by
  classical
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [jointKet, Pi.star_apply, dotProduct, mul_ite]
  · intro k _ hk
    simp [jointKet, Pi.star_apply, hk]
  · simp

omit [Fintype S] [DecidableEq E] in
private theorem jointKet_partialTrace (i j : S) (a b : E → ℂ) :
    partialTraceRight (vecMulVec (jointKet i a) (star (jointKet j b))) =
      (star b ⬝ᵥ a) • Matrix.single i j (1 : ℂ) := by
  ext k l
  by_cases hk : k = i <;> by_cases hl : l = j <;>
    simp [partialTraceRight, Matrix.vecMulVec_apply, jointKet, Pi.star_apply,
      hk, hl, eq_comm (a := i) (b := k), eq_comm (a := j) (b := l),
      dotProduct, mul_comm]

omit [DecidableEq E] in
private theorem retained_mulVec_jointKet (s : S) (a b : E → ℂ) :
    retained a *ᵥ jointKet s b = (star a ⬝ᵥ b) • jointKet s a := by
  ext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases hs : i = s
    · simp [retained, LabelResetBandwidth.pure, Matrix.vecMulVec_apply, jointKet,
        hs, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    · simp [retained, LabelResetBandwidth.pure, Matrix.vecMulVec_apply, jointKet, hs]
  · intro k _ hk
    simp [retained, hk.symm]
  · simp

omit [Fintype S] [Fintype E] [DecidableEq E] in
private theorem single_kronecker_pure (i : S) (a : E → ℂ) :
    Matrix.single i i (1 : ℂ) ⊗ₖ LabelResetBandwidth.pure a =
      LabelResetBandwidth.pure (jointKet i a) := by
  ext ⟨j, x⟩ ⟨k, y⟩
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [hj, hk, eq_comm (a := i) (b := j), eq_comm (a := i) (b := k),
      LabelResetBandwidth.pure,
      Matrix.vecMulVec_apply, jointKet, Pi.star_apply]

private theorem traceNorm_sub_orthogonal_right {N : Type*} [Fintype N] [DecidableEq N]
    (H B : Matrix N N ℂ) (hH : H.IsHermitian) (hB : B.PosSemidef) (ho : H * B = 0) :
    traceNorm (H - B) = traceNorm H + B.trace.re := by
  let C := CFC.sqrt (Hᴴ * H)
  have hC : C.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hCC : C * C = Hᴴ * H := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self H).nonneg
  have hCB : C * B = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, hC.isHermitian.eq, ← Matrix.mul_assoc (Bᴴ * C) C B,
      Matrix.mul_assoc Bᴴ C C, hCC, Matrix.mul_assoc Bᴴ (Hᴴ * H) B,
      Matrix.mul_assoc Hᴴ H B, ho, Matrix.mul_zero, Matrix.mul_zero]
  have hBC : B * C = 0 := by
    simpa only [Matrix.conjTranspose_mul, hB.isHermitian.eq, hC.isHermitian.eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hCB
  have hBH : B * H = 0 := by
    simpa only [Matrix.conjTranspose_mul, hB.isHermitian.eq, hH.eq,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose ho
  have hsq : (C + B) * (C + B) = (H - B)ᴴ * (H - B) := by
    rw [Matrix.conjTranspose_sub, hH.eq, hB.isHermitian.eq]
    have hCsq : C * C = H * H := by rwa [hH.eq] at hCC
    noncomm_ring [hCsq, hCB, hBC, ho, hBH]
  change (CFC.sqrt ((H - B)ᴴ * (H - B))).trace.re = C.trace.re + B.trace.re
  rw [CFC.sqrt_unique hsq (hC.add hB).nonneg, Matrix.trace_add, Complex.add_re]

private theorem two_direction_attainment (a b : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0)
    (s t : S) (e c : ℝ) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ e * (1 - e)) :
    ∃ X : DensityState (S × E), leakage a X = e ∧
      distance a ha X =
        if s = t then Real.sqrt (e ^ 2 + c ^ 2)
        else (e + Real.sqrt (e ^ 2 + 4 * c ^ 2)) / 2 := by
  let u := jointKet s a
  let v := jointKet t b
  let w := jointKet t a
  let p := LabelResetBandwidth.pure a
  let P : Matrix (S × E) (S × E) ℂ := retained a
  have hba : star b ⬝ᵥ a = 0 := by rw [star_dotProduct (v := b) (w := a), hab, star_zero]
  have huu : star u ⬝ᵥ u = 1 := by simp [u, jointKet_dot, ha]
  have hvv : star v ⬝ᵥ v = 1 := by simp [v, jointKet_dot, hb]
  have hww : star w ⬝ᵥ w = 1 := by simp [w, jointKet_dot, ha]
  have huv : star u ⬝ᵥ v = 0 := by simp [u, v, jointKet_dot, hab]
  have hvu : star v ⬝ᵥ u = 0 := by simp [u, v, jointKet_dot, hba]
  have hPu : P *ᵥ u = u := by simp [P, u, retained_mulVec_jointKet, ha]
  have hPv : P *ᵥ v = 0 := by simp [P, v, retained_mulVec_jointKet, hab]
  let V : Matrix (S × E) (Fin 2) ℂ := fun i j => (![u i, v i] : Fin 2 → ℂ) j
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · simpa [V, dotProduct, Pi.star_apply] using huu
    · simpa [V, dotProduct, Pi.star_apply, Matrix.one_apply] using huv
    · simpa [V, dotProduct, Pi.star_apply, Matrix.one_apply] using hvu
    · simpa [V, dotProduct, Pi.star_apply] using hvv
  let U := LabelResetBandwidth.pure u
  let B := LabelResetBandwidth.pure v
  let W := LabelResetBandwidth.pure w
  let C := vecMulVec u (star v) + vecMulVec v (star u)
  have hblock (x y z : ℝ) :
      V * (!![(x : ℂ), (z : ℂ); (z : ℂ), (y : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ =
        x • U + y • B + z • C := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    simp [V, U, B, C, LabelResetBandwidth.pure, Matrix.vecMulVec_apply, Complex.real_smul]
    ring
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![↑(1 - e), ↑c; ↑c, ↑e]
  have hM : M.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have htM : M.trace = 1 := by
    rw [Matrix.trace_fin_two]
    simp [M]
  have hdM : M.det.re = e * (1 - e) - c ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [M, Complex.mul_re, Complex.sub_re]
    ring
  have hpM : M.PosSemidef := psd_fin_two hM (by simp [htM]) (by rw [hdM]; linarith)
  let A := V * M * Vᴴ
  have hA : A.PosSemidef := by
    change (V * M * Vᴴ).PosSemidef
    simpa only [Matrix.conjTranspose_conjTranspose] using hpM.conjTranspose_mul_mul_same Vᴴ
  have htA : A.trace = 1 := by
    change (V * M * Vᴴ).trace = 1
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, htM]
  let X : DensityState (S × E) :=
    ⟨CStarMatrix.ofMatrix A, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hA.nonneg, htA⟩
  have hAeq : A = (1 - e) • U + e • B + c • C := hblock (1 - e) e c
  have hPB : P * B = 0 := by
    change P * vecMulVec v (star v) = 0
    rw [Matrix.mul_vecMulVec, hPv, Matrix.zero_vecMulVec]
  have hPU : P * U = U := by
    change P * vecMulVec u (star u) = vecMulVec u (star u)
    rw [Matrix.mul_vecMulVec, hPu]
  have hPC : P * C = vecMulVec u (star v) := by
    change P * (vecMulVec u (star v) + vecMulVec v (star u)) = _
    rw [Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hPu, hPv,
      Matrix.zero_vecMulVec, add_zero]
  have hel : leakage a X = e := by
    change ((1 - P) * A).trace.re = e
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htA, hAeq]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      hPU, hPB, hPC, smul_zero, add_zero, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_outer, huu, Matrix.trace_vecMulVec, dotProduct_comm u (star v), hvu]
    simp [Complex.real_smul]
  have hRc : partialTraceRight A ⊗ₖ p = (1 - e) • U + e • W := by
    have hpartial (z : ℝ) (T : Matrix (S × E) (S × E) ℂ) :
        partialTraceRight (z • T) = z • partialTraceRight T := by
      ext i j
      simp [partialTraceRight, Complex.real_smul, Finset.mul_sum]
    rw [hAeq, partialTraceRight_add, partialTraceRight_add, hpartial, hpartial, hpartial]
    change (((1 - e) • partialTraceRight (vecMulVec u (star u)) +
        e • partialTraceRight (vecMulVec v (star v))) + c • partialTraceRight C) ⊗ₖ p = _
    have hct : partialTraceRight C = 0 := by
      change partialTraceRight (vecMulVec u (star v) + vecMulVec v (star u)) = _
      rw [partialTraceRight_add, jointKet_partialTrace, jointKet_partialTrace, hab, hba]
      simp
    rw [hct, smul_zero, add_zero, jointKet_partialTrace, jointKet_partialTrace, ha, hb,
      one_smul, one_smul, add_kronecker, smul_kronecker, smul_kronecker,
      single_kronecker_pure, single_kronecker_pure]
  refine ⟨X, hel, ?_⟩
  change traceNorm (A - partialTraceRight A ⊗ₖ p) / 2 = _
  rw [hRc, hAeq]
  by_cases hst : s = t
  · have huw : U = W := by simp [U, W, u, w, hst]
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![↑(-e), ↑c; ↑c, ↑e]
    have hD : D.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [D]
    have hDtr : D.trace.re = 0 := by simp [Matrix.trace_fin_two, D]
    have hDdet : D.det.re = -(e ^ 2 + c ^ 2) := by
      simp [Matrix.det_fin_two, D, Complex.mul_re, Complex.sub_re]
      ring
    have hDsplit : (1 - e) • U + e • B + c • C - ((1 - e) • U + e • W) =
        V * D * Vᴴ := by
      rw [← huw, hblock (-e) e c]
      module
    have hDsq := traceNorm_sq_fin_two hD (by rw [hDdet]; linarith [sq_nonneg e, sq_nonneg c])
    rw [hDtr, hDdet] at hDsq
    rw [ite_eq_left hst, hDsplit, traceNorm_isometry V hV]
    apply (sq_eq_sq₀ (div_nonneg (traceNorm_nonneg D) (by norm_num)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hDsq]
  · let D : Matrix (Fin 2) (Fin 2) ℂ := !![0, ↑c; ↑c, ↑e]
    let H := V * D * Vᴴ
    have hD : D.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [D]
    have hDtr : D.trace.re = e := by simp [Matrix.trace_fin_two, D]
    have hDdet : D.det.re = -c ^ 2 := by
      simp [Matrix.det_fin_two, D, Complex.mul_re]
      ring
    have hH : H.IsHermitian := by
      change (V * D * Vᴴ).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]
    have hW : (e • W).PosSemidef := (posSemidef_vecMulVec_self_star w).smul he
    have hWtrace : (e • W).trace.re = e := by
      rw [Matrix.trace_smul, trace_outer, hww]
      simp [Complex.real_smul]
    have huvW : Vᴴ *ᵥ w = 0 := by
      have hu : star u ⬝ᵥ w = 0 := by simp [u, w, jointKet_dot, hst]
      have hv : star v ⬝ᵥ w = 0 := by simp [v, w, jointKet_dot, hba]
      ext i
      change (Vᴴ *ᵥ w) i = 0
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.conjTranspose_apply]
      fin_cases i
      · simpa [V, dotProduct, Pi.star_apply] using hu
      · simpa [V, dotProduct, Pi.star_apply] using hv
    have hHW : H * (e • W) = 0 := by
      change (V * D * Vᴴ) * (e • vecMulVec w (star w)) = 0
      rw [Matrix.mul_smul, Matrix.mul_assoc (V * D), Matrix.mul_vecMulVec, huvW,
        Matrix.zero_vecMulVec, Matrix.mul_zero, smul_zero]
    have hDsplit : (1 - e) • U + e • B + c • C - ((1 - e) • U + e • W) =
        H - e • W := by
      have hh : H = e • B + c • C := by
        simpa only [Complex.ofReal_zero, zero_smul, zero_add] using hblock 0 e c
      rw [hh]
      module
    have hDsq := traceNorm_sq_fin_two hD (by rw [hDdet]; exact neg_nonpos.mpr (sq_nonneg c))
    rw [hDtr, hDdet] at hDsq
    have hnorm : traceNorm D = Real.sqrt (e ^ 2 + 4 * c ^ 2) := by
      apply (sq_eq_sq₀ (traceNorm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [hDsq]
    rw [ite_eq_right hst, hDsplit, traceNorm_sub_orthogonal_right H _ hH hW hHW, hWtrace]
    change (traceNorm (V * D * Vᴴ) + e) / 2 = _
    rw [traceNorm_isometry V hV, hnorm, add_comm]

/-- Every distance between leakage and its square root is attainable in a scalar system. -/
theorem scalar_system_region [Nonempty S] [Subsingleton S] [Nontrivial E] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (e d : ℝ) :
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = d) ↔
      0 ≤ e ∧ e ≤ 1 ∧ e ≤ d ∧ d ≤ Real.sqrt e := by
  constructor
  · rintro ⟨X, he, hd⟩
    obtain ⟨h₀, h₁, hlo, _⟩ := lower_endpoint a ha X
    have hup := scalar_system_upper_bound a ha X
    rw [he, hd] at hlo hup
    rw [he] at h₀ h₁
    exact ⟨h₀, h₁, hlo, hup⟩
  · rintro ⟨h₀, h₁, hlo, hup⟩
    have hd := h₀.trans hlo
    have hlow := (sq_le_sq₀ h₀ hd).mpr hlo
    have hupp := (sq_le_sq₀ hd (Real.sqrt_nonneg e)).mpr hup
    rw [Real.sq_sqrt h₀] at hupp
    let c := Real.sqrt (d ^ 2 - e ^ 2)
    have hc : c ^ 2 = d ^ 2 - e ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hlow)
    obtain ⟨b, hb, hab⟩ := exists_orthogonal_unit a ha
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨X, hel, hdist⟩ :=
      two_direction_attainment a b ha hb hab s s e c h₀ (by nlinarith only [hc, hupp])
    rw [ite_eq_left rfl, hc, show e ^ 2 + (d ^ 2 - e ^ 2) = d ^ 2 by ring,
      Real.sqrt_sq hd] at hdist
    exact ⟨X, hel, hdist⟩

/-- With two independent system and environment directions the general upper bound is sharp,
and the entire closed interval is jointly attainable. -/
theorem nontrivial_system_region [Nontrivial S] [Nontrivial E] (a : E → ℂ)
    (ha : star a ⬝ᵥ a = 1) (e d : ℝ) :
    (∃ X : DensityState (S × E), leakage a X = e ∧ distance a ha X = d) ↔
      0 ≤ e ∧ e ≤ 1 ∧ e ≤ d ∧ d ≤ (e + Real.sqrt (4 * e - 3 * e ^ 2)) / 2 := by
  constructor
  · rintro ⟨X, he, hd⟩
    obtain ⟨h₀, h₁, hlo, _⟩ := lower_endpoint a ha X
    have hup := general_upper_bound a ha X
    change distance a ha X ≤ (leakage a X + Real.sqrt
      (4 * leakage a X - 3 * leakage a X ^ 2)) / 2 at hup
    rw [he, hd] at hlo hup
    rw [he] at h₀ h₁
    exact ⟨h₀, h₁, hlo, hup⟩
  · rintro ⟨h₀, h₁, hlo, hup⟩
    have hrad : 0 ≤ 4 * e - 3 * e ^ 2 := by
      nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    have hnon : 0 ≤ 2 * d - e := by linarith
    have hs := (sq_le_sq₀ hnon (Real.sqrt_nonneg _)).mpr
      (show 2 * d - e ≤ Real.sqrt (4 * e - 3 * e ^ 2) by linarith)
    rw [Real.sq_sqrt hrad] at hs
    let c := Real.sqrt (d * (d - e))
    have hc : c ^ 2 = d * (d - e) := Real.sq_sqrt (mul_nonneg (h₀.trans hlo) (sub_nonneg.mpr hlo))
    obtain ⟨s, t, hst⟩ := exists_pair_ne S
    obtain ⟨b, hb, hab⟩ := exists_orthogonal_unit a ha
    obtain ⟨X, hel, hdist⟩ :=
      two_direction_attainment a b ha hb hab s t e c h₀ (by nlinarith only [hc, hs])
    rw [ite_eq_right hst, hc, show e ^ 2 + 4 * (d * (d - e)) = (2 * d - e) ^ 2 by ring,
      Real.sqrt_sq hnon] at hdist
    exact ⟨X, hel, hdist.trans (by ring)⟩

end

end D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
