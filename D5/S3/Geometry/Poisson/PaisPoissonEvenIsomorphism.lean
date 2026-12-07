/- GID: D5/S3/Geometry/Poisson/PaisPoissonEvenIsomorphism
   generality: G
   mirror-B: D5/B/S3/Geometry/Poisson/PaisPoissonEvenIsomorphism
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The even-exponent sign substitutions give Poisson isomorphisms of the resonant real quotient. -/

import D5.S3.Algebra.ResonantPoissonBracket
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
Omega original.

The sign changes in Pais–Uhlenbeck equations (28)–(29) descend to involutions
of the real coordinate quotient and intertwine its signed Poisson brackets.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism

open Omega.PaisPoisson

private def substitution (n m : ℕ) (a : ℝ) : FourPolys →ₐ[ℝ] Paper n m :=
  MvPolynomial.aeval ![a • qu n m, (-a) • qv n m, qx n m, a • qy n m]

private theorem substitution_relation (n m : ℕ) (a : ℝ)
    (ha : a ^ 2 = 1) (hpar : a ^ n * (-a) ^ m = 1) :
    substitution n m a (relationPoly n m) = quot n m (relationPoly n m) := by
  simp only [relationPoly, map_sub, map_add, map_mul, map_pow, substitution,
    MvPolynomial.aeval_X, Matrix.cons_val_zero]
  change qx n m ^ 2 + (a • qy n m) ^ 2 - (a • qu n m) ^ n * ((-a) • qv n m) ^ m =
    qx n m ^ 2 + qy n m ^ 2 - qu n m ^ n * qv n m ^ m
  rw [smul_pow, smul_pow, smul_pow, smul_mul_smul_comm, ha, hpar, one_smul, one_smul]

private def signHom (n m : ℕ) (a : ℝ) (ha : a ^ 2 = 1)
    (hpar : a ^ n * (-a) ^ m = 1) : Paper n m →ₐ[ℝ] Paper n m := by
  refine Ideal.Quotient.liftₐ (relationIdeal n m) (substitution n m a) ?_
  have h : relationIdeal n m ≤ RingHom.ker (substitution n m a).toRingHom := by
    change Ideal.span {relationPoly n m} ≤ RingHom.ker (substitution n m a).toRingHom
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change substitution n m a (relationPoly n m) = 0
    rw [substitution_relation n m a ha hpar]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact fun p hp => h hp

section
variable {n m : ℕ} {a : ℝ} (ha : a ^ 2 = 1) (hpar : a ^ n * (-a) ^ m = 1)

@[simp] private theorem signHom_qu : signHom n m a ha hpar (qu n m) = a • qu n m := by
  change substitution n m a (MvPolynomial.X 0) = _
  simp [substitution]

@[simp] private theorem signHom_qv : signHom n m a ha hpar (qv n m) = (-a) • qv n m := by
  change substitution n m a (MvPolynomial.X 1) = _
  simp [substitution]

@[simp] private theorem signHom_qx : signHom n m a ha hpar (qx n m) = qx n m := by
  change substitution n m a (MvPolynomial.X 2) = _
  simp [substitution]

@[simp] private theorem signHom_qy : signHom n m a ha hpar (qy n m) = a • qy n m := by
  change substitution n m a (MvPolynomial.X 3) = _
  simp [substitution]

private theorem signHom_comp :
    (signHom n m a ha hpar).comp (signHom n m a ha hpar) = AlgHom.id ℝ (Paper n m) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  have haa : a * a = 1 := by simpa only [pow_two] using ha
  fin_cases i
  · change signHom n m a ha hpar (signHom n m a ha hpar (qu n m)) = qu n m
    simp [smul_smul, haa]
  · change signHom n m a ha hpar (signHom n m a ha hpar (qv n m)) = qv n m
    simp [smul_smul, haa]
  · change signHom n m a ha hpar (signHom n m a ha hpar (qx n m)) = qx n m
    simp
  · change signHom n m a ha hpar (signHom n m a ha hpar (qy n m)) = qy n m
    simp [smul_smul, haa]

private def signEquiv : Paper n m ≃ₐ[ℝ] Paper n m :=
  AlgEquiv.ofAlgHom (signHom n m a ha hpar) (signHom n m a ha hpar)
    (signHom_comp ha hpar) (signHom_comp ha hpar)

end

private theorem predecessor_signs {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {a : ℝ}
    (ha : a ^ 2 = 1) (hpar : a ^ n * (-a) ^ m = 1) :
    a ^ (n - 1) * (-a) ^ (m - 1) = -1 := by
  have hn' : n - 1 + 1 = n := by omega
  have hm' : m - 1 + 1 = m := by omega
  calc
    _ = -(a ^ (n - 1) * (-a) ^ (m - 1) * (a * (-a))) := by
      rw [mul_neg, ← pow_two, ha, mul_neg, mul_one, neg_neg]
    _ = -(a ^ (n - 1 + 1) * (-a) ^ (m - 1 + 1)) := by
      simp only [pow_succ]
      ring
    _ = -1 := by rw [hn', hm', hpar]

private theorem left_smul {S : Type*} [CommRing S] [Algebra ℝ S]
    (b : SkewBiderivation S) (r : ℝ) (f g : S) :
    b.ham (r • f) g = r • b.ham f g := by
  rw [b.skew (r • f) g, Derivation.map_smul, b.skew g f, smul_neg, neg_neg]

private theorem signEquiv_table {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {a Ω : ℝ}
    (ha : a ^ 2 = 1) (hpar : a ^ n * (-a) ^ m = 1)
    {alt can : SkewBiderivation (Paper n m)}
    (halt : PaperTable alt Ω (-1)) (hcan : PaperTable can Ω 1) :
    let e : Paper n m ≃ₐ[ℝ] Paper n m := signEquiv ha hpar
    let b := fun f g => e (alt.ham f g) = can.ham (e f) (e g)
    b (qu n m) (qv n m) ∧ b (qu n m) (qx n m) ∧ b (qv n m) (qx n m) ∧
      b (qu n m) (qy n m) ∧ b (qv n m) (qy n m) ∧ b (qx n m) (qy n m) := by
  let F : Paper n m →ₐ[ℝ] Paper n m := signHom n m a ha hpar
  have haa : a * a = 1 := by simpa only [pow_two] using ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change F (alt.ham (qu n m) (qv n m)) = can.ham (F (qu n m)) (F (qv n m))
    simp only [F, halt.uv, map_zero, signHom_qu, signHom_qv, left_smul,
      Derivation.map_smul, hcan.uv, smul_zero]
  · change F (alt.ham (qu n m) (qx n m)) = can.ham (F (qu n m)) (F (qx n m))
    simp only [F, halt.ux, map_smul, signHom_qy, signHom_qu, signHom_qx, left_smul, hcan.ux]
    rw [smul_comm]
  · change F (alt.ham (qv n m) (qx n m)) = can.ham (F (qv n m)) (F (qx n m))
    simp only [F, halt.vx, map_smul, signHom_qy, signHom_qv, signHom_qx, left_smul,
      hcan.vx, one_smul]
    rw [neg_one_smul, smul_neg, neg_smul, smul_comm Ω a]
  · change F (alt.ham (qu n m) (qy n m)) = can.ham (F (qu n m)) (F (qy n m))
    simp only [F, halt.uy, map_neg, map_smul, signHom_qx, signHom_qu, signHom_qy,
      left_smul, Derivation.map_smul, hcan.uy, smul_smul, haa, one_smul]
  · change F (alt.ham (qv n m) (qy n m)) = can.ham (F (qv n m)) (F (qy n m))
    simp only [F, halt.vy, hcan.vy, signHom_qv, signHom_qy, signHom_qx, left_smul,
      Derivation.map_smul, map_neg, map_smul, one_smul]
    rw [neg_one_smul, smul_neg, neg_neg, smul_smul, mul_neg, haa, neg_one_smul, neg_neg]
  · change F (alt.ham (qx n m) (qy n m)) = can.ham (F (qx n m)) (F (qy n m))
    have hlinear :
        (n : Paper n m) * ((-a) • qv n m) + (-1 : ℝ) • ((m : Paper n m) * (a • qu n m)) =
          (-a) • ((n : Paper n m) * qv n m + (m : Paper n m) * qu n m) := by
      rw [mul_smul_comm, mul_smul_comm, smul_smul, neg_one_mul, smul_add]
    simp only [F, halt.xy, map_smul, map_mul, map_add, map_pow, map_natCast,
      signHom_qu, signHom_qv, signHom_qx, signHom_qy, Derivation.map_smul, hcan.xy, one_smul]
    rw [smul_pow, smul_pow, smul_mul_smul_comm, predecessor_signs hn hm ha hpar]
    rw [hlinear, smul_mul_smul_comm, neg_one_mul, neg_neg, smul_comm (-Ω / 2) a]

private theorem paperDerivation_ext {n m : ℕ} {D E : Derivation ℝ (Paper n m) (Paper n m)}
    (h : ∀ i : Fin 4, D (quot n m (MvPolynomial.X i)) = E (quot n m (MvPolynomial.X i))) :
    D = E := by
  have he : D.compAlgebraMap FourPolys = E.compAlgebraMap FourPolys :=
    MvPolynomial.derivation_ext h
  ext f
  obtain ⟨p, rfl⟩ := (Ideal.Quotient.mk_surjective (I := relationIdeal n m)) f
  exact DFunLike.congr_fun he p

private def transport {n m : ℕ} (e : Paper n m ≃ₐ[ℝ] Paper n m)
    (b : SkewBiderivation (Paper n m)) : SkewBiderivation (Paper n m) where
  ham f := Derivation.liftOfRightInverse (f := e.toAlgHom) (f_inv := e.symm)
    e.apply_symm_apply (d := b.ham (e.symm f)) (by
      intro p hp
      have h : p = 0 := e.injective (by simpa using hp)
      simp [h])
  skew f g := by
    change e (b.ham (e.symm f) (e.symm g)) = -e (b.ham (e.symm g) (e.symm f))
    rw [b.skew, map_neg]

private theorem preserves_of_generators {n m : ℕ} (e : Paper n m ≃ₐ[ℝ] Paper n m)
    (alt can : SkewBiderivation (Paper n m))
    (h : ∀ i j : Fin 4, e (alt.ham (quot n m (MvPolynomial.X i)) (quot n m (MvPolynomial.X j))) =
      can.ham (e (quot n m (MvPolynomial.X i))) (e (quot n m (MvPolynomial.X j)))) :
    PreservesBracket e alt can := by
  have key (f g : Paper n m) :
      (transport e.symm can).ham f g = e.symm (can.ham (e f) (e g)) := rfl
  have hgen (i : Fin 4) : alt.ham (quot n m (MvPolynomial.X i)) =
      (transport e.symm can).ham (quot n m (MvPolynomial.X i)) := by
    apply paperDerivation_ext
    intro j
    rw [key, ← h i j, e.symm_apply_apply]
  intro f g
  have hf : alt.ham f = (transport e.symm can).ham f := by
    apply paperDerivation_ext
    intro i
    rw [alt.skew f _, (transport e.symm can).skew f _, hgen i]
  have hg := DFunLike.congr_fun hf g
  rw [key] at hg
  rw [hg, e.apply_symm_apply]

private theorem signEquiv_preserves {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {a Ω : ℝ}
    (ha : a ^ 2 = 1) (hpar : a ^ n * (-a) ^ m = 1) :
    PreservesBracket (signEquiv ha hpar)
      (paperPoisson n m hn hm Ω (-1)).bracket (paperPoisson n m hn hm Ω 1).bracket := by
  let e : Paper n m ≃ₐ[ℝ] Paper n m := signEquiv ha hpar
  let alt := (paperPoisson n m hn hm Ω (-1)).bracket
  let can := (paperPoisson n m hn hm Ω 1).bracket
  obtain ⟨huv, hux, hvx, huy, hvy, hxy⟩ :=
    signEquiv_table hn hm ha hpar
      (alt := alt) (can := can)
      (quotientBracket_table n m hn hm Ω (-1)) (quotientBracket_table n m hn hm Ω 1)
  apply preserves_of_generators e alt can
  let gen (i : Fin 4) := quot n m (MvPolynomial.X i)
  have flip (f g : Paper n m) (h : e (alt.ham f g) = can.ham (e f) (e g)) :
      e (alt.ham g f) = can.ham (e g) (e f) := by
    rw [alt.skew g f, can.skew (e g) (e f), map_neg, h]
  have diag (f : Paper n m) : e (alt.ham f f) = can.ham (e f) (e f) := by
    rw [alt.self_zero, can.self_zero, map_zero]
  intro i j
  change e (alt.ham (gen i) (gen j)) = can.ham (e (gen i)) (e (gen j))
  fin_cases i <;> fin_cases j
  exacts [diag _, huv, hux, huy, flip _ _ huv, diag _, hvx, hvy,
    flip _ _ hux, flip _ _ hvx, diag _, hxy, flip _ _ huy, flip _ _ hvy, flip _ _ hxy, diag _]

/-- If at least one exponent is even, the alternative and canonical brackets on the
literal polynomial quotient are isomorphic for every real frequency. -/
theorem result (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (heven : Even n ∨ Even m) (Ω : ℝ) :
    ∃ e : Paper n m ≃ₐ[ℝ] Paper n m,
      PreservesBracket e
        (paperPoisson n m hn hm Ω (-1)).bracket
        (paperPoisson n m hn hm Ω 1).bracket := by
  rcases heven with heven | heven
  · have hpar : (-1 : ℝ) ^ n * (-(-1 : ℝ)) ^ m = 1 := by
      rw [heven.neg_one_pow, neg_neg, one_pow, one_mul]
    exact ⟨signEquiv (by norm_num) hpar, signEquiv_preserves hn hm (by norm_num) hpar⟩
  · have hpar : (1 : ℝ) ^ n * (-1 : ℝ) ^ m = 1 := by
      rw [one_pow, heven.neg_one_pow, one_mul]
    exact ⟨signEquiv (by norm_num) hpar, signEquiv_preserves hn hm (by norm_num) hpar⟩

end D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism
