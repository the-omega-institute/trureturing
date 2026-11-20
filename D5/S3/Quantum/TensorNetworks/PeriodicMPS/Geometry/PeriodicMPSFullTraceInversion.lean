/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceInversion
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.PeriodicMPSBlockRigidity, lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPSProjectiveCoordinates]
   utility: none
   digest: A full periodic trace tensor determines a length-two spanning binary core up to similarity and scalar. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.PeriodicMPSBlockRigidity
import D5.S3.Quantum.TensorNetworks.PeriodicMPSProjectiveCoordinates
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-! Full-amplitude inversion for uniform binary bond-two periodic MPS.

Czapliński, Michałek and Seynnaeve establish generic full-tensor inversion in
*Uniform matrix product states from an algebraic geometer's point of view*,
Advances in Applied Mathematics 142 (2023), 102417, doi:10.1016/j.aam.2022.102417
(Theorem 3.30 in arXiv:1904.07563v1). Here the block argument gives a pointwise
statement on the length-two spanning locus for each ring length at least six.
-/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSFullTraceInversion

open PeriodicMPSParentIntersection
open PeriodicMPSProjectiveCoordinates (projector eq_smul_of_projector_eq)
open UniformMPSExpectedDimensionRefutation (traceWord)
open scoped BigOperators Matrix

noncomputable section

/-- If all ordered products agree, expansion of the identity in those products
recovers the letters up to one scalar. -/
theorem core_eq_smul_of_products_eq (P R : Fin 2 → Bond) (hP : TwoSiteSpanning P)
    (h : ∀ i j, R i * R j = P i * P j) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ i, R i = e • P i := by
  classical
  have hI : (1 : Bond) ∈ Submodule.span ℂ
      (Set.range fun p : Fin 2 × Fin 2 => P p.1 * P p.2) := by
    rw [hP]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hI
  let C := ∑ p : Fin 2 × Fin 2, c p • (R p.1 * P p.2)
  have hCP (i : Fin 2) : C * P i = R i := by
    calc
      C * P i = ∑ p, c p • (R p.1 * (P p.2 * P i)) := by
        simp only [C, Finset.sum_mul, smul_mul_assoc, Matrix.mul_assoc]
      _ = (∑ p, c p • (P p.1 * P p.2)) * R i := by
        simp only [Finset.sum_mul, smul_mul_assoc, ← h, Matrix.mul_assoc]
      _ = R i := by rw [hc, one_mul]
  have hCPC (i : Fin 2) : C * P i * C = P i := by
    have he (j : Fin 2) : (C * P i * C) * P j = P i * P j := by
      rw [Matrix.mul_assoc (C * P i), hCP, hCP, h]
    calc
      C * P i * C = (C * P i * C) * (∑ p, c p • (P p.1 * P p.2)) := by
        rw [hc, mul_one]
      _ = P i * (∑ p, c p • (P p.1 * P p.2)) := by
        simp only [Finset.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, he]
      _ = P i := by rw [hc, mul_one]
  have hcomm (i j : Fin 2) : C * (P i * P j) = P i * P j * C := by
    calc
      C * (P i * P j) = (C * P i) * (C * P j * C) := by rw [hCPC, Matrix.mul_assoc]
      _ = (C * P i * C) * P j * C := by simp only [Matrix.mul_assoc]
      _ = P i * P j * C := by rw [hCPC]
  have hcentral (X : Bond) : C * X = X * C := by
    have hX : X ∈ Submodule.span ℂ
        (Set.range fun p : Fin 2 × Fin 2 => P p.1 * P p.2) := by
      rw [hP]
      trivial
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
    rw [← hd]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, smul_mul_assoc, hcomm]
  obtain ⟨e, he⟩ := exists_smul_one_of_commutes C hcentral
  have hR (i : Fin 2) : R i = e • P i := by
    rw [← hCP, he, smul_mul_assoc, one_mul]
  refine ⟨e, ?_, hR⟩
  intro he₀
  have hz (i : Fin 2) : R i = 0 := by rw [hR, he₀, zero_smul]
  have h01 : (0 : Bond) = 1 := by
    simpa only [← h, hz, zero_mul, smul_zero, Finset.sum_const_zero] using hc
  exact zero_ne_one h01

private theorem traceWord_smul_core (a : ℂ) (P : Fin 2 → Bond) (n : ℕ) :
    traceWord 2 2 n (fun i => a • P i) = a ^ n • traceWord 2 2 n P := by
  have hword (m : ℕ) (w : Word m) :
      wordMatrix (fun i => a • P i) w = a ^ m • wordMatrix P w := by
    induction m with
    | zero => simp [wordMatrix]
    | succ m ih =>
      rw [← Fin.cons_self_tail w, wordMatrix_cons, wordMatrix_cons, ih,
        smul_mul_assoc, Matrix.mul_smul, smul_smul, pow_succ']
  funext w
  exact (congrArg Matrix.trace (hword n w)).trans (Matrix.trace_smul _ _)

private theorem twoSiteSpanning_smul (a : ℂ) (ha : a ≠ 0) (P : Fin 2 → Bond)
    (hP : TwoSiteSpanning P) : TwoSiteSpanning (fun i => a • P i) := by
  let V := Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 => (a • P p.1) * (a • P p.2))
  change V = ⊤
  apply top_unique
  rw [← hP]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have hm : (a • P i) * (a • P j) ∈ V := Submodule.subset_span ⟨(i, j), rfl⟩
  have hs := V.smul_mem (a * a)⁻¹ hm
  change P i * P j ∈ V
  simpa only [smul_mul_assoc, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero ha ha),
    one_smul] using hs

/-- The full amplitude vector is nonzero at every length at least two on the
length-two spanning locus. -/
theorem traceWord_ne_zero (P : Fin 2 → Bond) (hP : TwoSiteSpanning P)
    (n : ℕ) (hn : 2 ≤ n) : traceWord 2 2 n P ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro h
  have h10 : (1 : Bond) = 0 := by
    apply trace_separates P hP m
    intro w
    have hw : (wordMatrix P w).trace = 0 := congrFun h w
    simpa [gamma] using hw
  exact one_ne_zero h10

private theorem wordMatrix_smul_algEquiv (φ : Bond ≃ₐ[ℂ] Bond) (z : ℂ)
    (P Q : Fin 2 → Bond) (h : ∀ i, Q i = z • φ (P i)) (n : ℕ) (w : Word n) :
    wordMatrix Q w = z ^ n • φ (wordMatrix P w) := by
  induction n with
  | zero => simp [wordMatrix]
  | succ n ih =>
    rw [← Fin.cons_self_tail w, wordMatrix_cons, wordMatrix_cons, h, ih, map_mul,
      smul_mul_assoc, Matrix.mul_smul, smul_smul, pow_succ']

/-- Mathlib's innerness theorem for endomorphism algebras expressed in bond-matrix coordinates. -/
private theorem algEquiv_conjugation (φ : Bond ≃ₐ[ℂ] Bond) :
    ∃ U V : Bond, U * V = 1 ∧ V * U = 1 ∧ ∀ X, φ X = U * X * V := by
  let M : Bond ≃ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) := Matrix.toLinAlgEquiv'
  obtain ⟨E, hE⟩ := (M.symm.trans (φ.trans M)).eq_linearEquivConjAlgEquiv
  let U := M.symm E.toLinearMap
  let V := M.symm E.symm.toLinearMap
  have hUV : U * V = 1 := by
    rw [← map_mul, ← map_one M.symm]
    congr 1
    exact LinearMap.ext fun x => E.apply_symm_apply x
  have hVU : V * U = 1 := by
    rw [← map_mul, ← map_one M.symm]
    congr 1
    exact LinearMap.ext fun x => E.symm_apply_apply x
  refine ⟨U, V, hUV, hVU, fun X => ?_⟩
  have hX := DFunLike.congr_fun hE (M X)
  have hY : M (φ X) = E.toLinearMap * M X * E.symm.toLinearMap := by
    simpa only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, LinearEquiv.conjAlgEquiv_apply,
      Module.End.mul_eq_comp, LinearMap.comp_assoc] using hX
  apply M.injective
  simp only [hY, map_mul, U, V, AlgEquiv.apply_symm_apply]

private theorem algEquiv_trace_det (φ : Bond ≃ₐ[ℂ] Bond) (X : Bond) :
    (φ X).trace = X.trace ∧ (φ X).det = X.det := by
  obtain ⟨U, V, hUV, hVU, hφ⟩ := algEquiv_conjugation φ
  constructor
  · rw [hφ, Matrix.trace_mul_comm _ V, ← Matrix.mul_assoc, hVU, one_mul]
  · rw [hφ]
    calc
      ((U * X) * V).det = (U * V).det * X.det := by simp only [Matrix.det_mul]; ring
      _ = X.det := by rw [hUV, Matrix.det_one, one_mul]

/-- Equal full trace tensors at length n give a common bond-algebra automorphism
and a scalar whose nth power is one. Both cores have spanning length-two products. -/
theorem core_eq_smul_algEquiv_of_traceWord_eq (P Q : Fin 2 → Bond)
    (hP : TwoSiteSpanning P) (hQ : TwoSiteSpanning Q) (n : ℕ) (hn : 6 ≤ n)
    (h : traceWord 2 2 n P = traceWord 2 2 n Q) :
    ∃ (z : ℂ) (φ : Bond ≃ₐ[ℂ] Bond), z ^ n = 1 ∧ ∀ i, Q i = z • φ (P i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + 2 + (m + 2) := ⟨n - 6, by omega⟩
  have hblocks (u v : Word 2) (w : Word (m + 2)) :
      (wordMatrix P u * wordMatrix P v * wordMatrix P w).trace =
        (wordMatrix Q u * wordMatrix Q v * wordMatrix Q w).trace := by
    have hw := congrFun h (Fin.append (Fin.append u v) w)
    change (wordMatrix P (Fin.append (Fin.append u v) w)).trace =
      (wordMatrix Q (Fin.append (Fin.append u v) w)).trace at hw
    simpa only [wordMatrix_append] using hw
  obtain ⟨S, T, hS, _, hST⟩ :=
    block_equivs (wordMatrix P) (wordMatrix Q) (wordMatrix P) (wordMatrix Q)
      (wordMatrix_span P hP 0) (wordMatrix_span Q hQ 0)
      (wordMatrix_span P hP m) (wordMatrix_span Q hQ m) hblocks
  obtain ⟨c, φ, hc, hφ⟩ := block_multiplication_rigidity S T hST
  have hpair (i j : Fin 2) : Q i * Q j = c • φ (P i * P j) := by
    simpa [wordMatrix, List.ofFn_succ] using (hS ![i, j]).symm.trans (hφ _)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
  have ha₀ : a ≠ 0 := by
    intro hz
    exact hc (by simpa [hz] using ha.symm)
  let R : Fin 2 → Bond := fun i => a⁻¹ • φ.symm (Q i)
  have hR (i j : Fin 2) : R i * R j = P i * P j := by
    simp only [R, smul_mul_assoc, Matrix.mul_smul, smul_smul, ← map_mul, hpair,
      map_smul, AlgEquiv.symm_apply_apply]
    rw [← mul_assoc, ← pow_two, inv_pow, ha, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨e, _, he⟩ := core_eq_smul_of_products_eq P R hP hR
  have hcore (i : Fin 2) : Q i = (a * e) • φ (P i) := by
    have hi := congrArg φ (he i)
    change φ (a⁻¹ • φ.symm (Q i)) = φ (e • P i) at hi
    simp only [map_smul, AlgEquiv.apply_symm_apply] at hi
    rw [← smul_smul, ← hi, smul_smul, mul_inv_cancel₀ ha₀, one_smul]
  refine ⟨a * e, φ, ?_, hcore⟩
  have ht : traceWord 2 2 (2 + 2 + (m + 2)) Q =
      (a * e) ^ (2 + 2 + (m + 2)) • traceWord 2 2 (2 + 2 + (m + 2)) P := by
    funext w
    change (wordMatrix Q w).trace = (a * e) ^ _ • (wordMatrix P w).trace
    rw [wordMatrix_smul_algEquiv φ _ P Q hcore, Matrix.trace_smul, (algEquiv_trace_det φ _).1]
  obtain ⟨w, hw⟩ : ∃ w, traceWord 2 2 (2 + 2 + (m + 2)) P w ≠ 0 := by
    by_contra! hz
    exact traceWord_ne_zero P hP _ (by omega) (funext hz)
  exact mul_right_cancel₀ hw (by simpa only [← h, Pi.smul_apply, smul_eq_mul, one_mul]
    using (congrFun ht w).symm)

/-- Proportional full amplitudes recover a single common scalar on the core.
Its nth power equals the scale of the amplitude vector. -/
theorem core_eq_smul_algEquiv_of_traceWord_smul (P Q : Fin 2 → Bond)
    (hP : TwoSiteSpanning P) (hQ : TwoSiteSpanning Q) (n : ℕ) (hn : 6 ≤ n)
    (b : ℂ) (hb : b ≠ 0) (h : traceWord 2 2 n Q = b • traceWord 2 2 n P) :
    ∃ (z : ℂ) (φ : Bond ≃ₐ[ℂ] Bond), z ^ n = b ∧ ∀ i, Q i = z • φ (P i) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq b (show 0 < n by omega)
  have ha₀ : a ≠ 0 := by
    intro hz
    exact hb (by simpa [hz, show n ≠ 0 by omega] using ha.symm)
  have hEq : traceWord 2 2 n (fun i => a • P i) = traceWord 2 2 n Q := by
    rw [traceWord_smul_core, ha, h]
  obtain ⟨z, φ, hz, hφ⟩ := core_eq_smul_algEquiv_of_traceWord_eq _ Q
    (twoSiteSpanning_smul a ha₀ P hP) hQ n hn hEq
  refine ⟨z * a, φ, by rw [mul_pow, hz, one_mul, ha], fun i => ?_⟩
  rw [hφ, map_smul, smul_smul]

/-- The five core invariants scale with weights one, one, two, two and two. -/
def WeightedInvariantEq (P Q : Fin 2 → Bond) (z : ℂ) : Prop :=
  (∀ i, (Q i).trace = z * (P i).trace) ∧
  (∀ i, (Q i).det = z ^ 2 * (P i).det) ∧
  (Q 0 * Q 1).trace = z ^ 2 * (P 0 * P 1).trace

theorem weightedInvariantEq_of_core_eq (P Q : Fin 2 → Bond) (z : ℂ)
    (φ : Bond ≃ₐ[ℂ] Bond) (h : ∀ i, Q i = z • φ (P i)) :
    WeightedInvariantEq P Q z := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rw [h, Matrix.trace_smul, (algEquiv_trace_det φ _).1, smul_eq_mul]
  · rw [h, Matrix.det_smul, (algEquiv_trace_det φ _).2, Fintype.card_fin]
  · rw [h 0, h 1, smul_mul_assoc, Matrix.mul_smul, smul_smul, ← pow_two, ← map_mul,
      Matrix.trace_smul, (algEquiv_trace_det φ _).1, smul_eq_mul]

/-- Exact full amplitudes at length n recover the five invariants up to the weights
of an nth root of unity. -/
theorem weighted_invariants_of_traceWord_eq (P Q : Fin 2 → Bond)
    (hP : TwoSiteSpanning P) (hQ : TwoSiteSpanning Q) (n : ℕ) (hn : 6 ≤ n)
    (h : traceWord 2 2 n P = traceWord 2 2 n Q) :
    ∃ z : ℂ, z ^ n = 1 ∧ WeightedInvariantEq P Q z := by
  obtain ⟨z, φ, hz, hφ⟩ := core_eq_smul_algEquiv_of_traceWord_eq P Q hP hQ n hn h
  exact ⟨z, hz, weightedInvariantEq_of_core_eq P Q z φ hφ⟩

/-- Equal full-state projectors recover the same projective core invariants.
This applies to a core and its antiunitary transform whenever both satisfy length-two spanning. -/
theorem weighted_invariants_of_projector_eq (P Q : Fin 2 → Bond)
    (hP : TwoSiteSpanning P) (hQ : TwoSiteSpanning Q) (n : ℕ) (hn : 6 ≤ n)
    (h : projector (traceWord 2 2 n P) = projector (traceWord 2 2 n Q)) :
    ∃ z : ℂ, z ≠ 0 ∧ WeightedInvariantEq P Q z := by
  obtain ⟨b, hb, hq⟩ := eq_smul_of_projector_eq (traceWord_ne_zero P hP n (by omega)) h
  obtain ⟨z, φ, hz, hφ⟩ := core_eq_smul_algEquiv_of_traceWord_smul P Q hP hQ n hn b hb hq
  have hz₀ : z ≠ 0 := by
    intro he
    apply hb
    simpa [he, show n ≠ 0 by omega] using hz.symm
  exact ⟨z, hz₀, weightedInvariantEq_of_core_eq P Q z φ hφ⟩

end

end D5.S3.Quantum.TensorNetworks.PeriodicMPSFullTraceInversion
