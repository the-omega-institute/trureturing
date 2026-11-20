/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPSAntiunitaryFiber
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPSAntiunitaryFiber
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.PeriodicMPSExchangeSymmetry, lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPSAmbiguityDensity]
   utility: none
   digest: Actual periodic reflections at zero chirality. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.PeriodicMPSExchangeSymmetry
import D5.S3.Quantum.TensorNetworks.PeriodicMPSAmbiguityDensity

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber

open Matrix
open scoped Matrix Kronecker ComplexConjugate
open QubitBlochReflection TwoQubitMarginalReflection
open PeriodicMPSExchangeSymmetry (normalizedMarginal_exchangeSymmetric)
open PeriodicMPSUniformChirality (blochVector blochCorrelation)
open PeriodicMPSParentIntersection (Bond Word wordMatrix wordMatrix_cons TwoSiteSpanning)
open PeriodicMPSUniformAntisymmetricTransfer (conjugateCore)
open PeriodicMPSAmbiguityDensity (changePhysical pairBasis changePhysical_unitary_raw)
open PeriodicMPSTwoSiteAmbiguity (rawTwo)
open PeriodicMPSUniformHardCoreLocalization (normalizedMarginal normalizedMarginal_eq_rawTwo
  actualProjectors twoSiteObservation twoSiteObservation_traceWord)
open PeriodicMPSUniformHardCoreMarginalWitness (pairGram)
open UniformMPSExpectedDimensionRefutation (traceWord)
open PeriodicMPSProjectiveCoordinates (projector projector_scale eq_smul_of_projector_eq)

noncomputable section

abbrev Core := Fin 2 → Bond

/-- The core change uses the same on-site antiunitary at every site. -/
def reflectedCore (v : BlochVector) (A : Core) : Core :=
  changePhysical (reflectionUnitary v) (conjugateCore A)

private theorem twoSiteSpanning_conjugateCore (A : Core) (hA : TwoSiteSpanning A) :
    TwoSiteSpanning (conjugateCore A) := by
  let S := Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 =>
    conjugateCore A p.1 * conjugateCore A p.2)
  have hM (M : Bond) (h : M ∈ Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 =>
      A p.1 * A p.2)) : conjEntries M ∈ S := by
    apply Submodule.span_induction (p := fun M _ => conjEntries M ∈ S) _ _ _ _ h
    · rintro _ ⟨p, rfl⟩
      rw [conjEntries_mul]
      exact Submodule.subset_span ⟨p, rfl⟩
    · have hz : conjEntries (0 : Bond) = 0 := by ext; simp
      rw [hz]; exact S.zero_mem
    · intro M N _ _ hM hN
      have ha : conjEntries (M + N) = conjEntries M + conjEntries N := by
        ext; simp
      rw [ha]
      exact S.add_mem hM hN
    · intro z M _ hM
      have hs : conjEntries (z • M) = conj z • conjEntries M := by
        ext; simp [Matrix.smul_apply, smul_eq_mul, map_mul]
      rw [hs]
      exact S.smul_mem _ hM
  change S = ⊤
  apply top_unique
  intro M _
  simpa only [conjEntries_conjEntries] using
    hM (conjEntries M) (by rw [hA]; exact Submodule.mem_top)

private theorem twoSiteSpanning_changePhysical (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Core) (hA : TwoSiteSpanning A) : TwoSiteSpanning (changePhysical U.val A) := by
  let T := changePhysical U.val A
  let S := Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 => T p.1 * T p.2)
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have he (i : Fin 2) : (∑ j, U.valᴴ i j • T j) = A i := by
    change (∑ j, U.valᴴ i j • ∑ k, U.val j k • A k) = A i
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hu]
    simp [Matrix.one_apply, ite_smul]
  change S = ⊤
  apply top_unique
  rw [← hA]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change A i * A j ∈ S
  rw [← he i, ← he j]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact S.sum_mem (fun k _ => S.sum_mem (fun l _ =>
    S.smul_mem _ (Submodule.subset_span ⟨(l, k), rfl⟩)))

/-- The same reflected core preserves the span of length-two products. -/
theorem twoSiteSpanning_reflectedCore (A : Core) (hA : TwoSiteSpanning A)
    (v : BlochVector) (hv : v ⬝ᵥ v = 1) : TwoSiteSpanning (reflectedCore v A) :=
  twoSiteSpanning_changePhysical ⟨reflectionUnitary v, reflectionUnitary_mem v hv⟩ _
    (twoSiteSpanning_conjugateCore A hA)

/-- Tensor power of the one-site matrix in the computational word basis. -/
def wordTensorPower (U : Bond) (n : ℕ) : Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun w t => ∏ i, U (w i) (t i)

/-- The collective on-site antiunitary on amplitudes in the computational basis. -/
def collectiveReflection (v : BlochVector) {n : ℕ} (ψ : Word n → ℂ) : Word n → ℂ :=
  wordTensorPower (reflectionUnitary v) n *ᵥ (fun w => conj (ψ w))

private theorem wordMatrix_changePhysical (U : Bond) (A : Core) {n : ℕ} (w : Word n) :
    wordMatrix (changePhysical U A) w =
      ∑ t : Word n, wordTensorPower U n w t • wordMatrix A t := by
  classical
  induction n with
  | zero => simp [wordMatrix, wordTensorPower, List.ofFn_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail w, wordMatrix_cons, ih]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
    simp only [changePhysical, Fin.cons_zero, Finset.sum_mul, Finset.mul_sum,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Fin.consEquiv, Equiv.coe_fn_mk,
      wordMatrix_cons, wordTensorPower, Matrix.of_apply, Fin.prod_univ_succ, Fin.cons_succ]
    rw [Finset.sum_comm]
    simp only [mul_comm (U _ _)]

private theorem wordMatrix_conjugateCore (A : Core) {n : ℕ} (w : Word n) :
    wordMatrix (conjugateCore A) w = conjEntries (wordMatrix A w) := by
  induction n with
  | zero =>
    simp [wordMatrix, List.ofFn_zero, conjEntries, Matrix.map_one]
  | succ n ih =>
    rw [← Fin.cons_self_tail w, wordMatrix_cons, wordMatrix_cons, ih, conjEntries_mul]
    rfl

private theorem traceWord_conjugateCore (A : Core) (n : ℕ) (w : Word n) :
    traceWord 2 2 n (conjugateCore A) w = conj (traceWord 2 2 n A w) := by
  change (wordMatrix (conjugateCore A) w).trace = conj (wordMatrix A w).trace
  rw [wordMatrix_conjugateCore]
  simp [Matrix.trace, Matrix.diag_apply]

/-- The reflected amplitudes are represented by an actual uniform bond-two core. -/
theorem traceWord_reflectedCore (v : BlochVector) (A : Core) (n : ℕ) :
    traceWord 2 2 n (reflectedCore v A) =
      collectiveReflection v (traceWord 2 2 n A) := by
  funext w
  change (wordMatrix (changePhysical _ _) w).trace = _
  rw [wordMatrix_changePhysical, Matrix.trace_sum]
  simp only [collectiveReflection, Matrix.mulVec, dotProduct, Matrix.trace_smul,
    smul_eq_mul, ← traceWord_conjugateCore]
  rfl

private theorem wordTensorPower_mul (U V : Bond) (n : ℕ) :
    wordTensorPower (U * V) n = wordTensorPower U n * wordTensorPower V n := by
  ext w t
  simp only [wordTensorPower, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

private theorem wordTensorPower_one (n : ℕ) : wordTensorPower (1 : Bond) n = 1 := by
  ext w t
  by_cases h : w = t
  · subst t
    simp [wordTensorPower]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ t i := by simpa [funext_iff] using h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private theorem wordTensorPower_conjEntries (U : Bond) (n : ℕ) :
    conjEntries (wordTensorPower U n) = wordTensorPower (conjEntries U) n := by
  ext w t
  simp [wordTensorPower, map_prod]

theorem collectiveReflection_involution (v : BlochVector) (hv : v ⬝ᵥ v = 1)
    {n : ℕ} (ψ : Word n → ℂ) :
    collectiveReflection v (collectiveReflection v ψ) = ψ := by
  have h (M : Matrix (Word n) (Word n) ℂ) :
      (fun w => conj ((M *ᵥ (fun w => conj (ψ w))) w)) = conjEntries M *ᵥ ψ := by
    funext w
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [collectiveReflection, collectiveReflection, h, wordTensorPower_conjEntries,
    mulVec_mulVec, ← wordTensorPower_mul, reflectionUnitary_involution v hv,
    wordTensorPower_one, one_mulVec]

theorem collectiveReflection_smul (v : BlochVector) {n : ℕ} (z : ℂ)
    (ψ : Word n → ℂ) :
    collectiveReflection v (z • ψ) = conj z • collectiveReflection v ψ := by
  have h : (fun w => conj ((z • ψ) w)) = conj z • (fun w => conj (ψ w)) := by
    funext w
    simp [Pi.smul_apply, smul_eq_mul, map_mul]
  simp only [collectiveReflection, h, mulVec_smul]

private theorem collectiveReflection_zero (v : BlochVector) (n : ℕ) :
    collectiveReflection v (0 : Word n → ℂ) = 0 := by
  have h : (fun _ : Word n => conj (0 : ℂ)) = 0 := by funext; simp
  rw [collectiveReflection]
  change wordTensorPower _ n *ᵥ (fun _ => conj (0 : ℂ)) = _
  rw [h, mulVec_zero]

theorem traceWord_reflectedCore_ne_zero (v : BlochVector) (hv : v ⬝ᵥ v = 1)
    (A : Core) (n : ℕ) (hA : traceWord 2 2 n A ≠ 0) :
    traceWord 2 2 n (reflectedCore v A) ≠ 0 := by
  rw [traceWord_reflectedCore]
  intro h
  apply hA
  rw [← collectiveReflection_involution v hv (traceWord 2 2 n A), h,
    collectiveReflection_zero]

private theorem normalizedMarginal_conjugateCore (A : Core) (m : ℕ) :
    normalizedMarginal m (conjugateCore A) = conjEntries (normalizedMarginal m A) := by
  have h : pairGram (traceWord 2 2 (2 + m) (conjugateCore A)) =
      conjEntries (pairGram (traceWord 2 2 (2 + m) A)) := by
    ext p q
    simp [pairGram, traceWord_conjugateCore, map_sum, map_mul]
  rw [normalizedMarginal, normalizedMarginal, h]
  have ht (M : Density) : (conjEntries M).trace.re = M.trace.re := by
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [ht]
  ext p q
  simp [Complex.real_smul, map_mul]

private theorem pairBasis_eq_kronecker (U : Bond) : pairBasis U = U ⊗ₖ U := rfl

private theorem normalizedMarginal_changePhysical (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Core) (k : ℕ) :
    normalizedMarginal (k + 2) (changePhysical U.val A) =
      pairBasis U.val * normalizedMarginal (k + 2) A * (pairBasis U.val)ᴴ := by
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hP : (pairBasis U.val)ᴴ * pairBasis U.val = 1 := by
    rw [pairBasis_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU,
      Matrix.one_kronecker_one]
  have ht : (pairBasis U.val * rawTwo A k * (pairBasis U.val)ᴴ).trace = (rawTwo A k).trace := by
    rw [Matrix.trace_mul_cycle, hP, Matrix.one_mul]
  simp only [normalizedMarginal_eq_rawTwo, changePhysical_unitary_raw, ht,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Physical covariance for the normalized literal partial trace. The
parameter `k` gives a ring of length `k + 4`. -/
theorem normalizedMarginal_reflectedCore (v : BlochVector) (hv : v ⬝ᵥ v = 1)
    (A : Core) (k : ℕ) :
    normalizedMarginal (k + 2) (reflectedCore v A) =
      reflectMarginal v (normalizedMarginal (k + 2) A) := by
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨reflectionUnitary v, reflectionUnitary_mem v hv⟩
  change normalizedMarginal _ (changePhysical U.val (conjugateCore A)) = _
  rw [normalizedMarginal_changePhysical, normalizedMarginal_conjugateCore, pairBasis_eq_kronecker]
  rfl

private theorem normalizedMarginal_hermitian (A : Core) (k : ℕ) :
    (normalizedMarginal (k + 2) A).IsHermitian := by
  change (normalizedMarginal (k + 2) A)ᴴ = _
  rw [normalizedMarginal_eq_rawTwo]
  simp [Matrix.conjTranspose_smul, rawTwo, Matrix.conjTranspose_mul]

/-- A uniform actual-MPS lift of the determinant-zero observation symmetry. -/
theorem exists_reflectedCore_of_det_zero (A : Core) (k : ℕ)
    (hdet : (krylovMatrix (blochVector (normalizedMarginal (k + 2) A))
      (blochCorrelation (normalizedMarginal (k + 2) A))).det = 0) :
    let ρ := normalizedMarginal (k + 2) A
    ∃ v : BlochVector, v ⬝ᵥ v = 1 ∧
      reflection v *ᵥ blochVector ρ = blochVector ρ ∧
      reflection v * blochCorrelation ρ * (reflection v)ᵀ = blochCorrelation ρ ∧
      normalizedMarginal (k + 2) (reflectedCore v A) = ρ := by
  obtain ⟨v, hv, hρ, hr, hc⟩ := exists_reflection_of_det_zero _
    (normalizedMarginal_hermitian A k) (normalizedMarginal_exchangeSymmetric A _) hdet
  exact ⟨v, hv, hr, hc, (normalizedMarginal_reflectedCore v hv A k).trans hρ⟩

/-- The projectively fixed rays are exactly the nonzero amplitude vectors
satisfying the displayed antiunitary eigenvector equation. -/
theorem projector_collectiveReflection_eq_iff (v : BlochVector) {n : ℕ}
    {ψ : Word n → ℂ} (hψ : ψ ≠ 0) :
    projector (collectiveReflection v ψ) = projector ψ ↔
      ∃ z : ℂ, z ≠ 0 ∧ collectiveReflection v ψ = z • ψ := by
  constructor
  · intro h
    exact eq_smul_of_projector_eq hψ h.symm
  · rintro ⟨z, hz, h⟩
    rw [h, projector_scale _ hz]

/-- For a nonzero vector, the scalar in the projective fixed-point equation
has unit norm. -/
theorem projector_collectiveReflection_eq_iff_phase (v : BlochVector) (hv : v ⬝ᵥ v = 1)
    {n : ℕ} {ψ : Word n → ℂ} (hψ : ψ ≠ 0) :
    projector (collectiveReflection v ψ) = projector ψ ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ collectiveReflection v ψ = z • ψ := by
  rw [projector_collectiveReflection_eq_iff v hψ]
  constructor
  · rintro ⟨z, _, h⟩
    have hscale : ψ = (conj z * z) • ψ := calc
      ψ = collectiveReflection v (collectiveReflection v ψ) :=
        (collectiveReflection_involution v hv ψ).symm
      _ = collectiveReflection v (z • ψ) := congrArg (collectiveReflection v) h
      _ = (conj z * z) • ψ := by rw [collectiveReflection_smul, h, smul_smul]
    have hunit : conj z * z = 1 :=
      smul_left_injective ℂ hψ (hscale.symm.trans (one_smul ℂ ψ).symm)
    have hn : ‖z‖ ^ 2 = 1 := by
      simpa [norm_mul, pow_two] using congrArg norm hunit
    exact ⟨z, by nlinarith [norm_nonneg z], h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, by intro he; simp [he] at hz, h⟩

/-- Any marginal-preserving unit normal produces two distinct points of the
actual projector fiber unless the target satisfies the projective fixed-point
equation for that normal. -/
theorem actual_fiber_collision_of_not_fixed (A : Core) (k : ℕ) (v : BlochVector)
    (hv : v ⬝ᵥ v = 1) (hA : traceWord 2 2 (2 + (k + 2)) A ≠ 0)
    (hρ : reflectMarginal v (normalizedMarginal (k + 2) A) = normalizedMarginal (k + 2) A)
    (hne : ¬ ∃ z : ℂ, z ≠ 0 ∧ collectiveReflection v (traceWord 2 2 (2 + (k + 2)) A) =
      z • traceWord 2 2 (2 + (k + 2)) A) :
    let P := projector (traceWord 2 2 (2 + (k + 2)) A)
    let Q := projector (traceWord 2 2 (2 + (k + 2)) (reflectedCore v A))
    P ∈ actualProjectors (k + 2) ∧ Q ∈ actualProjectors (k + 2) ∧ Q ≠ P ∧
      twoSiteObservation (k + 2) Q = twoSiteObservation (k + 2) P := by
  refine ⟨⟨A, hA, rfl⟩, ⟨reflectedCore v A, traceWord_reflectedCore_ne_zero v hv A _ hA, rfl⟩,
    ?_, ?_⟩
  · rw [traceWord_reflectedCore]
    exact fun h => hne ((projector_collectiveReflection_eq_iff v hA).mp h)
  · rw [twoSiteObservation_traceWord, twoSiteObservation_traceWord,
      normalizedMarginal_reflectedCore v hv A, hρ]

/-- A singleton actual fiber forces the target to satisfy the fixed-ray equation
for every collective reflection preserving its observed marginal. -/
theorem fixed_of_unique_actual_fiber (A : Core) (k : ℕ) (v : BlochVector)
    (hv : v ⬝ᵥ v = 1) (hA : traceWord 2 2 (2 + (k + 2)) A ≠ 0)
    (hρ : reflectMarginal v (normalizedMarginal (k + 2) A) = normalizedMarginal (k + 2) A)
    (hunique : ∀ Q ∈ actualProjectors (k + 2),
      twoSiteObservation (k + 2) Q =
        twoSiteObservation (k + 2) (projector (traceWord 2 2 (2 + (k + 2)) A)) →
      Q = projector (traceWord 2 2 (2 + (k + 2)) A)) :
    ∃ z : ℂ, z ≠ 0 ∧ collectiveReflection v (traceWord 2 2 (2 + (k + 2)) A) =
      z • traceWord 2 2 (2 + (k + 2)) A := by
  apply (projector_collectiveReflection_eq_iff v hA).mp
  rw [← traceWord_reflectedCore]
  apply hunique
  · exact ⟨reflectedCore v A, traceWord_reflectedCore_ne_zero v hv A _ hA, rfl⟩
  · rw [twoSiteObservation_traceWord, twoSiteObservation_traceWord,
      normalizedMarginal_reflectedCore v hv A, hρ]

/-- At every length `k + 4`, vanishing of the literal determinant gives a
uniformly represented reflection partner. Its ray lies in the actual
observation fiber, and it coincides with the target ray exactly when the
collective antiunitary fixes the target up to phase. -/
theorem actual_reflection_fiber_of_det_zero (A : Core) (k : ℕ)
    (hA : traceWord 2 2 (2 + (k + 2)) A ≠ 0)
    (hdet : (krylovMatrix (blochVector (normalizedMarginal (k + 2) A))
      (blochCorrelation (normalizedMarginal (k + 2) A))).det = 0) :
    let ρ := normalizedMarginal (k + 2) A
    let ψ := traceWord 2 2 (2 + (k + 2)) A
    ∃ v : BlochVector, v ⬝ᵥ v = 1 ∧
      reflection v *ᵥ blochVector ρ = blochVector ρ ∧
      reflection v * blochCorrelation ρ * (reflection v)ᵀ = blochCorrelation ρ ∧
      let Q := projector (traceWord 2 2 (2 + (k + 2)) (reflectedCore v A))
      Q ∈ actualProjectors (k + 2) ∧ twoSiteObservation (k + 2) Q = ρ ∧
        (Q = projector ψ ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ collectiveReflection v ψ = z • ψ) := by
  obtain ⟨v, hv, hr, hc, hρ⟩ := exists_reflectedCore_of_det_zero A k hdet
  refine ⟨v, hv, hr, hc, ⟨reflectedCore v A, traceWord_reflectedCore_ne_zero v hv A _ hA, rfl⟩,
    ?_, ?_⟩
  · rw [twoSiteObservation_traceWord, hρ]
  · rw [traceWord_reflectedCore]
    exact projector_collectiveReflection_eq_iff_phase v hv hA

end
end D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber
