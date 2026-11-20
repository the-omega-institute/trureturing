/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreRotatedCollisions
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreRotatedCollisions
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreMovingAxis]
   utility: none
   digest: Seven real parameters of actual colliding rays. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreMovingAxis

/-! A two-parameter rotation of the real-marginal slice, with a decoder from
the observed reflection line followed by the full-projector decoder. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity

open Matrix Set Filter
open scoped Matrix Kronecker Topology ComplexConjugate
open PeriodicMPSUniformHardCoreFirstJet (cores witness)
open PeriodicMPSUniformHardCoreLocalization
open PeriodicMPSProjectiveCoordinates (projector outer mass)
open PeriodicMPSParentIntersection (Bond Word wordMatrix)
open PeriodicMPSAmbiguityDensity (changePhysical pairBasis)
open PeriodicMPSAntiunitaryFiber (wordTensorPower)
open UniformMPSExpectedDimensionRefutation (traceWord)
open PeriodicMPSUniformChirality (blochVector blochCorrelation)
open QubitBlochReflection TwoQubitMarginalReflection

open private normalizedMarginal_changePhysical normalizedMarginal_conjugateCore wordMatrix_changePhysical
  wordTensorPower_one wordTensorPower_mul from
  D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber

noncomputable section

abbrev Tilt := ℝ × ℝ
abbrev MovingParameter := Parameter × Tilt

private def tiltSq (t : Tilt) : ℝ := t.1^2 + t.2^2

private theorem tiltDen_pos (t : Tilt) : 0 < 1 + tiltSq t := by
  unfold tiltSq
  positivity

/-- A unit normal in stereographic coordinates around the computational reflection axis. -/
def tiltNormal (t : Tilt) : BlochVector :=
  ![2 * t.1 / (1 + tiltSq t), (1 - tiltSq t) / (1 + tiltSq t), 2 * t.2 / (1 + tiltSq t)]

theorem tiltNormal_unit (t : Tilt) : tiltNormal t ⬝ᵥ tiltNormal t = 1 := by
  have hd := (tiltDen_pos t).ne'
  rw [dotProduct, Fin.sum_univ_three]
  change (2 * t.1 / (1 + tiltSq t)) * (2 * t.1 / (1 + tiltSq t)) +
    ((1 - tiltSq t) / (1 + tiltSq t)) * ((1 - tiltSq t) / (1 + tiltSq t)) +
    (2 * t.2 / (1 + tiltSq t)) * (2 * t.2 / (1 + tiltSq t)) = 1
  field_simp
  unfold tiltSq
  ring

theorem tiltNormal_middle_pos (t : Tilt) (ht : tiltSq t < 1) : 0 < tiltNormal t 1 :=
  div_pos (sub_pos.mpr ht) (tiltDen_pos t)

/-- A symmetric unitary taking the computational reflection plane to the chosen plane. -/
def tiltUnitary (t : Tilt) : Bond :=
  let a := (t.1 : ℂ) * Complex.I
  let b := (t.2 : ℂ) * Complex.I
  (Real.sqrt (1 + tiltSq t))⁻¹ • !![1 + a, -b; -b, 1 - a]

theorem tiltUnitary_zero : tiltUnitary 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltUnitary, tiltSq]

private theorem continuous_tiltUnitary : Continuous tiltUnitary := by
  have hd : Continuous (fun t => 1 + tiltSq t) := by unfold tiltSq; fun_prop
  have hc : Continuous (fun t => (Real.sqrt (1 + tiltSq t))⁻¹) :=
    (Real.continuous_sqrt.comp hd).inv₀ fun t => (Real.sqrt_pos.2 (tiltDen_pos t)).ne'
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [tiltUnitary, Matrix.smul_apply] <;> fun_prop

private theorem tiltUnitary_transpose (t : Tilt) : (tiltUnitary t)ᵀ = tiltUnitary t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem tiltScale (t : Tilt) :
    ((Real.sqrt (1 + tiltSq t))⁻¹)^2 = (1 + tiltSq t)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (tiltDen_pos t).le]

set_option maxHeartbeats 1200000 in
private theorem tiltUnitary_mem (t : Tilt) : tiltUnitary t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.2
  have hd := (tiltDen_pos t).ne'
  have hs : ((Real.sqrt (1 + tiltSq t))⁻¹)^2 * (1 + tiltSq t) = 1 := by
    rw [tiltScale, inv_mul_cancel₀ hd]
  simp only [tiltSq] at hs
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [tiltUnitary, tiltSq, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.real_smul, Complex.mul_re] <;>
    first | linear_combination hs | ring

set_option maxHeartbeats 1200000 in
private theorem reflectionUnitary_tilt (t : Tilt) :
    reflectionUnitary (tiltNormal t) = (-Complex.I) • (tiltUnitary t * (tiltUnitary t)ᵀ) := by
  rw [tiltUnitary_transpose]
  let α := (Real.sqrt (1 + tiltSq t))⁻¹
  let K : Bond := !![1 + (t.1 : ℂ) * Complex.I, -((t.2 : ℂ) * Complex.I);
      -((t.2 : ℂ) * Complex.I), 1 - (t.1 : ℂ) * Complex.I]
  have hU : tiltUnitary t = α • K := rfl
  have hs : α^2 = (1 + tiltSq t)⁻¹ := tiltScale t
  rw [hU, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [reflectionUnitary, tiltNormal, K,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, div_eq_mul_inv,
      -Complex.ofReal_inv] <;>
    simp only [tiltSq] <;> ring

private def actMarginal (U : Bond) (ρ : Density) : Density :=
  (U ⊗ₖ U) * ρ * (U ⊗ₖ U)ᴴ

private theorem actMarginal_mul (U V : Bond) (ρ : Density) :
    actMarginal U (actMarginal V ρ) = actMarginal (U * V) ρ := by
  simp only [actMarginal, Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem actMarginal_one (ρ : Density) : actMarginal 1 ρ = ρ := by
  simp [actMarginal]

private theorem conj_actMarginal (U : Bond) (ρ : Density) :
    conjEntries (actMarginal U ρ) = actMarginal (conjEntries U) (conjEntries ρ) := by
  have hk : conjEntries (U ⊗ₖ U) = conjEntries U ⊗ₖ conjEntries U := by
    ext p q
    simp [Matrix.kroneckerMap_apply, map_mul]
  have ha : conjEntries ((U ⊗ₖ U)ᴴ) = (conjEntries (U ⊗ₖ U))ᴴ := by
    ext p q
    simp [Matrix.conjTranspose_apply]
  simp only [actMarginal, conjEntries_mul, ha, hk]

private theorem actMarginal_phase (U : Bond) (ρ : Density) :
    actMarginal ((-Complex.I) • U) ρ = actMarginal U ρ := by
  have hk : (((-Complex.I) • U) ⊗ₖ ((-Complex.I) • U)) = -(U ⊗ₖ U) := by
    ext p q
    simp [Matrix.kroneckerMap_apply, smul_eq_mul]
    linear_combination (Complex.I_mul_I) * (U p.1 q.1 * U p.2 q.2)
  unfold actMarginal
  rw [hk]
  simp

theorem tilt_reflectMarginal (t : Tilt) (ρ : Density) (hρ : conjEntries ρ = ρ) :
    reflectMarginal (tiltNormal t) (actMarginal (tiltUnitary t) ρ) =
      actMarginal (tiltUnitary t) ρ := by
  let U := tiltUnitary t
  have hU : Uᵀ * conjEntries U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (tiltUnitary_mem t)
    have he : Uᴴ = conjEntries U := by
      change conjEntries Uᵀ = _
      rw [tiltUnitary_transpose]
    rw [Matrix.star_eq_conjTranspose, he] at h
    change tiltUnitary t * conjEntries U = 1 at h
    change (tiltUnitary t)ᵀ * conjEntries U = 1
    rwa [tiltUnitary_transpose]
  change actMarginal (reflectionUnitary (tiltNormal t)) (conjEntries (actMarginal U ρ)) = _
  rw [reflectionUnitary_tilt, actMarginal_phase, conj_actMarginal, hρ, actMarginal_mul,
    Matrix.mul_assoc, hU, mul_one]

/-- The inverse of the reflection-line ratios on the hemisphere with positive
middle coordinate. -/
def inverseTilt (q : Tilt) : Tilt :=
  let d := 1 + Real.sqrt (1 + q.1^2 + q.2^2)
  (q.1 / d, q.2 / d)

private theorem continuous_inverseTilt : Continuous inverseTilt := by
  have h : ∀ q : Tilt, (1 + Real.sqrt (1 + q.1^2 + q.2^2)) ≠ 0 := by
    intro q
    have hs := Real.sqrt_nonneg (1 + q.1^2 + q.2^2)
    linarith
  have hd : Continuous (fun q : Tilt => 1 + Real.sqrt (1 + q.1^2 + q.2^2)) := by fun_prop
  exact (continuous_fst.div₀ hd h).prodMk (continuous_snd.div₀ hd h)

private theorem inverseTilt_ratio (t : Tilt) (ht : tiltSq t < 1) :
    inverseTilt (tiltNormal t 0 / tiltNormal t 1, tiltNormal t 2 / tiltNormal t 1) = t := by
  have hD := (tiltDen_pos t).ne'
  have hd : 0 < 1 - tiltSq t := sub_pos.mpr ht
  have hx : tiltNormal t 0 / tiltNormal t 1 = 2 * t.1 / (1 - tiltSq t) := by
    change (2 * t.1 / (1 + tiltSq t)) / ((1 - tiltSq t) / (1 + tiltSq t)) = _
    field_simp
  have hy : tiltNormal t 2 / tiltNormal t 1 = 2 * t.2 / (1 - tiltSq t) := by
    change (2 * t.2 / (1 + tiltSq t)) / ((1 - tiltSq t) / (1 + tiltSq t)) = _
    field_simp
  rw [hx, hy]
  have hsq : 1 + (2 * t.1 / (1 - tiltSq t))^2 + (2 * t.2 / (1 - tiltSq t))^2 =
      ((1 + tiltSq t) / (1 - tiltSq t))^2 := by
    field_simp
    unfold tiltSq
    ring
  simp only [inverseTilt, hsq, Real.sqrt_sq (div_nonneg (tiltDen_pos t).le hd.le)]
  apply Prod.ext <;> dsimp
  all_goals
    have hsum : 1 + (1 + tiltSq t) / (1 - tiltSq t) = 2 / (1 - tiltSq t) := by
      field_simp
      ring
    rw [hsum]
    field_simp

private theorem tilt_decodes (t : Tilt) (ht : tiltSq t < 1) (ρ : Density)
    (hρ : conjEntries ρ = ρ) (hm : planeMinor (actMarginal (tiltUnitary t) ρ) ≠ 0) :
    inverseTilt (planeRatios (actMarginal (tiltUnitary t) ρ)) = t := by
  rw [planeRatios_of_reflectMarginal_eq _ (tiltNormal t) (tiltNormal_unit t)
    (tiltNormal_middle_pos t ht).ne' hm (tilt_reflectMarginal t ρ hρ)]
  exact inverseTilt_ratio t ht

private theorem continuous_blochVector (i : Fin 3) :
    Continuous (fun ρ : Density => blochVector ρ i) := by
  simp only [blochVector, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

private theorem continuous_blochProduct (i : Fin 3) :
    Continuous (fun ρ : Density => (blochCorrelation ρ *ᵥ blochVector ρ) i) := by
  have h (j : Fin 3) :
      Continuous (fun ρ : Density => blochCorrelation ρ i j) := by
    simp only [blochCorrelation, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => (h j).mul (continuous_blochVector j)

theorem continuous_planeMinor : Continuous planeMinor :=
  ((continuous_blochVector 0).mul (continuous_blochProduct 2)).sub
    ((continuous_blochVector 2).mul (continuous_blochProduct 0))

theorem continuousAt_planeRatios {ρ : Density} (h : planeMinor ρ ≠ 0) :
    ContinuousAt planeRatios ρ := by
  refine ContinuousAt.prodMk ?_ ?_
  · exact (((continuous_blochVector 2).mul (continuous_blochProduct 1)).sub
      ((continuous_blochVector 1).mul (continuous_blochProduct 2))).continuousAt.div
      continuous_planeMinor.continuousAt h
  · exact (((continuous_blochVector 1).mul (continuous_blochProduct 0)).sub
      ((continuous_blochVector 0).mul (continuous_blochProduct 1))).continuousAt.div
      continuous_planeMinor.continuousAt h

private theorem wordTensorPower_adjoint (U : Bond) (n : ℕ) :
    wordTensorPower Uᴴ n = (wordTensorPower U n)ᴴ := by
  ext v w
  simp [wordTensorPower, Matrix.conjTranspose_apply, star_prod]

private theorem wordTrace_changePhysical (U : Bond) (A : Fin 2 → Bond) (n : ℕ) :
    traceWord 2 2 n (changePhysical U A) = wordTensorPower U n *ᵥ traceWord 2 2 n A := by
  funext w
  change (wordMatrix (changePhysical U A) w).trace = _
  rw [wordMatrix_changePhysical, Matrix.trace_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.trace_smul, smul_eq_mul]
  rfl

/-- Collective unitary conjugation on full projectors, expressed entirely in the
word basis. -/
def actState {s : ℕ} (U : Bond) (P : StateMatrix (s + 2)) : StateMatrix (s + 2) :=
  let W := wordTensorPower U (2 + (s + 2))
  W * P * Wᴴ

private theorem continuous_actState (s : ℕ) :
    Continuous (fun x : Bond × StateMatrix (s + 2) => actState x.1 x.2) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  simp only [actState, Matrix.mul_apply, Matrix.conjTranspose_apply,
    wordTensorPower, Matrix.of_apply]
  fun_prop

private theorem actState_one {s : ℕ} (P : StateMatrix (s + 2)) : actState 1 P = P := by
  simp [actState, wordTensorPower_one]

private theorem actState_unrotate {s : ℕ} (U : Bond) (hU : Uᴴ * U = 1)
    (P : StateMatrix (s + 2)) : actState Uᴴ (actState U P) = P := by
  unfold actState
  simp only [← wordTensorPower_adjoint, Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [← wordTensorPower_mul, hU, wordTensorPower_one, one_mul,
    Matrix.mul_assoc _ (wordTensorPower Uᴴ _) (wordTensorPower U _),
    ← wordTensorPower_mul, hU, wordTensorPower_one, mul_one]

private theorem outer_mulVec {ι : Type*} [Fintype ι] (W : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    outer (W *ᵥ ψ) = W * outer ψ * Wᴴ := by
  have ho (p : ι → ℂ) : outer p = vecMulVec p (fun i => conj (p i)) := rfl
  rw [ho, ho, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have h : (fun i => conj ((W *ᵥ ψ) i)) = (fun i => conj (ψ i)) ᵥ* Wᴴ := by
    funext i
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, map_mul,
      Matrix.conjTranspose_apply, Complex.star_def]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h]

private theorem trace_outer_re {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (outer ψ).trace.re = mass ψ := by
  simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum, outer, Complex.mul_conj, mass]

private theorem actState_projector {s : ℕ} (U : Bond) (hU : Uᴴ * U = 1)
    (ψ : Word (2 + (s + 2)) → ℂ) :
    actState U (projector ψ) = projector (wordTensorPower U (2 + (s + 2)) *ᵥ ψ) := by
  let W := wordTensorPower U (2 + (s + 2))
  have hW : Wᴴ * W = 1 := by
    rw [← wordTensorPower_adjoint, ← wordTensorPower_mul, hU, wordTensorPower_one]
  have hm : mass (W *ᵥ ψ) = mass ψ := by
    rw [← trace_outer_re, outer_mulVec, Matrix.trace_mul_cycle, hW, one_mul, trace_outer_re]
  change W * ((mass ψ)⁻¹ • outer ψ) * Wᴴ = projector (W *ᵥ ψ)
  rw [projector, hm, outer_mulVec, Matrix.mul_smul, Matrix.smul_mul]

private theorem actState_actual {s : ℕ} (U : Bond)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {P : StateMatrix (s + 2)}
    (hP : P ∈ actualProjectors (s + 2)) :
    actState U P ∈ actualProjectors (s + 2) := by
  obtain ⟨A, hA, rfl⟩ := hP
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨changePhysical U A, ?_, ?_⟩
  · change traceWord 2 2 (2 + (s + 2)) (changePhysical U A) ≠ 0
    rw [wordTrace_changePhysical]
    intro h
    apply hA
    have h' := congrArg (fun ψ => wordTensorPower Uᴴ (2 + (s + 2)) *ᵥ ψ) h
    rwa [mulVec_mulVec, ← wordTensorPower_mul, hUU, wordTensorPower_one, one_mulVec,
      mulVec_zero] at h'
  · change projector (traceWord 2 2 (2 + (s + 2)) (changePhysical U A)) = _
    rw [actState_projector U hUU, wordTrace_changePhysical]

private theorem actState_observation {s : ℕ} (U : Bond)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {P : StateMatrix (s + 2)}
    (hP : P ∈ actualProjectors (s + 2)) :
    twoSiteObservation (s + 2) (actState U P) =
      actMarginal U (twoSiteObservation (s + 2) P) := by
  obtain ⟨A, _, rfl⟩ := hP
  rw [actState_projector U (Matrix.mem_unitaryGroup_iff'.mp hU), ← wordTrace_changePhysical,
    twoSiteObservation_traceWord, twoSiteObservation_traceWord,
    normalizedMarginal_changePhysical ⟨U, hU⟩]
  rfl

namespace CollisionChart

variable {s : ℕ} {hs : 3 ≤ s} (C : CollisionChart s hs)

def movingState (p : MovingParameter) : StateMatrix (s + 2) :=
  actState (tiltUnitary p.2) (C.state p.1)

def movingReverse (_chart : CollisionChart s hs) (p : MovingParameter) : MovingParameter :=
  (reverseParameter p.1, p.2)

private theorem continuous_movingReverse :
    Continuous C.movingReverse := by
  unfold movingReverse reverseParameter
  fun_prop

private theorem continuousOn_movingState :
    ContinuousOn C.movingState (C.domain ×ˢ (univ : Set Tilt)) := by
  intro p hp
  have hp₁ : p.1 ∈ C.domain := hp.1
  have hc : ContinuousAt C.state p.1 :=
    (C.continuousOn_state p.1 hp₁).continuousAt (C.isOpen_domain.mem_nhds hp₁)
  let pack : MovingParameter → Bond × StateMatrix (s + 2) :=
    fun q => (tiltUnitary q.2, C.state q.1)
  have hpack : ContinuousAt pack p :=
    ((continuous_tiltUnitary.comp continuous_snd).continuousAt).prodMk
      (hc.comp continuous_fst.continuousAt)
  change ContinuousWithinAt
    ((fun x : Bond × StateMatrix (s + 2) => actState (s := s) x.1 x.2) ∘ pack) _ _
  exact ((continuous_actState s).continuousAt.comp hpack).continuousWithinAt

theorem movingState_base : C.movingState (baseParameter s, 0) = witnessProjector (s + 2) := by
  change actState (tiltUnitary 0) (C.state (baseParameter s)) = _
  rw [tiltUnitary_zero, actState_one, C.state_base]

theorem continuousAt_movingState_base : ContinuousAt C.movingState (baseParameter s, 0) := by
  let B := C.domain ×ˢ (univ : Set Tilt)
  have hb : (baseParameter s, (0 : Tilt)) ∈ B := ⟨C.base_mem, mem_univ _⟩
  exact (C.continuousOn_movingState _ hb).continuousAt
    ((C.isOpen_domain.prod isOpen_univ).mem_nhds hb)

theorem continuousAt_movingPartner_base :
    ContinuousAt (C.movingState ∘ C.movingReverse) (baseParameter s, 0) := by
  have hb : C.movingReverse (baseParameter s, 0) = (baseParameter s, (0 : Tilt)) := by
    simp [movingReverse, reverseParameter, baseParameter]
  rw [Function.comp_def]
  exact C.continuousAt_movingState_base.comp_of_eq C.continuous_movingReverse.continuousAt hb

private theorem observation_real {p : Parameter} (hp : p ∈ C.domain) :
    conjEntries (twoSiteObservation (s + 2) (C.state p)) =
      twoSiteObservation (s + 2) (C.state p) := by
  change conjEntries (twoSiteObservation (s + 2)
    (projector (traceWord 2 2 (2 + (s + 2)) (cores (C.coord p))))) = _
  rw [twoSiteObservation_traceWord, ← normalizedMarginal_conjugateCore, ← cores_conjugate]
  exact (marginal_eq_conjugate_of_odd_zero s (C.coord p)
    (congrArg (Prod.snd ∘ Prod.fst) (C.signed_coordinates hp))).trans
      (twoSiteObservation_traceWord _).symm

def recoverTilt (s : ℕ) (P : StateMatrix (s + 2)) : Tilt :=
  inverseTilt (planeRatios (twoSiteObservation (s + 2) P))

def recoverMoving (P : StateMatrix (s + 2)) : MovingParameter :=
  let t := recoverTilt s P
  (C.recover (actState (tiltUnitary t)ᴴ P), t)

private theorem recoverTilt_movingState {p : MovingParameter} (hp : p.1 ∈ C.domain)
    (ht : tiltSq p.2 < 1)
    (hm : planeMinor (twoSiteObservation (s + 2) (C.movingState p)) ≠ 0) :
    recoverTilt s (C.movingState p) = p.2 := by
  have h := actState_observation (tiltUnitary p.2) (tiltUnitary_mem p.2) (C.state_actual hp)
  change planeMinor (twoSiteObservation (s + 2)
    (actState (tiltUnitary p.2) (C.state p.1))) ≠ 0 at hm
  rw [h] at hm
  unfold recoverTilt movingState
  rw [h]
  exact tilt_decodes p.2 ht _ (C.observation_real hp) hm

private theorem recoverMoving_state {p : MovingParameter} (hp : p.1 ∈ C.domain)
    (ht : tiltSq p.2 < 1)
    (hm : planeMinor (twoSiteObservation (s + 2) (C.movingState p)) ≠ 0) :
    C.recoverMoving (C.movingState p) = p := by
  unfold recoverMoving
  simp only [C.recoverTilt_movingState hp ht hm]
  change (C.recover (actState (tiltUnitary p.2)ᴴ (actState (tiltUnitary p.2) (C.state p.1))), p.2) = p
  rw [actState_unrotate _ (Matrix.mem_unitaryGroup_iff'.mp (tiltUnitary_mem p.2)),
    C.recover_state hp]

private theorem continuousAt_recoverMoving {p : MovingParameter}
    (hp : p.1 ∈ C.domain) (ht : tiltSq p.2 < 1)
    (hm : planeMinor (twoSiteObservation (s + 2) (C.movingState p)) ≠ 0) :
    ContinuousAt C.recoverMoving (C.movingState p) := by
  have hc : ContinuousAt (recoverTilt s) (C.movingState p) :=
    continuous_inverseTilt.continuousAt.comp ((continuousAt_planeRatios hm).comp
      (continuous_twoSiteObservation _).continuousAt)
  have hU : ContinuousAt (fun P => (tiltUnitary (recoverTilt s P))ᴴ) (C.movingState p) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    change ContinuousAt (fun P => conj (tiltUnitary (recoverTilt s P) j i)) (C.movingState p)
    have he : Continuous (fun U : Bond => U j i) :=
      (continuous_apply i).comp (continuous_apply j)
    exact Complex.conjCLE.continuous.continuousAt.comp
      (he.continuousAt.comp (continuous_tiltUnitary.continuousAt.comp hc))
  let pack : StateMatrix (s + 2) → Bond × StateMatrix (s + 2) :=
    fun P => ((tiltUnitary (recoverTilt s P))ᴴ, P)
  have hpack : ContinuousAt pack (C.movingState p) := hU.prodMk continuousAt_id
  let unrotate : StateMatrix (s + 2) → StateMatrix (s + 2) :=
    (fun x : Bond × StateMatrix (s + 2) => actState (s := s) x.1 x.2) ∘ pack
  have hu : ContinuousAt unrotate (C.movingState p) :=
    (continuous_actState s).continuousAt.comp hpack
  have he : unrotate (C.movingState p) = C.state p.1 := by
    change actState (tiltUnitary (recoverTilt s (C.movingState p)))ᴴ (C.movingState p) = _
    rw [C.recoverTilt_movingState hp ht hm, movingState,
      actState_unrotate _ (Matrix.mem_unitaryGroup_iff'.mp (tiltUnitary_mem p.2))]
  have hr : ContinuousAt (C.recover ∘ unrotate) (C.movingState p) :=
    (C.continuousAt_recover hp).comp_of_eq hu he
  exact hr.prodMk hc

end CollisionChart

/-- At each chain length `s + 4 ≥ 7`, the signed collision slice thickens to a
seven-real-parameter chart of actually represented rays. Both branches approach
the hard-core witness. The same adjacent marginal supplies the moving normal,
and the full projector supplies the remaining signed parameters. -/
theorem exists_seven_parameter_actual_collisions (s : ℕ) (hs : 3 ≤ s) :
    ∃ C : CollisionChart s hs, ∃ U : Set MovingParameter,
      IsOpen U ∧ U.Nonempty ∧ (baseParameter s, 0) ∈ closure U ∧
      ContinuousOn C.movingState U ∧ ContinuousOn (C.movingState ∘ C.movingReverse) U ∧
      ∀ p ∈ U,
        C.movingState p ∈ actualProjectors (s + 2) ∧
        C.movingState (C.movingReverse p) ∈ actualProjectors (s + 2) ∧
        C.movingState (C.movingReverse p) ≠ C.movingState p ∧
        twoSiteObservation (s + 2) (C.movingState (C.movingReverse p)) =
          twoSiteObservation (s + 2) (C.movingState p) ∧
        C.recoverMoving (C.movingState p) = p ∧
        C.recoverMoving (C.movingState (C.movingReverse p)) = C.movingReverse p ∧
        ContinuousAt C.recoverMoving (C.movingState p) ∧
        ContinuousAt C.recoverMoving (C.movingState (C.movingReverse p)) := by
  obtain ⟨C⟩ := exists_collisionChart s hs
  let B := C.domain ×ˢ (univ : Set Tilt)
  let b : MovingParameter := (baseParameter s, 0)
  have hb : b ∈ B := ⟨C.base_mem, mem_univ _⟩
  have hBo : IsOpen B := C.isOpen_domain.prod isOpen_univ
  let minor : MovingParameter → ℝ :=
    fun p => planeMinor (twoSiteObservation (s + 2) (C.movingState p))
  have hminor : ContinuousOn minor B :=
    (continuous_planeMinor.comp (continuous_twoSiteObservation _)).continuousOn.comp
      C.continuousOn_movingState (mapsTo_univ _ _)
  have hmb : minor b < 0 := by
    change planeMinor (twoSiteObservation (s + 2) (actState (tiltUnitary 0) (C.state (baseParameter s)))) < 0
    rw [tiltUnitary_zero, actState_one, C.state_base, witnessProjector,
      ← trace_at_witness (2 + (s + 2)) (by omega), twoSiteObservation_traceWord]
    exact witness_planeMinor_neg s hs
  let W : Set MovingParameter := B ∩ minor ⁻¹' Iio 0
  have hWo : IsOpen W := hminor.isOpen_inter_preimage hBo isOpen_Iio
  have hWb : b ∈ W := ⟨hb, hmb⟩
  have hsquare : Continuous (fun p : MovingParameter => tiltSq p.2) := by
    unfold tiltSq
    fun_prop
  let E : Set MovingParameter := W ∩ (fun p : MovingParameter => tiltSq p.2) ⁻¹' Iio 1
  have hEo : IsOpen E := hWo.inter (isOpen_Iio.preimage hsquare)
  have hEb : b ∈ E := ⟨hWb, by simp [b, tiltSq]⟩
  let U : Set MovingParameter := E ∩ (fun p : MovingParameter => p.1.2) ⁻¹' Ioi 0
  have hUo : IsOpen U := hEo.inter (isOpen_Ioi.preimage continuous_fst.snd)
  let γ : ℝ → MovingParameter := fun t => (((baseParameter s).1, t), 0)
  have hγ : Continuous γ := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hlim : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 b) := hγ.continuousAt.continuousWithinAt
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ U := by
    filter_upwards [hlim.eventually (hEo.mem_nhds hEb), self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht, ht'⟩
  have hUne : U.Nonempty := let ⟨t, h⟩ := hmem.exists; ⟨γ t, h⟩
  have hUB : U ⊆ B := fun _ h => h.1.1.1
  have hrevB : MapsTo C.movingReverse U B :=
    fun p hp => ⟨C.reverse_mem _ (hUB hp).1, mem_univ _⟩
  refine ⟨C, U, hUo, hUne, mem_closure_of_tendsto hlim hmem,
    C.continuousOn_movingState.mono hUB,
    C.continuousOn_movingState.comp C.continuous_movingReverse.continuousOn hrevB, ?_⟩
  intro p hp
  have hpD := (hUB hp).1
  have hpR := C.reverse_mem p.1 hpD
  have ht : tiltSq p.2 < 1 := hp.1.2
  have hm : minor p ≠ 0 := (show minor p < 0 from hp.1.1.2).ne
  have heq : twoSiteObservation (s + 2) (C.movingState (C.movingReverse p)) =
      twoSiteObservation (s + 2) (C.movingState p) := by
    unfold CollisionChart.movingState CollisionChart.movingReverse
    rw [actState_observation _ (tiltUnitary_mem _) (C.state_actual hpR),
      actState_observation _ (tiltUnitary_mem _) (C.state_actual hpD), C.same_observation hpD]
  have hmR : minor (C.movingReverse p) ≠ 0 := by
    change planeMinor (twoSiteObservation (s + 2) (C.movingState (C.movingReverse p))) ≠ 0
    rwa [heq]
  have hne : C.movingState (C.movingReverse p) ≠ C.movingState p := by
    intro h
    have hh := congrArg (actState (tiltUnitary p.2)ᴴ) h
    unfold CollisionChart.movingState CollisionChart.movingReverse at hh
    rw [actState_unrotate _ (Matrix.mem_unitaryGroup_iff'.mp (tiltUnitary_mem _)),
      actState_unrotate _ (Matrix.mem_unitaryGroup_iff'.mp (tiltUnitary_mem _))] at hh
    exact C.distinct hpD (ne_of_gt hp.2) hh
  exact ⟨actState_actual _ (tiltUnitary_mem _) (C.state_actual hpD),
    actState_actual _ (tiltUnitary_mem _) (C.state_actual hpR), hne, heq,
    C.recoverMoving_state hpD ht hm, C.recoverMoving_state hpR ht hmR,
    C.continuousAt_recoverMoving hpD ht hm, C.continuousAt_recoverMoving hpR ht hmR⟩

/-- The directly length-indexed statement. Both projector branches extend continuously to the specified base. -/
theorem exists_moving_axis_actual_collision_family (n : ℕ) (hn : 7 ≤ n) :
    ∃ U : Set MovingParameter, ∃ b : MovingParameter,
    ∃ P Q : MovingParameter → StateMatrix (n - 2),
    ∃ recover : StateMatrix (n - 2) → MovingParameter,
      IsOpen U ∧ U.Nonempty ∧ b ∈ closure U ∧
      ContinuousOn P U ∧ ContinuousOn Q U ∧ ContinuousAt P b ∧ ContinuousAt Q b ∧
      P b = witnessProjector (n - 2) ∧ Q b = witnessProjector (n - 2) ∧
      ∀ p ∈ U,
        P p ∈ actualProjectors (n - 2) ∧ Q p ∈ actualProjectors (n - 2) ∧ P p ≠ Q p ∧
        twoSiteObservation (n - 2) (P p) = twoSiteObservation (n - 2) (Q p) ∧
        recover (P p) = p ∧ recover (Q p) = (reverseParameter p.1, p.2) ∧
        ContinuousAt recover (P p) ∧ ContinuousAt recover (Q p) := by
  generalize h : n - 2 = m
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℕ, 3 ≤ s ∧ m = s + 2 := ⟨m - 2, by omega, by omega⟩
  obtain ⟨C, U, hu, hne, hcl, hP, hQ, h⟩ := exists_seven_parameter_actual_collisions s hs
  refine ⟨U, (baseParameter s, 0), C.movingState, C.movingState ∘ C.movingReverse,
    C.recoverMoving, hu, hne, hcl, hP, hQ, C.continuousAt_movingState_base,
    C.continuousAt_movingPartner_base, C.movingState_base, ?_, ?_⟩
  · have hb : C.movingReverse (baseParameter s, 0) = (baseParameter s, (0 : Tilt)) := by
      simp [CollisionChart.movingReverse, reverseParameter, baseParameter]
    exact (congrArg C.movingState hb).trans C.movingState_base
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h p hp
    exact ⟨h1, h2, h3.symm, h4.symm, h5, h6, h7, h8⟩

#print axioms exists_seven_parameter_actual_collisions
#print axioms exists_moving_axis_actual_collision_family

end

end D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity
