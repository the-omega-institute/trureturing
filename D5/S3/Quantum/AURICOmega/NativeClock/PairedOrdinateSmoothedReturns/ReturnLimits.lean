/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/ReturnLimits
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered Bell and twelve-ray return limits for the signed prime-clock protocol. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.SignedBinLaw
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayInstruments

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnGaps

open Matrix Filter D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BlockTraceIdentities (return_identities)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockBlocks D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockLaw D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnCoefficients D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient Zeta23
open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns (bellReturn)
open scoped Topology

private noncomputable def leftBlock (M : ℕ) (H : ℝ) : Matrix Axes Axes ℝ :=
  marginalMatrix (fun a => probabilityMoment 2 3 M a 0 H)

private noncomputable def rightBlock (M : ℕ) (H : ℝ) : Matrix Axes Axes ℝ :=
  marginalMatrix (fun b => probabilityMoment 2 3 M 0 b H)

private noncomputable def jointBlock (M : ℕ) (H : ℝ) : Matrix Correlation Correlation ℝ :=
  correlationMatrix (fun a b => probabilityMoment 2 3 M a b H)

/-- The Bell return gap from one step to two independent steps. -/
noncomputable def bellGap (M : ℕ) (H : ℝ) : ℝ :=
  let L := leftBlock M H
  let R := rightBlock M H
  let K := jointBlock M H
  bellReturn 16 (L*L) (R*R) (K*K) - bellReturn 16 L R K

/-- The uniform twelve-ray return gap from one step to two independent steps. -/
noncomputable def realGap (M : ℕ) (H : ℝ) : ℝ :=
  let K := jointBlock M H
  (1/4 + (K*K).trace/12) - (1/4 + K.trace/12)

private theorem marginal_trace_zero (m : Fin 8 → ℝ) : (marginalMatrix m).trace = 0 := by
  simp [Matrix.trace, marginalMatrix]

private theorem correlation_trace_zero (m : Fin 8 → Fin 8 → ℝ) :
    (correlationMatrix m).trace = 0 := by
  simp [Matrix.trace, correlationMatrix]

/-- Independent second steps square the actual physical channel. The one-step
baselines and two gaps are read from its symmetric traceless blocks. -/
theorem actual_return_identities (M : ℕ) (H : ℝ) :
    let L := leftBlock M H
    let R := rightBlock M H
    let K := jointBlock M H
    bellReturn 16 L R K = 1/16 ∧ 1/4 + K.trace/12 = 1/4 ∧
    bellGap M H = (frobeniusSquared L + frobeniusSquared R + frobeniusSquared K)/16 ∧
    realGap M H = frobeniusSquared K/12 := by
  let T := D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates.pairedAction (jointWeight 2 3 M H)
  have sym : Tᵀ = T :=
    D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates.pairedAction_symmetric _
  have left := (actual_operator_blocks M H).1
  have right := (actual_operator_blocks M H).2.1
  have joint := (actual_operator_blocks M H).2.2
  have pull {ι : Type} (A : Matrix ι ι ℝ) (f : ι → D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates.Coordinate)
      (hf : ∀ i j, T (f i) (f j) = A i j) : Aᵀ = A := by
    ext i j
    simp only [transpose_apply]
    rw [← hf j i, ← hf i j]
    exact congrFun (congrFun sym (f i)) (f j)
  exact return_identities (leftBlock M H) (rightBlock M H) (jointBlock M H)
    (pull _ (fun i : Axes => (i.succ,0)) left)
    (pull _ (fun i : Axes => (0,i.succ)) right)
    (pull _ _ joint)
    (marginal_trace_zero _) (marginal_trace_zero _) (correlation_trace_zero _)

/-- Taking height first and smoothing second gives the physical Bell coefficient
and the vanishing coefficient for the twelve-ray return. -/
theorem actual_scaled_return_limits :
    ((∀ M, Tendsto (fun H => ((count H : ℝ)/H)^2 * bellGap M H) atTop (𝓝 (fixedDegreeBell M))) ∧
      Tendsto fixedDegreeBell atTop (𝓝 quadraticLandauCoefficient)) ∧
    (∀ M, Tendsto (fun H => ((count H : ℝ)/H)^2 * realGap M H) atTop (𝓝 0)) := by
  obtain ⟨⟨height, smooth⟩, ray⟩ := actual_return_coefficients
  exact ⟨⟨fun M => (height M).congr' (by
    filter_upwards with H
    rw [(actual_return_identities M H).2.2.1]
    exact (actual_squared_height_factor M H).1), smooth⟩,
    fun M => (ray M).congr' (by
      filter_upwards with H
      rw [(actual_return_identities M H).2.2.2]
      exact (actual_squared_height_factor M H).2)⟩

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnGaps

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.MeasuredLimits

open Matrix Filter D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockLaw
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockBlocks D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnGaps
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TwoUseReturns D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OneUseRayReturns D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient Zeta23
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnCoefficients (fixedDegreeBell)
open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open scoped Topology

/-- Bell and uniform twelve-ray gaps measured in the physical matrix-unit basis. -/
noncomputable def measuredGaps (M : ℕ) (H : ℝ) : ℝ × ℝ :=
  let C := physicalPairedChannel (jointWeight 2 3 M H)
  (((C*C).trace - C.trace)/16,
    ((∑ q : Fin 12, physicalRayReturn (C*C) q) - ∑ q : Fin 12, physicalRayReturn C q)/12)

private theorem trace_at_coordinates (A : Matrix (Fin 9) (Fin 9) ℝ) :
    (A.submatrix (finProdFinEquiv (m := 3) (n := 3)) finProdFinEquiv).trace = A.trace := by
  simpa [Matrix.trace] using Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 3))
    (fun i => A i i)

theorem measured_gaps_eq (M : ℕ) (H : ℝ) :
    measuredGaps M H = (bellGap M H, realGap M H) := by
  by_cases empty : count H = 0
  · have weights : jointWeight 2 3 M H = fun _ => 0 := by
      funext k
      simp [jointWeight, empty]
    have moments (a b : Fin 8) : probabilityMoment 2 3 M a b H = 0 := by
      simp [probabilityMoment, empty]
    have channel : physicalPairedChannel (jointWeight 2 3 M H) = 0 := by
      simp [physicalPairedChannel, weights]
    have marginalZero : marginalMatrix (fun _ => 0) = 0 := by
      ext i j
      simp [marginalMatrix]
    have correlationZero : correlationMatrix (fun _ _ => 0) = 0 := by
      ext i j
      simp [correlationMatrix]
    simp [measuredGaps, channel, physicalRayReturn, bellGap, realGap, leftBlock, rightBlock,
      jointBlock, moments, marginalZero, correlationZero,
      D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns.bellReturn]
  have hc : count H ≠ 0 := empty
  let w := jointWeight 2 3 M H
  let T := pairedAction w
  let C := physicalPairedChannel w
  let L := marginalMatrix (fun a => probabilityMoment 2 3 M a 0 H)
  let R := marginalMatrix (fun b => probabilityMoment 2 3 M 0 b H)
  let K := correlationMatrix (fun a b => probabilityMoment 2 3 M a b H)
  let e := finProdFinEquiv (m := 3) (n := 3)
  let S := K.submatrix e e
  have norm : (∑ key, w key) = 1 := jointWeight_unit_mass 2 3 M H hc
  have ⟨hl, hr, hk⟩ := actual_operator_blocks M H
  have left : (fun (i j : Fin 3) => T (i.succ,0) (j.succ,0)) = L := funext fun i => funext (hl i)
  have right : (fun (i j : Fin 3) => T (0,i.succ) (0,j.succ)) = R := funext fun i => funext (hr i)
  have joint (i j : JointAxis) : T (i.1.succ,i.2.succ) (j.1.succ,j.2.succ) = S i j := by
    have h := hk (e i) (e j)
    have co (k : JointAxis) :
        ((⟨(e k).val / 3, by omega⟩ : Fin 3),(⟨(e k).val % 3, by omega⟩ : Fin 3)) = k :=
      e.symm_apply_apply k
    change T ((⟨(e i).val / 3, by omega⟩ : Fin 3).succ,
      (⟨(e i).val % 3, by omega⟩ : Fin 3).succ)
      ((⟨(e j).val / 3, by omega⟩ : Fin 3).succ,
      (⟨(e j).val % 3, by omega⟩ : Fin 3).succ) = S i j at h
    rw [show (⟨(e i).val / 3, by omega⟩ : Fin 3) = i.1 from congrArg Prod.fst (co i),
        show (⟨(e i).val % 3, by omega⟩ : Fin 3) = i.2 from congrArg Prod.snd (co i),
        show (⟨(e j).val / 3, by omega⟩ : Fin 3) = j.1 from congrArg Prod.fst (co j),
        show (⟨(e j).val % 3, by omega⟩ : Fin 3) = j.2 from congrArg Prod.snd (co j)] at h
    exact h
  have joinEq : (fun (i j : JointAxis) => T (i.1.succ,i.2.succ) (j.1.succ,j.2.succ)) = S :=
    funext fun i => funext (joint i)
  have traceS : S.trace = K.trace := trace_at_coordinates K
  have traceSq : (S*S).trace = (K*K).trace := by
    change (K.submatrix e e * K.submatrix e e).trace = (K*K).trace
    have mul := Matrix.submatrix_mul_equiv K K e e e
    rw [mul]
    exact trace_at_coordinates (K*K)
  have ⟨b1,b2,r2⟩ := paired_two_step_returns w norm
  have r1 := physical_mean_same_ray w norm
  change C.trace/16 = 1/16 at b1
  let PL : Matrix (Fin 3) (Fin 3) ℝ := fun i j => T (i.succ,0) (j.succ,0)
  let PR : Matrix (Fin 3) (Fin 3) ℝ := fun i j => T (0,i.succ) (0,j.succ)
  let PK : Matrix JointAxis JointAxis ℝ := fun i j => T (i.1.succ,i.2.succ) (j.1.succ,j.2.succ)
  change PL = L at left
  change PR = R at right
  change PK = S at joinEq
  change (C*C).trace/16 = (1 + (PL*PL).trace + (PR*PR).trace + (PK*PK).trace)/16 at b2
  rw [left, right, joinEq, traceSq] at b2
  change (∑ q : Fin 12, physicalRayReturn (C*C) q)/12 = 1/4 + (PK*PK).trace/12 at r2
  rw [joinEq, traceSq] at r2
  change (∑ q : Fin 12, physicalRayReturn C q)/12 = 1/4 + PK.trace/12 at r1
  rw [joinEq, traceS] at r1
  have baseBell := (actual_return_identities M H).1
  apply Prod.ext
  · change ((C*C).trace - C.trace)/16 = bellGap M H
    change ((C*C).trace - C.trace)/16 = D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns.bellReturn 16 (L*L) (R*R) (K*K) -
      D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns.bellReturn 16 L R K
    change D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns.bellReturn 16 L R K = _ at baseBell
    rw [baseBell]
    unfold D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns.bellReturn
    norm_num
    linarith
  · change ((∑ q : Fin 12, physicalRayReturn (C*C) q) -
      ∑ q : Fin 12, physicalRayReturn C q)/12 = realGap M H
    change _ = (1/4 + (K*K).trace/12) - (1/4 + K.trace/12)
    linarith

/-- The ordered limits apply to the Bell and twelve-ray gaps of the physical channel
in standard matrix-unit coordinates. -/
theorem physical_measured_gap_ordered_limits :
    ((∀ M, Tendsto (fun H => ((count H : ℝ)/H)^2 * (measuredGaps M H).1)
        atTop (𝓝 (fixedDegreeBell M))) ∧
      Tendsto fixedDegreeBell atTop (𝓝 quadraticLandauCoefficient)) ∧
    (∀ M, Tendsto (fun H => ((count H : ℝ)/H)^2 * (measuredGaps M H).2) atTop (𝓝 0)) := by
  obtain ⟨⟨height, smooth⟩, real⟩ := actual_scaled_return_limits
  refine ⟨⟨fun M => (height M).congr' ?_, smooth⟩, fun M => (real M).congr' ?_⟩
  · filter_upwards with H
    rw [measured_gaps_eq M H]
  · filter_upwards with H
    rw [measured_gaps_eq M H]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.MeasuredLimits

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.SignedReturnLimits

open Filter Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.MeasuredLimits D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.SignedPrimeClockProtocol
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockLaw D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnCoefficients (fixedDegreeBell)
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero ordinate)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder (positiveCutoff)
open Zeta23
open scoped Topology

/-- The channel formed by a fair common choice of sign at each zero, followed
by independent Fejér randomization on the two prime clocks. -/
noncomputable def signedPrimeClockChannel (M : ℕ) (H : ℝ) : Matrix Coordinate Coordinate ℝ :=
  (1 / (count H : ℝ)) • ∑ z ∈ positiveCutoff riemannHypothesis H,
    (zeroMult z.val : ℝ) • ((1 / 2 : ℝ) •
      (conditionalChannel 2 3 M (ordinate z) + conditionalChannel 2 3 M (-ordinate z)))

/-- The observable increments for two independent steps of the same physical protocol. -/
noncomputable def signedPrimeClockReturns (M : ℕ) (H : ℝ) : ℝ × ℝ :=
  let C := signedPrimeClockChannel M H
  (((C*C).trace - C.trace)/16,
    ((∑ q : Fin 12, physicalRayReturn (C*C) q) - ∑ q : Fin 12, physicalRayReturn C q)/12)

private theorem returns_eq (M : ℕ) (H : ℝ) :
    signedPrimeClockReturns M H = measuredGaps M H := by
  unfold signedPrimeClockReturns signedPrimeClockChannel measuredGaps
  rw [← physical_channel_eq_signed_protocol]

/-- After multiplying the Bell and real-ray return increments by the squared
count-to-height ratio, take the height limit at fixed smoothing order. The
real-ray increment then vanishes and the Bell limit converges as the smoothing
order increases. -/
theorem signed_protocol_ordered_limits :
    ((∀ M, Tendsto (fun H => ((count H : ℝ)/H)^2 * (signedPrimeClockReturns M H).1)
        atTop (𝓝 (fixedDegreeBell M))) ∧
      Tendsto fixedDegreeBell atTop (𝓝 quadraticLandauCoefficient)) ∧
    (∀ M, Tendsto (fun H => ((count H : ℝ)/H)^2 * (signedPrimeClockReturns M H).2)
      atTop (𝓝 0)) := by
  simpa only [returns_eq] using physical_measured_gap_ordered_limits

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.SignedReturnLimits
