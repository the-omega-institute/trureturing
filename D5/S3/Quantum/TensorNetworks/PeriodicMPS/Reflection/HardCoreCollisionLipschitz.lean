/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreCollisionLipschitz
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreCollisionLipschitz
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreRotatedCollisions]
   utility: none
   digest: A Lipschitz decoder on both collision branches. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreRotatedCollisions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Local Lipschitz recovery for the moving-axis ambiguity family. -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity

open Set Filter Matrix
open scoped Matrix Matrix.Norms.Elementwise Kronecker ContDiff Topology ComplexConjugate NNReal
open PeriodicMPSUniformHardCorePencilDecoder
open PeriodicMPSUniformHardCoreOrdinary (singletonWord pairWord)
open PeriodicMPSUniformDeterminantPencil (guardedFlattening observedFlattening Guard)
open PeriodicMPSUniformHardCoreFirstJet
open PeriodicMPSUniformHardCoreAnalyticChart (analyticAt_straighten straighten Regular)
open PeriodicMPSUniformHardCoreLocalization
open PeriodicMPSParentIntersection (Bond Word)
open PeriodicMPSAntiunitaryFiber (wordTensorPower)
open PeriodicMPSUniformChirality (blochVector blochCorrelation)
open QubitBlochReflection TwoQubitMarginalReflection

open private fromOrdinary fromOrdinary_base chartA chartB chartD chartTrace from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreAnalyticChart
open private vacuumChart vacuumChart_projector witnessTensor_vacuum vacuum from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreLocalization
open private frame fromFrame roots physicalFrame ratios guardedCoeff_zero_witness
  pencilCoefficients_witness p012_witness physicalFrame_witness roots_witness from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCorePencilDecoder
open private tiltSq tiltDen_pos actState_one recoverTilt_movingState from D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreRotatedCollisions

noncomputable section

private theorem analytic_coeff_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (s : Finset ι) (f : ι → E → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ j, AnalyticAt ℂ (fun y => (f i y).coeff j) x) (j : ℕ) :
    AnalyticAt ℂ (fun y => (∏ i ∈ s, f i y).coeff j) x := by
  classical
  induction s using Finset.induction generalizing j with
  | empty => simpa using (analyticAt_const (v := (1 : Polynomial ℂ).coeff j) (x := x))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    refine Finset.analyticAt_fun_sum _ fun k _ => ?_
    exact (hf i (Finset.mem_insert_self i s) k.1).mul
      (ih (fun a ha => hf a (Finset.mem_insert_of_mem ha)) k.2)

private theorem analytic_guardedEntry (n : ℕ) (hn : 7 ≤ n) (v : Fin 2 → ℂ) (i j : Guard)
    (T : Tensor n) : AnalyticAt ℂ (fun S => guardedFlattening n hn S v i j) T := by
  unfold guardedFlattening observedFlattening
  exact (show ContDiff ℂ ω _ by fun_prop).contDiffAt.analyticAt

set_option backward.isDefEq.respectTransparency false in
private theorem analytic_guardedCoeff (n : ℕ) (hn : 7 ≤ n) (j : ℕ) (T : Tensor n) :
    AnalyticAt ℂ (fun S => (guardedPolynomial n hn S).coeff j) T := by
  classical
  simp only [guardedPolynomial, Matrix.det_apply', Polynomial.finsetSum_coeff,
    ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul, Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  apply analytic_coeff_prod
  intro i _ k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X]
  split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add]
  all_goals
    first
    | exact analytic_guardedEntry n hn (1 : Fin 2 → ℂ) (σ i) i T
    | exact analytic_guardedEntry n hn ![0, 1] (σ i) i T
    | exact (analytic_guardedEntry n hn 1 (σ i) i T).add
        (analytic_guardedEntry n hn ![0, 1] (σ i) i T)
    | exact analyticAt_const

private theorem analyticAt_invariantsDecoder (n : ℕ) (hn : 7 ≤ n) :
    AnalyticAt ℂ (ordinaryDecoder n hn) (witnessTensor n) := by
  let T := witnessTensor n
  have hn3 : 3 ≤ n := by omega
  have h0 : (guardedPolynomial n hn T).coeff 0 ≠ 0 := by
    change (guardedPolynomial n hn (witnessTensor n)).coeff 0 ≠ 0
    rw [guardedCoeff_zero_witness]
    exact neg_ne_zero.mpr one_ne_zero
  have hC (j : ℕ) := analytic_guardedCoeff n hn j T
  have h₁ := (hC 1).div (analyticAt_const.mul (hC 0)) (mul_ne_zero two_ne_zero h0)
  have hcoeff : AnalyticAt ℂ (pencilCoefficients n hn) T :=
    h₁.prod ((((hC 2).div (hC 0) h0).sub (h₁.pow 2)).div_const (c := 2))
  have hbase : pencilCoefficients n hn T = (1, 0) := pencilCoefficients_witness n hn
  have ha : AnalyticAt ℂ (fun S => (roots n hn S).1) T :=
    analyticAt_firstRoot.comp_of_eq hcoeff hbase
  have hb : AnalyticAt ℂ (fun S => (roots n hn S).2) T :=
    analyticAt_secondRoot.comp_of_eq hcoeff hbase
  have hF : AnalyticAt ℂ (physicalFrame n hn) T := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    fin_cases i <;> fin_cases j
    · exact analyticAt_const
    · exact ha
    · exact hb
    · exact analyticAt_const
  have hcontract (w : Word n) :
      AnalyticAt ℂ (fun S => contract (physicalFrame n hn S) S w) T := by
    unfold contract
    apply Finset.analyticAt_fun_sum
    intro v _
    refine (Finset.analyticAt_fun_prod _ (fun i _ => ?_)).mul
      ((ContinuousLinearMap.proj v : Tensor n →L[ℂ] ℂ).analyticAt T)
    exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF (w i))) (v i))
  have hc₀ : AnalyticAt ℂ (fun S => p0 (physicalFrame n hn S) S) T :=
    hcontract _
  have hc₁ : AnalyticAt ℂ (fun S => p1 hn3 (physicalFrame n hn S) S) T :=
    hcontract _
  have hc₂ : AnalyticAt ℂ (fun S => p2 hn3 (physicalFrame n hn S) S) T :=
    hcontract _
  obtain ⟨hw₀, hw₁, _⟩ := p012_witness n hn3
  have hv₀ : p0 (physicalFrame n hn T) T ≠ 0 := by
    change p0 (physicalFrame n hn (witnessTensor n)) (witnessTensor n) ≠ 0
    rw [physicalFrame_witness, hw₀]
    exact one_ne_zero
  have hv₁ : p1 hn3 (physicalFrame n hn T) T ≠ 0 := by
    change p1 hn3 (physicalFrame n hn (witnessTensor n)) (witnessTensor n) ≠ 0
    rw [physicalFrame_witness, hw₁]
    exact one_ne_zero
  have hv : AnalyticAt ℂ (fun S => (ratios n hn S).1) T := hc₂.div hc₁ hv₁
  have hk : AnalyticAt ℂ (fun S => (ratios n hn S).2) T := hc₁.div hc₀ hv₀
  have ht := analyticAt_const (v := (1 : ℂ)) |>.sub (ha.mul hv)
  have ht₀ : 1 - (roots n hn T).1 * (ratios n hn T).1 ≠ 0 := by
    change 1 - (roots n hn (witnessTensor n)).1 * _ ≠ 0
    simp [roots_witness]
  exact ((hv.sub hb).div ht ht₀).prod
    (((ha.neg.mul (hv.sub hk)).div (ht.pow 2) (pow_ne_zero 2 ht₀)).prod
      (((hb.neg.mul (hv.sub hk)).div (ht.pow 2) (pow_ne_zero 2 ht₀)).prod
        (((((analyticAt_const.add (ha.mul hb)).mul hk).sub hb).sub
          (ha.mul (hv.pow 2))).div (ht.pow 2) (pow_ne_zero 2 ht₀))))

private theorem analytic_fromOrdinary :
    AnalyticAt ℂ fromOrdinary (0, 0, 0, 1) := by
  let base : ℂ × ℂ × ℂ × ℂ := (0, 0, 0, 1)
  let tail := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ)
  let last := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)
  have h₁ : AnalyticAt ℂ (fun p => p.1) base :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)).analyticAt _
  have h₂ : AnalyticAt ℂ (fun p => p.2.1) base :=
    ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).analyticAt _).comp (tail.analyticAt _)
  have h₃ : AnalyticAt ℂ (fun p => p.2.2.1) base :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp ((last.comp tail).analyticAt _)
  have h₄ : AnalyticAt ℂ (fun p => p.2.2.2) base :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp ((last.comp tail).analyticAt _)
  have harg : AnalyticAt ℂ (fun p => ((1 : ℂ), p.2.1)) base := analyticAt_const.prod h₂
  have ha : AnalyticAt ℂ chartA base := (analyticAt_firstRoot.comp_of_eq harg rfl).neg
  have ht : AnalyticAt ℂ chartTrace base := analyticAt_const.add ha
  have hd : AnalyticAt ℂ chartD base := ht.mul h₁
  have hb : AnalyticAt ℂ chartB base := ((ht.pow 2).mul h₄).sub (ha.mul hd)
  have hB : chartB base ≠ 0 := by simp [base, chartA, chartB, chartD, chartTrace]
  have hc : AnalyticAt ℂ (fun p => -(chartTrace p ^ 2 * p.2.2.1) / chartB p) base :=
    (((ht.pow 2).mul h₃).neg).div hb hB
  exact AnalyticAt.pi fun i => by fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd

private theorem witness_vacuumChart (s : ℕ) (hs : 3 ≤ s) :
    vacuumChart (witnessProjector (s + 2)) = witnessTensor (2 + (s + 2)) := by
  rw [witnessProjector, vacuumChart_projector _
    ((witnessTensor_vacuum (by omega : 7 ≤ 2 + (s + 2))).trans_ne one_ne_zero),
    witnessTensor_vacuum (by omega), inv_one, one_smul]

private theorem analyticAt_vacuumChart (s : ℕ) (hs : 3 ≤ s) :
    AnalyticAt ℂ vacuumChart (witnessProjector (s + 2)) := by
  let P := witnessProjector (s + 2)
  let j := vacuum (s + 2)
  have hJ : P j j ≠ 0 :=
    (PeriodicMPSProjectiveCoordinates.projector_diag_ne_zero_iff _ _).2
      ((witnessTensor_vacuum (by omega : 7 ≤ 2 + (s + 2))).trans_ne one_ne_zero)
  have h (u v : Word (2 + (s + 2))) :
      AnalyticAt ℂ (fun Q : StateMatrix (s + 2) => Q u v) P := by
    let row : StateMatrix (s + 2) →L[ℂ] (Word (2 + (s + 2)) → ℂ) :=
      ContinuousLinearMap.proj u
    let col : (Word (2 + (s + 2)) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj v
    exact (col.comp row).analyticAt P
  exact AnalyticAt.pi fun i => (h i j).div (h j j) hJ

private theorem analyticAt_decodeCoord (s : ℕ) (hs : 3 ≤ s) :
    AnalyticAt ℂ (decodeCoord s hs) (witnessProjector (s + 2)) := by
  have h := (analyticAt_invariantsDecoder (2 + (s + 2)) (by omega)).comp_of_eq
    (analyticAt_vacuumChart s hs) (witness_vacuumChart s hs)
  unfold decodeCoord
  exact analytic_fromOrdinary.comp_of_eq h (by
    rw [witness_vacuumChart s hs, ordinaryDecoder_witness])

private theorem decodeCoord_at_witness (s : ℕ) (hs : 3 ≤ s) :
    decodeCoord s hs (witnessProjector (s + 2)) = witness := by
  rw [decodeCoord, witness_vacuumChart s hs, ordinaryDecoder_witness, fromOrdinary_base]

theorem analyticAt_recoverParameter (s : ℕ) (hs : 3 ≤ s) (C : CollisionChart s hs) :
    AnalyticAt ℝ C.recover (witnessProjector (s + 2)) := by
  let project : Regular × ℝ →L[ℝ] Parameter :=
    let e := ContinuousLinearMap.fst ℝ Regular ℝ
    let f := ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 3 → ℝ)
    (f.comp e).prod (ContinuousLinearMap.snd ℝ Regular ℝ)
  have h := (analyticAt_straighten s hs).comp_of_eq
    ((analyticAt_decodeCoord s hs).restrictScalars (𝕜 := ℝ)) (decodeCoord_at_witness s hs)
  exact (project.analyticAt _).comp h

private theorem smooth_pauliMoment (O : Density) :
    ContDiff ℝ 1 (fun ρ : Density => (O * ρ).trace.re) := by
  have h : ContDiff ℝ 1 (fun ρ : Density => (O * ρ).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  exact Complex.reCLM.contDiff.comp h

private theorem smooth_blochVector (i : Fin 3) :
    ContDiff ℝ 1 (fun ρ : Density => blochVector ρ i) :=
  smooth_pauliMoment _

private theorem smooth_blochProduct (i : Fin 3) :
    ContDiff ℝ 1 (fun ρ : Density => (blochCorrelation ρ *ᵥ blochVector ρ) i) := by
  have h (j : Fin 3) : ContDiff ℝ 1 (fun ρ : Density => blochCorrelation ρ i j) :=
    smooth_pauliMoment _
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ => (h j).mul (smooth_blochVector j)

private theorem smooth_planeMinor : ContDiff ℝ 1 planeMinor :=
  ((smooth_blochVector 0).mul (smooth_blochProduct 2)).sub
    ((smooth_blochVector 2).mul (smooth_blochProduct 0))

private theorem smoothAt_planeRatios {ρ : Density} (h : planeMinor ρ ≠ 0) :
    ContDiffAt ℝ 1 planeRatios ρ := by
  refine ContDiffAt.prodMk ?_ ?_
  · exact (((smooth_blochVector 2).mul (smooth_blochProduct 1)).sub
      ((smooth_blochVector 1).mul (smooth_blochProduct 2))).contDiffAt.div
      smooth_planeMinor.contDiffAt h
  · exact (((smooth_blochVector 1).mul (smooth_blochProduct 0)).sub
      ((smooth_blochVector 0).mul (smooth_blochProduct 1))).contDiffAt.div
      smooth_planeMinor.contDiffAt h

private theorem smoothAt_inverseTilt (t : Tilt) : ContDiffAt ℝ 1 inverseTilt t := by
  have h : ContDiffAt ℝ 1 (fun q : Tilt => 1 + q.1^2 + q.2^2) t := by fun_prop
  have hs : ContDiffAt ℝ 1 (fun q : Tilt => Real.sqrt (1 + q.1^2 + q.2^2)) t :=
    h.sqrt (by positivity)
  have hd : ContDiffAt ℝ 1 (fun q : Tilt => 1 + Real.sqrt (1 + q.1^2 + q.2^2)) t :=
    contDiffAt_const.add hs
  have hn : 1 + Real.sqrt (1 + t.1^2 + t.2^2) ≠ 0 := by positivity
  exact (contDiffAt_fst.div hd hn).prodMk (contDiffAt_snd.div hd hn)

private theorem smoothAt_tiltUnitary (t : Tilt) : ContDiffAt ℝ 1 tiltUnitary t := by
  have h : ContDiffAt ℝ 1 (fun q => 1 + tiltSq q) t := by unfold tiltSq; fun_prop
  have hs : ContDiffAt ℝ 1 (fun q => Real.sqrt (1 + tiltSq q)) t :=
    h.sqrt (tiltDen_pos t).ne'
  have hi : ContDiffAt ℝ 1 (fun q => (Real.sqrt (1 + tiltSq q))⁻¹) t :=
    hs.inv (Real.sqrt_pos.2 (tiltDen_pos t)).ne'
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have ha : ContDiffAt ℝ 1 (fun q : Tilt => (q.1 : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp t contDiffAt_fst).mul contDiffAt_const
  have hb : ContDiffAt ℝ 1 (fun q : Tilt => (q.2 : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp t contDiffAt_snd).mul contDiffAt_const
  fin_cases i <;> fin_cases j
  · exact hi.smul (contDiffAt_const.add ha)
  · exact hi.smul hb.neg
  · exact hi.smul hb.neg
  · exact hi.smul (contDiffAt_const.sub ha)

private theorem smooth_actState (s : ℕ) :
    ContDiff ℝ 1 (fun x : Bond × StateMatrix (s + 2) => actState (s := s) x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [actState, Matrix.mul_apply, Matrix.conjTranspose_apply, wordTensorPower,
    Matrix.of_apply]
  apply ContDiff.sum
  intro k _
  apply ContDiff.mul
  · fun_prop
  · apply Complex.conjCLE.contDiff.comp
    fun_prop

private theorem smooth_observation (s : ℕ) :
    ContDiff ℝ 1 (twoSiteObservation (s + 2)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ 1 (fun P : StateMatrix (s + 2) => ∑ b : Word (s + 2),
    P (Fin.append ![i.1,i.2] b) (Fin.append ![j.1,j.2] b))
  fun_prop

set_option maxHeartbeats 1500000 in
private theorem smoothAt_recoverMoving (s : ℕ) (hs : 3 ≤ s) (C : CollisionChart s hs) :
    ContDiffAt ℝ 1 C.recoverMoving (witnessProjector (s + 2)) := by
  let W := witnessProjector (s + 2)
  let ρ := twoSiteObservation (s + 2) W
  have hm : planeMinor ρ ≠ 0 := by
    change planeMinor (twoSiteObservation (s + 2) (witnessProjector (s + 2))) ≠ 0
    rw [witnessProjector, ← trace_at_witness (2 + (s + 2)) (by omega), twoSiteObservation_traceWord]
    exact (witness_planeMinor_neg s hs).ne
  have ht : ContDiffAt ℝ 1 (CollisionChart.recoverTilt s) W := by
    unfold CollisionChart.recoverTilt
    exact (smoothAt_inverseTilt (planeRatios ρ)).comp W
      ((smoothAt_planeRatios hm).comp W (smooth_observation s).contDiffAt)
  have ht₀ : CollisionChart.recoverTilt s W = 0 := by
    change CollisionChart.recoverTilt s (witnessProjector (s + 2)) = 0
    rw [← C.movingState_base]
    apply recoverTilt_movingState C (p := (baseParameter s, 0)) C.base_mem
    · simp [tiltSq]
    · rw [C.movingState_base]
      exact hm
  have hU : ContDiffAt ℝ 1 (fun P => (tiltUnitary (CollisionChart.recoverTilt s P))ᴴ) W := by
    have hV := (smoothAt_tiltUnitary (CollisionChart.recoverTilt s W)).comp W ht
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    change ContDiffAt ℝ 1 (fun P => conj (tiltUnitary (CollisionChart.recoverTilt s P) j i)) W
    exact Complex.conjCLE.contDiff.contDiffAt.comp W
      (contDiffAt_pi.mp (contDiffAt_pi.mp hV j) i)
  let pack : StateMatrix (s + 2) → Bond × StateMatrix (s + 2) :=
    fun P => ((tiltUnitary (CollisionChart.recoverTilt s P))ᴴ, P)
  have hpack : ContDiffAt ℝ 1 pack W := hU.prodMk contDiffAt_id
  let unrotate : StateMatrix (s + 2) → StateMatrix (s + 2) :=
    (fun x : Bond × StateMatrix (s + 2) => actState (s := s) x.1 x.2) ∘ pack
  have hu : ContDiffAt ℝ 1 unrotate W := (smooth_actState s).contDiffAt.comp W hpack
  have he : unrotate W = W := by
    change actState (tiltUnitary (CollisionChart.recoverTilt s W))ᴴ W = W
    rw [ht₀, tiltUnitary_zero, conjTranspose_one, actState_one]
  have hr := (analyticAt_recoverParameter s hs C).contDiffAt (n := 1)
  have hr' : ContDiffAt ℝ 1 C.recover (unrotate W) := he.symm ▸ hr
  exact (hr'.comp W hu).prodMk ht

/-- The explicit seven-coordinate decoder is Lipschitz on a neighborhood of the
hard-core projector, in the finite-dimensional entrywise matrix norm. -/
theorem movingDecoder_locallyLipschitz (s : ℕ) (hs : 3 ≤ s) (C : CollisionChart s hs) :
    ∃ K, ∃ V ∈ 𝓝 (witnessProjector (s + 2)), LipschitzOnWith K C.recoverMoving V :=
  (smoothAt_recoverMoving s hs C).exists_lipschitzOnWith

/-- Every length at least seven admits a seven-real-parameter family with one
Lipschitz decoder valid on an ambient neighborhood containing both branches. -/
theorem exists_lipschitz_moving_axis_collision_family (n : ℕ) (hn : 7 ≤ n) :
    ∃ U : Set MovingParameter, ∃ b : MovingParameter,
    ∃ P Q : MovingParameter → StateMatrix (n - 2),
    ∃ recover : StateMatrix (n - 2) → MovingParameter,
    ∃ K : ℝ≥0, ∃ V : Set (StateMatrix (n - 2)),
      IsOpen U ∧ U.Nonempty ∧ b ∈ closure U ∧
      ContinuousOn P U ∧ ContinuousOn Q U ∧ ContinuousAt P b ∧ ContinuousAt Q b ∧
      P b = witnessProjector (n - 2) ∧ Q b = witnessProjector (n - 2) ∧
      V ∈ 𝓝 (witnessProjector (n - 2)) ∧ LipschitzOnWith K recover V ∧
      ∀ p ∈ U,
        P p ∈ V ∧ Q p ∈ V ∧
        P p ∈ actualProjectors (n - 2) ∧ Q p ∈ actualProjectors (n - 2) ∧ P p ≠ Q p ∧
        twoSiteObservation (n - 2) (P p) = twoSiteObservation (n - 2) (Q p) ∧
        recover (P p) = p ∧ recover (Q p) = (reverseParameter p.1, p.2) := by
  generalize h : n - 2 = m
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℕ, 3 ≤ s ∧ m = s + 2 := ⟨m - 2, by omega, by omega⟩
  obtain ⟨C, U, hUo, _, hUcl, hP, hQ, hU⟩ := exists_seven_parameter_actual_collisions s hs
  obtain ⟨K, V, hV, hLip⟩ := movingDecoder_locallyLipschitz s hs C
  let b : MovingParameter := (baseParameter s, (0 : Tilt))
  let P := C.movingState
  let Q := C.movingState ∘ C.movingReverse
  have hbP : P b = witnessProjector (s + 2) := C.movingState_base
  have hbQ : Q b = witnessProjector (s + 2) := by
    have hb : C.movingReverse b = b := by
      simp [b, CollisionChart.movingReverse, reverseParameter, baseParameter]
    exact (congrArg P hb).trans hbP
  have hcP : ContinuousAt P b := C.continuousAt_movingState_base
  have hcQ : ContinuousAt Q b := C.continuousAt_movingPartner_base
  have hvP : P ⁻¹' V ∈ 𝓝 b := hcP (hbP.symm ▸ hV)
  have hvQ : Q ⁻¹' V ∈ 𝓝 b := hcQ (hbQ.symm ▸ hV)
  obtain ⟨H, hH, hHo, hHb⟩ := mem_nhds_iff.mp (inter_mem hvP hvQ)
  let D := U ∩ H
  have hDcl : b ∈ closure D := by
    rw [mem_closure_iff_nhds] at hUcl ⊢
    intro T hT
    obtain ⟨p, hpT, hpU⟩ := hUcl _ (inter_mem hT (hHo.mem_nhds hHb))
    exact ⟨p, hpT.1, hpU, hpT.2⟩
  have hDne : D.Nonempty := by
    obtain ⟨p, _, hp⟩ := mem_closure_iff_nhds.mp hDcl univ univ_mem
    exact ⟨p, hp⟩
  refine ⟨D, b, P, Q, C.recoverMoving, K, V, hUo.inter hHo, hDne, hDcl,
    hP.mono inter_subset_left, hQ.mono inter_subset_left, hcP, hcQ, hbP, hbQ, hV, hLip, ?_⟩
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hU p hp.1
  exact ⟨(hH hp.2).1, (hH hp.2).2, h1, h2, h3.symm, h4.symm, h5, h6⟩

#print axioms exists_lipschitz_moving_axis_collision_family
#print axioms movingDecoder_locallyLipschitz
#print axioms analyticAt_recoverParameter

end

end D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity
