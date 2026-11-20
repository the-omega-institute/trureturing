/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreConstructiveAmbiguity
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreConstructiveAmbiguity
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreAnalyticChart, lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber]
   utility: none
   digest: A five-parameter family of equal adjacent marginals. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreAnalyticChart
import D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber

/-! A five-real-parameter family of distinct periodic MPS rays with identical
adjacent two-site marginals, obtained from the exact hard-core first jet. -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity

open Filter Set Matrix
open scoped Topology Matrix ComplexConjugate
open PeriodicMPSUniformHardCoreFirstJet
open PeriodicMPSUniformHardCoreAnalyticChart
open PeriodicMPSUniformHardCoreTransferRecurrence (hardCoreChart)
open PeriodicMPSUniformHardCoreLocalization
open PeriodicMPSUniformHardCorePencilDecoder
open PeriodicMPSUniformDeterminantPencil (witnessCore)
open PeriodicMPSParentIntersection (Bond Word)
open PeriodicMPSUniformAntisymmetricTransfer (conjugateCore)
open PeriodicMPSExchangeSymmetry (normalizedMarginal_exchangeSymmetric)
open PeriodicMPSProjectiveCoordinates
open UniformMPSExpectedDimensionRefutation (traceWord)
open TwoQubitMarginalReflection (Density ExchangeSymmetric)
open QubitBlochReflection (conjEntries)

open private normalizedTwo twoMass from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreFirstJet
open private normalizedMarginal_conjugateCore normalizedMarginal_hermitian from
  D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber
open private fromOrdinary fromOrdinary_base continuousAt_fromOrdinary
  eventually_chartTrace chartA chartB chartD chartTrace chartProjector
  continuousAt_chartProjector from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreAnalyticChart
open private smooth_amplitude traceWord_witness from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreFoldCurvature
open private vacuum vacuumChart vacuumChart_projector continuousAt_vacuumChart
  witnessTensor_vacuum from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreLocalization

noncomputable section

/-- Computational conjugation on the four complex core coordinates. -/
def conjugate (x : Coord) : Coord := fun i => conj (x i)

@[simp] theorem conjugate_witness : conjugate witness = witness := by
  funext i
  fin_cases i <;> simp [conjugate, witness]

theorem continuous_conjugate : Continuous conjugate :=
  continuous_pi fun i => Complex.conjCLE.continuous.comp (continuous_apply i)

theorem cores_conjugate (x : Coord) : cores (conjugate x) = conjugateCore (cores x) := by
  funext i
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cores, conjugate, conjugateCore, hardCoreChart]

private theorem marginal_conjugate (s : ℕ) (x : Coord) :
    normalizedMarginal (s + 2) (cores (conjugate x)) =
      conjEntries (normalizedMarginal (s + 2) (cores x)) := by
  rw [cores_conjugate, normalizedMarginal_conjugateCore]

theorem component_marginal (imag : Bool) (s : ℕ) (i : Fin 8) (x : Coord) :
    component imag s i x =
      let z := normalizedMarginal (s + 2) (cores x) (entry i).1 (entry i).2
      if imag then z.im else z.re := by
  rw [normalizedMarginal_eq_rawTwo]
  rfl

private theorem component_real_conjugate (s : ℕ) (i : Fin 8) (x : Coord) :
    component false s i (conjugate x) = component false s i x := by
  simp [component_marginal, marginal_conjugate]

private theorem component_imag_conjugate (s : ℕ) (i : Fin 8) (x : Coord) :
    component true s i (conjugate x) = -component true s i x := by
  simp [component_marginal, marginal_conjugate]

/-- Conjugation preserves the even readouts and negates the odd readouts and free coordinate. -/
theorem straighten_conjugate (s : ℕ) (x : Coord) :
    straighten s (conjugate x) =
      (((regularReadout s x).1, -(regularReadout s x).2), -(x 0).im) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Complex.conj_im _)
  · funext i
    fin_cases i <;> exact component_real_conjugate s _ x
  · funext i
    fin_cases i <;> exact component_imag_conjugate s _ x

private theorem odd_witness (s : ℕ) : (regularReadout s witness).2 = 0 := by
  funext i
  have h := congrFun (congrArg (Prod.snd ∘ Prod.fst) (straighten_conjugate s witness)) i
  rw [conjugate_witness] at h
  change (regularReadout s witness).2 i = -(regularReadout s witness).2 i at h
  change (regularReadout s witness).2 i = 0
  linarith

/-- Hermitian and exchange symmetry leave exactly these three independent
imaginary positions. Their vanishing makes the whole matrix real. -/
theorem real_of_three_entries (M : Density) (hH : M.IsHermitian)
    (hS : ExchangeSymmetric M)
    (hz : (M (0, 0) (0, 1)).im = 0) (hw : (M (1, 1) (0, 0)).im = 0)
    (hv : (M (1, 1) (0, 1)).im = 0) :
    conjEntries M = M := by
  have hrev (p q : Fin 2 × Fin 2) : (M q p).im = -(M p q).im := by
    have h := congrArg Complex.im (congrFun (congrFun hH.eq q) p)
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hswap (p q : Fin 2 × Fin 2) : (M p.swap q.swap).im = (M p q).im :=
    congrArg Complex.im (hS p q)
  have hdiag (p : Fin 2 × Fin 2) : (M p p).im = 0 := by
    linarith [hrev p p]
  have h12 : (M (0, 1) (1, 0)).im = 0 := by
    have h := hswap (0, 1) (1, 0)
    change (M (1, 0) (0, 1)).im = (M (0, 1) (1, 0)).im at h
    linarith [hrev (0, 1) (1, 0)]
  have hz' : (M (0, 0) (1, 0)).im = 0 := (hswap (0, 0) (0, 1)).trans hz
  have hv' : (M (1, 1) (1, 0)).im = 0 := (hswap (1, 1) (0, 1)).trans hv
  have hzero (p q : Fin 2 × Fin 2) : (M p q).im = 0 := by
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | exact hdiag _ | assumption | exact (hrev _ _).trans (neg_eq_zero.mpr (by assumption))
  ext p q
  apply Complex.ext
  · exact Complex.conj_re _
  · change -(M p q).im = (M p q).im
    rw [hzero, neg_zero]

theorem marginal_eq_conjugate_of_odd_zero (s : ℕ) (x : Coord)
    (hx : (regularReadout s x).2 = 0) :
    normalizedMarginal (s + 2) (cores (conjugate x)) =
      normalizedMarginal (s + 2) (cores x) := by
  rw [marginal_conjugate]
  apply real_of_three_entries _
    (normalizedMarginal_hermitian _ _) (normalizedMarginal_exchangeSymmetric _ _)
  · simpa [regularReadout, component_marginal, entry] using congrFun hx 0
  · simpa [regularReadout, component_marginal, entry] using congrFun hx 1
  · simpa [regularReadout, component_marginal, entry] using congrFun hx 2

private theorem invariants_cores (x : Coord) :
    ordinaryInvariants (cores x) =
      (x 3 / (1 + x 0), x 0 / (1 + x 0)^2, -(x 1 * x 2) / (1 + x 0)^2,
        (x 1 + x 0 * x 3) / (1 + x 0)^2) := by
  simp [ordinaryInvariants, cores, hardCoreChart, Matrix.trace, Matrix.diag,
    Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

private theorem continuousAt_invariants : ContinuousAt (ordinaryInvariants ∘ cores) witness := by
  simp only [Function.comp_def, invariants_cores]
  fun_prop (disch := simp [witness])

private theorem invariants_at_witness :
    ordinaryInvariants (cores witness) = (0, 0, 0, 1) := by
  norm_num [invariants_cores, witness]

/-- The analytic invariant inverse takes the small root of the first determinant
equation. The other root would require the product of the two chart entries to be one. -/
theorem eventually_fromOrdinary_cores :
    ∀ᶠ x in 𝓝 witness, fromOrdinary (ordinaryInvariants (cores x)) = x := by
  let invariant := ordinaryInvariants ∘ cores
  have hv : invariant witness = (0, 0, 0, 1) := invariants_at_witness
  have hp : Tendsto invariant (𝓝 witness) (𝓝 (0, 0, 0, 1)) := hv ▸ continuousAt_invariants
  have ha : ContinuousAt (fun x => chartA (invariant x)) witness :=
    ((continuous_apply (0 : Fin 4)).continuousAt.comp continuousAt_fromOrdinary).comp_of_eq
      continuousAt_invariants hv
  have ha0 : chartA (invariant witness) = 0 := by simp [hv, chartA]
  have hprod : ContinuousAt (fun x => 1 - chartA (invariant x) * x 0) witness :=
    continuousAt_const.sub (ha.mul (continuous_apply 0).continuousAt)
  have ht : ContinuousAt (fun x : Coord => 1 + x 0) witness :=
    continuousAt_const.add (continuous_apply 0).continuousAt
  have ht0 : 1 + witness 0 ≠ 0 := by simp [witness]
  have hprod0 : 1 - chartA (invariant witness) * witness 0 ≠ 0 := by simp [ha0]
  filter_upwards [hp.eventually (eventually_chartTrace _ rfl), hprod.eventually_ne hprod0,
    ht.eventually_ne ht0] with x hx hprod' ht'
  let p := invariant x
  obtain ⟨htp, hbp, hp⟩ := hx
  change chartA p = p.2.1 * (1 + chartA p)^2 at hp
  have hp2 : p.2.1 = x 0 / (1 + x 0)^2 := congrArg (Prod.fst ∘ Prod.snd) (invariants_cores x)
  rw [hp2] at hp
  have hquad : chartA p * (1 + x 0)^2 = x 0 * (1 + chartA p)^2 := by
    calc
      _ = (x 0 / (1 + x 0)^2 * (1 + chartA p)^2) * (1 + x 0)^2 :=
        congrArg (fun z => z * (1 + x 0)^2) hp
      _ = _ := by field_simp
  have hfactor : (chartA p - x 0) * (1 - chartA p * x 0) = 0 := by
    linear_combination hquad
  have haeq : chartA p = x 0 := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hprod')
  have hteq : chartTrace p = 1 + x 0 := congrArg (1 + ·) haeq
  have hdeq : chartD p = x 3 := by
    have h : p.1 = x 3 / (1 + x 0) := congrArg Prod.fst (invariants_cores x)
    rw [chartD, hteq, h]
    field_simp
  have hbeq : chartB p = x 1 := by
    have h : p.2.2.2 = (x 1 + x 0 * x 3) / (1 + x 0)^2 :=
      congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) (invariants_cores x)
    rw [chartB, hteq, haeq, hdeq, h]
    field_simp
    ring
  have hb : x 1 ≠ 0 := hbeq ▸ hbp
  have hceq : -(chartTrace p ^ 2 * p.2.2.1) / chartB p = x 2 := by
    have h : p.2.2.1 = -(x 1 * x 2) / (1 + x 0)^2 :=
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) (invariants_cores x)
    rw [hteq, hbeq, h]
    field_simp
  change fromOrdinary p = x
  funext i
  fin_cases i
  · exact haeq
  · exact hbeq
  · exact hceq
  · exact hdeq

/-- The representative selected directly from the full projector's vacuum column. -/
def decodeCoord (s : ℕ) (hs : 3 ≤ s) (P : StateMatrix (s + 2)) : Coord :=
  fromOrdinary (ordinaryDecoder (2 + (s + 2)) (by omega) (vacuumChart P))

theorem trace_at_witness (n : ℕ) (hn : 7 ≤ n) :
    traceWord 2 2 n (cores witness) = witnessTensor n := by
  funext w
  rw [traceWord_witness n hn, witnessTensor,
    PeriodicMPSUniformHardCoreWitnessAmplitude.traceWord_witnessCore_eq_indicator hn]
  rfl

private theorem continuous_trace (s : ℕ) :
    Continuous (fun x => traceWord 2 2 (2 + (s + 2)) (cores x)) :=
  continuous_pi fun w => (smooth_amplitude 1 w).continuous

/-- On an open chart neighborhood, the full projector has a continuous left
inverse obtained from the determinant pencil of its vacuum representative. -/
theorem exists_projector_decoder (s : ℕ) (hs : 3 ≤ s) :
    ∃ W : Set Coord, IsOpen W ∧ witness ∈ W ∧
      ContinuousOn (chartProjector s) W ∧
      (∀ x ∈ W, traceWord 2 2 (2 + (s + 2)) (cores x) ≠ 0) ∧
      (∀ x ∈ W, decodeCoord s hs (chartProjector s x) = x) ∧
      (∀ x ∈ W, ContinuousAt (decodeCoord s hs) (chartProjector s x)) := by
  let T := fun x => traceWord 2 2 (2 + (s + 2)) (cores x)
  have hTw : T witness = witnessTensor (2 + (s + 2)) := by
    exact trace_at_witness _ (by omega)
  have hvac : T witness (vacuum (s + 2)) = 1 := by
    rw [hTw, witnessTensor_vacuum (by omega)]
  have hcv : Continuous (fun x => T x (vacuum (s + 2))) :=
    (continuous_apply _).comp (continuous_trace s)
  let scaled : Coord → Tensor (2 + (s + 2)) :=
    fun x => (T x (vacuum (s + 2)))⁻¹ • T x
  have hscaled : ContinuousAt scaled witness :=
    (hcv.continuousAt.inv₀ (hvac.trans_ne one_ne_zero)).smul (continuous_trace s).continuousAt
  have hsw : scaled witness = witnessTensor (2 + (s + 2)) := by
    simp [scaled, hvac, hTw]
  obtain ⟨V, hVo, hVw, hVcont, hVread⟩ := exists_open_ordinaryDecoder (2 + (s + 2)) (by omega)
  have hVnear : ∀ᶠ x in 𝓝 witness, scaled x ∈ V :=
    hscaled.eventually (hVo.mem_nhds (hsw.symm ▸ hVw))
  have hInvCont : ∀ᶠ p in 𝓝 ((0, 0, 0, 1) : ℂ × ℂ × ℂ × ℂ),
      ContinuousAt fromOrdinary p := by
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
    have harg : AnalyticAt ℂ (fun p => ((1 : ℂ), p.2.1)) base :=
      analyticAt_const.prod h₂
    have ha : AnalyticAt ℂ chartA base :=
      (analyticAt_firstRoot.comp_of_eq harg rfl).neg
    have ht : AnalyticAt ℂ chartTrace base := analyticAt_const.add ha
    have hd : AnalyticAt ℂ chartD base := ht.mul h₁
    have hb : AnalyticAt ℂ chartB base := ((ht.pow 2).mul h₄).sub (ha.mul hd)
    have hB : chartB base ≠ 0 := by simp [base, chartB, chartTrace, chartA, chartD]
    have hc : AnalyticAt ℂ (fun p => -(chartTrace p ^ 2 * p.2.2.1) / chartB p) base :=
      (((ht.pow 2).mul h₃).neg).div hb hB
    have h : AnalyticAt ℂ fromOrdinary (0, 0, 0, 1) := by
      apply AnalyticAt.pi
      intro i
      fin_cases i <;> assumption
    exact h.eventually_analyticAt.mono fun _ h => h.continuousAt
  have hLocal : ∀ᶠ x in 𝓝 witness,
      T x (vacuum (s + 2)) ≠ 0 ∧ scaled x ∈ V ∧
      fromOrdinary (ordinaryInvariants (cores x)) = x ∧
      ContinuousAt fromOrdinary (ordinaryInvariants (cores x)) := by
    filter_upwards [hcv.continuousAt.eventually_ne (hvac.trans_ne one_ne_zero),
      hVnear, eventually_fromOrdinary_cores,
      continuousAt_invariants.eventually (invariants_at_witness.symm ▸ hInvCont)] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨W, hW, hWo, hWw⟩ := mem_nhds_iff.mp hLocal
  have hnz (x : Coord) (hx : x ∈ W) : T x ≠ 0 :=
    fun h => (hW hx).1 (congrFun h _)
  have hchart (x : Coord) (hx : x ∈ W) :
      vacuumChart (chartProjector s x) = scaled x :=
    vacuumChart_projector _ (hW hx).1
  have hread (x : Coord) (hx : x ∈ W) :
      ordinaryDecoder (2 + (s + 2)) (by omega) (scaled x) = ordinaryInvariants (cores x) :=
    (hVread _ (hW hx).2.1 _ _ rfl).2
  refine ⟨W, hWo, hWw, fun x hx => (continuousAt_chartProjector s x (hnz x hx)).continuousWithinAt,
    hnz, ?_, ?_⟩
  · intro x hx
    unfold decodeCoord
    rw [hchart x hx, hread x hx, (hW hx).2.2.1]
  · intro x hx
    have hd := (hVcont _ (hW hx).2.1).continuousAt (hVo.mem_nhds (hW hx).2.1)
    have hdc := hd.comp_of_eq
      (continuousAt_vacuumChart ((projector_diag_ne_zero_iff _ _).2 (hW hx).1)) (hchart x hx)
    exact (hW hx).2.2.2.comp_of_eq hdc (by simp only [hchart x hx, hread x hx])

/-- Four even marginal entries and the free signed imaginary chart coordinate. -/
abbrev Parameter := (Fin 4 → ℝ) × ℝ

def baseParameter (s : ℕ) : Parameter := ((regularReadout s witness).1, 0)

def insertOddZero (p : Parameter) : Regular × ℝ := ((p.1, 0), p.2)

def reverseParameter (p : Parameter) : Parameter := (p.1, -p.2)

def readParameter (s : ℕ) (x : Coord) : Parameter := ((regularReadout s x).1, (x 0).im)

private theorem insertOddZero_base (s : ℕ) : insertOddZero (baseParameter s) = foldBase s := by
  change (((regularReadout s witness).1, 0), (0 : ℝ)) =
    (regularReadout s witness, 0)
  rw [← odd_witness s]

private theorem continuous_insertOddZero : Continuous insertOddZero :=
  (continuous_fst.prodMk continuous_const).prodMk continuous_snd

private theorem continuous_reverseParameter : Continuous reverseParameter :=
  continuous_fst.prodMk continuous_snd.neg

/-- The collision construction before restricting to the positive half of the free coordinate. -/
structure CollisionChart (s : ℕ) (hs : 3 ≤ s) where
  domain : Set Parameter
  isOpen_domain : IsOpen domain
  base_mem : baseParameter s ∈ domain
  inverse : OpenPartialHomeomorph Coord (Regular × ℝ)
  inverse_forward : (inverse : Coord → Regular × ℝ) = straighten s
  analytic_inverse : AnalyticAt ℝ inverse.symm (foldBase s)
  inverse_at_base : inverse.symm (foldBase s) = witness
  insert_mem : ∀ p ∈ domain, insertOddZero p ∈ inverse.target
  reverse_mem : ∀ p ∈ domain, reverseParameter p ∈ domain
  conjugate_coord : ∀ p ∈ domain,
    inverse.symm (insertOddZero (reverseParameter p)) = conjugate (inverse.symm (insertOddZero p))
  trace_ne_zero : ∀ p ∈ domain,
    traceWord 2 2 (2 + (s + 2)) (cores (inverse.symm (insertOddZero p))) ≠ 0
  decode_projector : ∀ p ∈ domain,
    decodeCoord s hs (chartProjector s (inverse.symm (insertOddZero p))) =
      inverse.symm (insertOddZero p)
  continuousAt_decode : ∀ p ∈ domain,
    ContinuousAt (decodeCoord s hs) (chartProjector s (inverse.symm (insertOddZero p)))

theorem exists_collisionChart (s : ℕ) (hs : 3 ≤ s) : Nonempty (CollisionChart s hs) := by
  obtain ⟨e, he, hw, ha, _⟩ := exists_analytic_chart s hs
  obtain ⟨W, hWo, hWw, _, hT, hD, hC⟩ := exists_projector_decoder s hs
  have hfold : e witness = foldBase s := by rw [he, straighten_witness]
  have hbase : foldBase s ∈ e.target := hfold ▸ e.map_source hw
  have hew : e.symm (foldBase s) = witness := hfold ▸ e.left_inv hw
  let B := e.source ∩ W ∩ conjugate ⁻¹' e.source
  have hBo : IsOpen B := (e.open_source.inter hWo).inter
    (e.open_source.preimage continuous_conjugate)
  have hBw : witness ∈ B := ⟨⟨hw, hWw⟩, by simpa using hw⟩
  let U := insertOddZero ⁻¹' (e.symm ⁻¹' B ∩ e.target)
  have hUo : IsOpen U := ((inter_comm _ _).symm ▸ e.isOpen_inter_preimage_symm hBo :
    IsOpen (e.symm ⁻¹' B ∩ e.target)).preimage continuous_insertOddZero
  have hUw : baseParameter s ∈ U := by
    change insertOddZero (baseParameter s) ∈ e.symm ⁻¹' B ∩ e.target
    rw [insertOddZero_base]
    exact ⟨by simpa only [mem_preimage, hew] using hBw, hbase⟩
  let S := U ∩ reverseParameter ⁻¹' U
  have hSo : IsOpen S := hUo.inter (hUo.preimage continuous_reverseParameter)
  have hrev (p : Parameter) : reverseParameter (reverseParameter p) = p := by
    simp [reverseParameter]
  have hrevw : reverseParameter (baseParameter s) = baseParameter s := by
    simp [reverseParameter, baseParameter]
  refine ⟨⟨S, hSo, ⟨hUw, by simpa only [mem_preimage, hrevw] using hUw⟩,
    e, he, ha, hew, fun p hp => hp.1.2, ?_, ?_,
    fun p hp => hT _ hp.1.1.1.2, fun p hp => hD _ hp.1.1.1.2,
    fun p hp => hC _ hp.1.1.1.2⟩⟩
  · intro p hp
    exact ⟨hp.2, by simpa only [mem_preimage, hrev] using hp.1⟩
  · intro p hp
    let x := e.symm (insertOddZero p)
    have hx : straighten s x = insertOddZero p := by
      rw [← he]
      exact e.right_inv hp.1.2
    have hconj : e (conjugate x) = insertOddZero (reverseParameter p) := by
      rw [he, straighten_conjugate]
      have hR := congrArg Prod.fst hx
      have ht := congrArg Prod.snd hx
      change regularReadout s x = (p.1, 0) at hR
      change (x 0).im = p.2 at ht
      rw [hR, ht]
      simp [insertOddZero, reverseParameter]
    rw [← hconj, e.left_inv hp.1.1.2]

namespace CollisionChart

variable {s : ℕ} {hs : 3 ≤ s} (C : CollisionChart s hs)

/-- This parameterizes the two cores by the same analytic inverse with opposite free coordinates. -/
def coord (p : Parameter) : Coord := C.inverse.symm (insertOddZero p)

def state (p : Parameter) : StateMatrix (s + 2) := chartProjector s (C.coord p)

def recover (_chart : CollisionChart s hs) (P : StateMatrix (s + 2)) : Parameter := readParameter s (decodeCoord s hs P)

theorem signed_coordinates {p : Parameter} (hp : p ∈ C.domain) :
    straighten s (C.coord p) = insertOddZero p := by
  rw [← C.inverse_forward]
  exact C.inverse.right_inv (C.insert_mem p hp)

theorem recover_state {p : Parameter} (hp : p ∈ C.domain) : C.recover (C.state p) = p := by
  unfold recover state coord
  rw [C.decode_projector p hp]
  exact congrArg (fun y : Regular × ℝ => (y.1.1, y.2)) (C.signed_coordinates hp)

theorem continuousAt_recover {p : Parameter} (hp : p ∈ C.domain) :
    ContinuousAt C.recover (C.state p) := by
  have hX : ContinuousAt (readParameter s) (C.coord p) := by
    rw [show readParameter s = (fun y : Regular × ℝ => (y.1.1, y.2)) ∘ C.inverse by
      rw [C.inverse_forward]; rfl]
    exact (continuous_fst.fst.prodMk continuous_snd).continuousAt.comp
      (C.inverse.continuousAt (C.inverse.map_target (C.insert_mem p hp)))
  exact hX.comp_of_eq (C.continuousAt_decode p hp) (C.decode_projector p hp)

theorem continuousOn_state : ContinuousOn C.state C.domain := by
  intro p hp
  have hcoord : ContinuousAt C.coord p :=
    (C.inverse.symm.continuousAt (C.insert_mem p hp)).comp
      continuous_insertOddZero.continuousAt
  have hproj : ContinuousAt (chartProjector s) (C.coord p) :=
    continuousAt_chartProjector s _ (C.trace_ne_zero p hp)
  exact (hproj.comp hcoord).continuousWithinAt

theorem state_actual {p : Parameter} (hp : p ∈ C.domain) :
    C.state p ∈ actualProjectors (s + 2) :=
  ⟨cores (C.coord p), C.trace_ne_zero p hp, rfl⟩

theorem state_base : C.state (baseParameter s) = witnessProjector (s + 2) := by
  simp only [state, coord, insertOddZero_base, C.inverse_at_base, chartProjector,
    witnessProjector, trace_at_witness _ (by omega : 7 ≤ 2 + (s + 2))]

theorem same_observation {p : Parameter} (hp : p ∈ C.domain) :
    twoSiteObservation (s + 2) (C.state (reverseParameter p)) =
      twoSiteObservation (s + 2) (C.state p) := by
  simp only [state, coord, chartProjector, twoSiteObservation_traceWord, C.conjugate_coord p hp]
  exact marginal_eq_conjugate_of_odd_zero s (C.coord p)
    (congrArg (Prod.snd ∘ Prod.fst) (C.signed_coordinates hp))

theorem distinct {p : Parameter} (hp : p ∈ C.domain) (ht : p.2 ≠ 0) :
    C.state (reverseParameter p) ≠ C.state p := by
  intro he
  have h := (C.recover_state (C.reverse_mem p hp)).symm.trans
    ((congrArg C.recover he).trans (C.recover_state hp))
  have h' : -p.2 = p.2 := congrArg Prod.snd h
  apply ht
  linarith

end CollisionChart

/-- At every length `n = s + 4 ≥ 7`, two continuous families of actual periodic
bond-two projectors have equal literal adjacent marginals and distinct rays at
every point of a nonempty open five-real-parameter set. Each signed branch has
a continuous left inverse from the full projectors, and the two meet at the
hard-core projector in their continuous extension across the zero slice. -/
theorem exists_five_parameter_actual_collisions (s : ℕ) (hs : 3 ≤ s) :
    ∃ C : CollisionChart s hs, ∃ U : Set Parameter,
      IsOpen U ∧ U.Nonempty ∧ U ⊆ C.domain ∧
      baseParameter s ∈ closure U ∧ C.state (baseParameter s) = witnessProjector (s + 2) ∧
      ContinuousOn C.state C.domain ∧
      ContinuousOn (C.state ∘ reverseParameter) C.domain ∧
      ∀ p ∈ U,
        C.state p ∈ actualProjectors (s + 2) ∧
        C.state (reverseParameter p) ∈ actualProjectors (s + 2) ∧
        C.state (reverseParameter p) ≠ C.state p ∧
        twoSiteObservation (s + 2) (C.state (reverseParameter p)) =
          twoSiteObservation (s + 2) (C.state p) ∧
        C.recover (C.state p) = p ∧ C.recover (C.state (reverseParameter p)) = reverseParameter p ∧
        ContinuousAt C.recover (C.state p) ∧ ContinuousAt C.recover (C.state (reverseParameter p)) := by
  obtain ⟨C⟩ := exists_collisionChart s hs
  let U := C.domain ∩ Prod.snd ⁻¹' Ioi 0
  have hUo : IsOpen U := C.isOpen_domain.inter (isOpen_Ioi.preimage continuous_snd)
  let path : ℝ → Parameter := fun t => ((regularReadout s witness).1, t)
  have hpath : Continuous path := continuous_const.prodMk continuous_id
  have hlim : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (baseParameter s)) :=
    hpath.continuousAt.continuousWithinAt
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ U := by
    filter_upwards [hlim.eventually (C.isOpen_domain.mem_nhds C.base_mem),
      self_mem_nhdsWithin] with t ht hpos
    exact ⟨ht, hpos⟩
  have hcl : baseParameter s ∈ closure U := mem_closure_of_tendsto hlim hmem
  have hUne : U.Nonempty := by
    obtain ⟨t, ht⟩ := hmem.exists
    exact ⟨path t, ht⟩
  refine ⟨C, U, hUo, hUne, inter_subset_left, hcl, C.state_base, C.continuousOn_state,
    C.continuousOn_state.comp continuous_reverseParameter.continuousOn C.reverse_mem, ?_⟩
  intro p hp
  have hp' := C.reverse_mem p hp.1
  exact ⟨C.state_actual hp.1, C.state_actual hp', C.distinct hp.1 (ne_of_gt hp.2),
    C.same_observation hp.1, C.recover_state hp.1, C.recover_state hp',
    C.continuousAt_recover hp.1, C.continuousAt_recover hp'⟩

/-- The literal pair of nonzero periodic trace tensors at chain length `n`.
Their projectors give the open collision chart, and the tensors are nonproportional. -/
theorem exists_actual_collision_family (n : ℕ) (hn : 7 ≤ n) :
    ∃ U : Set Parameter, ∃ x y : Parameter → Coord,
      IsOpen U ∧ U.Nonempty ∧
      Function.Injective (fun p : U => projector (traceWord 2 2 (2 + (n - 2)) (cores (x p)))) ∧
      ∀ p ∈ U,
        y p = conjugate (x p) ∧
        traceWord 2 2 (2 + (n - 2)) (cores (x p)) ≠ 0 ∧
        traceWord 2 2 (2 + (n - 2)) (cores (y p)) ≠ 0 ∧
        (∀ z : ℂ, traceWord 2 2 (2 + (n - 2)) (cores (y p)) ≠
          z • traceWord 2 2 (2 + (n - 2)) (cores (x p))) ∧
        normalizedMarginal (n - 2) (cores (y p)) = normalizedMarginal (n - 2) (cores (x p)) := by
  generalize h : n - 2 = m
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℕ, 3 ≤ s ∧ m = s + 2 := ⟨m - 2, by omega, by omega⟩
  obtain ⟨C, U, hUo, hUne, hUD, _, _, _, _, hU⟩ :=
    exists_five_parameter_actual_collisions s hs
  refine ⟨U, C.coord, C.coord ∘ reverseParameter, hUo, hUne, ?_, ?_⟩
  · intro p q h
    exact Subtype.ext ((C.recover_state (hUD p.property)).symm.trans
      ((congrArg C.recover h).trans (C.recover_state (hUD q.property))))
  · intro p hp
    have hp' := hUD hp
    have hrev := C.reverse_mem p hp'
    refine ⟨C.conjugate_coord p hp', C.trace_ne_zero p hp', C.trace_ne_zero _ hrev, ?_, ?_⟩
    · intro z hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hz
        exact C.trace_ne_zero _ hrev hz
      apply (hU p hp).2.2.1
      change projector (traceWord 2 2 _ (cores (C.coord (reverseParameter p)))) =
        projector (traceWord 2 2 _ (cores (C.coord p)))
      exact (congrArg projector hz).trans (projector_scale _ hz0)
    · have h := (hU p hp).2.2.2.1
      simpa only [CollisionChart.state, chartProjector, twoSiteObservation_traceWord,
        Function.comp_apply] using h

#print axioms exists_five_parameter_actual_collisions
#print axioms exists_actual_collision_family

end

end D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity
