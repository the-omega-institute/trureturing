/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Stability
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Stability
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: The cutoff payoff gap controls distance to the optimal moment interval. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.Derivatives

/-! # Stability of the cutoff moment interval -/

open MeasureTheory Set
open CostTransport.JointCappedCompactDual CostTransport.JointCappedMeasureCutoff
open CostTransport.JointCappedCutoffLoss CostTransport.JointCappedTwoAtom
open CostTransport.JointCappedZeroMoments

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem real_apply_mono {X : Type*} [MeasurableSpace X] {U V : Measure X}
    [IsFiniteMeasure V] (h : U ≤ V) (s : Set X) : U.real s ≤ V.real s :=
  ENNReal.toReal_mono (measure_ne_top V s) (h s)

private theorem exists_prescribed_submeasure {X : Type*} [MeasurableSpace X]
    (V : Measure X) [IsFiniteMeasure V] {v : ℝ}
    (hv : 0 ≤ v) (hV : v ≤ V.real univ) :
    ∃ U : Measure X, U ≤ V ∧ U.real univ = v := by
  obtain ⟨θ, _, hle, hmass⟩ :=
    exists_partial_restrict V (s := ∅) (t := univ)
      MeasurableSet.univ (empty_disjoint _) (by simpa using hv) (by simpa using hV)
  exact ⟨V.restrict ∅ + θ • V.restrict univ, hle, hmass⟩

/-- Resize within a finite cap, retaining the smaller of the two nested measures. -/
private theorem exists_nested_resize {X : Type*} [MeasurableSpace X]
    (G H : Measure X) [IsFiniteMeasure H] (hGH : G ≤ H)
    {v : ℝ} (hv : 0 ≤ v) (hH : v ≤ H.real univ) :
    ∃ W U : Measure X, W ≤ H ∧ W.real univ = v ∧
      U ≤ G ∧ U ≤ W ∧ U.real univ = min (G.real univ) v := by
  let : IsFiniteMeasure G := isFiniteMeasure_of_le H hGH
  by_cases h : G.real univ ≤ v
  · let R := H - G
    have hsplit : R + G = H := Measure.sub_add_cancel_of_le hGH
    have hmass : R.real univ + G.real univ = H.real univ := by
      rw [← measureReal_add_apply, hsplit]
    obtain ⟨E, hE, he⟩ := exists_prescribed_submeasure R
      (v := v - G.real univ) (sub_nonneg.mpr h) (by linarith)
    let : IsFiniteMeasure E := isFiniteMeasure_of_le R hE
    refine ⟨E + G, G, (add_le_add_left hE G).trans_eq hsplit, ?_,
      le_rfl, Measure.le_add_left le_rfl, (min_eq_left h).symm⟩
    rw [measureReal_add_apply, he]
    ring
  · obtain ⟨W, hW, hw⟩ := exists_prescribed_submeasure G hv (le_of_not_ge h)
    exact ⟨W, W, hW.trans hGH, hw, hW, le_rfl,
      hw.trans (min_eq_right (le_of_not_ge h)).symm⟩

private theorem real_sub_add {X : Type*} [MeasurableSpace X] {U V : Measure X}
    [IsFiniteMeasure V] (hUV : U ≤ V) (s : Set X) :
    (V - U).real s + U.real s = V.real s := by
  let : IsFiniteMeasure U := isFiniteMeasure_of_le V hUV
  rw [← measureReal_add_apply, Measure.sub_add_cancel_of_le hUV]

/-- A finite-cap repair across a measurable three-set partition. -/
private theorem exists_fixed_mass_repair {X : Type*} [MeasurableSpace X]
    (C N : Measure X) [IsFiniteMeasure C] (hNC : N ≤ C)
    {S L A : Set X} (hS : MeasurableSet S) (hL : MeasurableSet L)
    (hSL : Disjoint S L) (hpart : S ∪ L = Aᶜ) {m : ℝ}
    (hm : N.real univ = m) (hlo : C.real S ≤ m) (hhi : m ≤ C.real (S ∪ L)) :
    ∃ N' Q : Measure X, N' ≤ C ∧ N'.real univ = m ∧ N' A = 0 ∧
      N'.restrict S = C.restrict S ∧ (C - N') S = 0 ∧
      Q ≤ N ∧ Q ≤ N' ∧
      (N - Q).real univ = max (N.real A) ((C - N).real S) ∧
      (N' - Q).real univ = max (N.real A) ((C - N).real S) := by
  let : IsFiniteMeasure N := isFiniteMeasure_of_le C hNC
  have hA : MeasurableSet A := by
    have hAc : MeasurableSet Aᶜ := hpart ▸ hS.union hL
    simpa only [compl_compl] using hAc.compl
  rw [measureReal_union hSL hL] at hhi
  have hNsplit : N.real S + N.real L + N.real A = m := by
    rw [← measureReal_union hSL hL, hpart, ← measureReal_union
      (disjoint_compl_left : Disjoint Aᶜ A) hA, compl_union_self, hm]
  obtain ⟨W, U, hW, hw, hUN, hUW, hu⟩ :=
    exists_nested_resize (N.restrict L) (C.restrict L)
      (Measure.restrict_mono_measure hNC L) (v := m - C.real S) (sub_nonneg.mpr hlo)
      (by rw [measureReal_restrict_apply_univ]; linarith)
  let N' := C.restrict S + W
  let Q := N.restrict S + U
  have hN'C : N' ≤ C := calc
    N' ≤ C.restrict S + C.restrict L := add_le_add_right hW _
    _ = C.restrict (S ∪ L) := (Measure.restrict_union hSL hL).symm
    _ ≤ C := Measure.restrict_le_self
  let : IsFiniteMeasure W := isFiniteMeasure_of_le (C.restrict L) hW
  let : IsFiniteMeasure U := isFiniteMeasure_of_le (N.restrict L) hUN
  let : IsFiniteMeasure N' := isFiniteMeasure_of_le C hN'C
  have hN'm : N'.real univ = m := by
    dsimp only [N']
    rw [measureReal_add_apply, measureReal_restrict_apply_univ, hw]
    ring
  have hQNor : Q ≤ N := calc
    Q ≤ N.restrict S + N.restrict L := add_le_add_right hUN _
    _ = N.restrict (S ∪ L) := (Measure.restrict_union hSL hL).symm
    _ ≤ N := Measure.restrict_le_self
  have hQN' : Q ≤ N' := add_le_add (Measure.restrict_mono_measure hNC S) hUW
  have hN'A : N' A = 0 := by
    have hadd : N' ≤ C.restrict (S ∪ L) := by
      rw [Measure.restrict_union hSL hL]
      exact add_le_add_right hW _
    apply le_antisymm ((hadd A).trans_eq ?_) (by positivity)
    rw [Measure.restrict_apply hA, hpart, inter_compl_self, measure_empty]
  have hN'S : N'.restrict S = C.restrict S := by
    have hWS : W.restrict S = 0 := by
      apply le_antisymm ((Measure.restrict_mono_measure hW S).trans_eq ?_) (Measure.zero_le _)
      rw [Measure.restrict_restrict hS, hSL.inter_eq, Measure.restrict_empty]
    simp [N', Measure.restrict_add, Measure.restrict_restrict hS, hWS]
  have hQm : Q.real univ = N.real S + min (N.real L) (m - C.real S) := by
    dsimp only [Q]
    rw [measureReal_add_apply, measureReal_restrict_apply_univ, hu,
      measureReal_restrict_apply_univ]
  have hβ := real_sub_add hNC S
  have hQmass : Q.real univ + max (N.real A) ((C - N).real S) = m := by
    rw [hQm]
    by_cases h : N.real A ≤ (C - N).real S
    · rw [max_eq_right h, min_eq_right (by linarith)]
      linarith
    · have h' := le_of_not_ge h
      rw [max_eq_left h', min_eq_left (by linarith)]
      linarith
  refine ⟨N', Q, hN'C, hN'm, hN'A, hN'S, ?_, hQNor, hQN', ?_, ?_⟩
  · exact Measure.sub_apply_eq_zero_of_restrict_le_restrict hN'S.ge hS
  · have h := real_sub_add hQNor univ
    linarith
  · have h := real_sub_add hQN' univ
    linarith


/-- Both residual moments lie in the same interval of length diameter times residual mass. -/
private theorem moment_displacement_of_common {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {N N' Q : Measure ℝ} [IsFiniteMeasure N] [IsFiniteMeasure N']
    (hNK : ∀ᵐ x ∂N, x ∈ K) (hN'K : ∀ᵐ x ∂N', x ∈ K)
    (hQN : Q ≤ N) (hQN' : Q ≤ N') {r : ℝ}
    (hN : (N - Q).real univ = r) (hN' : (N' - Q).real univ = r) :
    |(∫ x, x ∂N') - ∫ x, x ∂N| ≤ Metric.diam K * r := by
  let : IsFiniteMeasure Q := isFiniteMeasure_of_le N hQN
  obtain ⟨l, hl, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  have hr : 0 ≤ r := hN ▸ measureReal_nonneg
  have diam : u - l ≤ Metric.diam K := by
    have hdist := Metric.dist_le_diam_of_mem hK.isBounded hu hl
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmin hu))] at hdist
  have iN : Integrable (fun x : ℝ => x) N :=
    supported_integrable hK continuous_id.continuousOn ⟨N, inferInstance⟩ hNK
  have iN' : Integrable (fun x : ℝ => x) N' :=
    supported_integrable hK continuous_id.continuousOn ⟨N', inferInstance⟩ hN'K
  have iQ := iN.mono_measure hQN
  have left := iN.mono_measure (Measure.sub_le (μ := N) (ν := Q))
  have right := iN'.mono_measure (Measure.sub_le (μ := N') (ν := Q))
  have hleft : (∫ x, x ∂N) = (∫ x, x ∂(N - Q)) + ∫ x, x ∂Q := by
    rw [← integral_add_measure left iQ, Measure.sub_add_cancel_of_le hQN]
  have hright : (∫ x, x ∂N') = (∫ x, x ∂(N' - Q)) + ∫ x, x ∂Q := by
    rw [← integral_add_measure right iQ, Measure.sub_add_cancel_of_le hQN']
  have bounds (M : Measure ℝ) [IsFiniteMeasure M] (hMK : ∀ᵐ x ∂M, x ∈ K)
      (iM : Integrable id M) (hM : M.real univ = r) :
      r * l ≤ (∫ x, x ∂M) ∧ (∫ x, x ∂M) ≤ r * u := by
    have lo := integral_mono_ae (integrable_const l) iM (hMK.mono fun x hx => hmin hx)
    have hi := integral_mono_ae iM (integrable_const u) (hMK.mono fun x hx => hmax hx)
    rw [integral_const, smul_eq_mul, hM] at lo hi
    exact ⟨lo, hi⟩
  have hleftI := bounds (N - Q) (ae_mono Measure.sub_le hNK) left hN
  have hrightI := bounds (N' - Q) (ae_mono Measure.sub_le hN'K) right hN'
  have hwidth := mul_le_mul_of_nonneg_right diam hr
  rw [sub_mul] at hwidth
  rw [hleft, hright, abs_le]
  constructor <;> linarith

/-- Apply the partition repair using any measurable version of the deficit on the carrier. -/
private theorem exists_cutoff_repair {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {d : ℝ → ℝ} (hd : ContinuousOn d K) (C N : Measure ℝ) [IsFiniteMeasure C]
    (suppC : ∀ᵐ x ∂C, x ∈ K) (hNC : N ≤ C) {τ m : ℝ}
    (hm : N.real univ = m) (hlo : C.real {x | τ < d x} ≤ m)
    (hhi : m ≤ C.real {x | τ ≤ d x}) :
    ∃ N' : Measure ℝ, N' ≤ C ∧ N'.real univ = m ∧ N' {x | d x < τ} = 0 ∧
      (C - N') {x | τ < d x} = 0 ∧
      |(∫ x, x ∂N') - ∫ x, x ∂N| ≤
        Metric.diam K * max (N.real {x | d x < τ}) ((C - N).real {x | τ < d x}) := by
  classical
  let f := K.piecewise d (fun _ => τ)
  have hf : Measurable f := hd.measurable_piecewise continuousOn_const hK.measurableSet
  have agree (M : Measure ℝ) (hMC : M ≤ C) (E : Set ℝ) :
      M (f ⁻¹' E) = M (d ⁻¹' E) := by
    apply measure_congr
    filter_upwards [ae_mono hMC suppC] with x hx
    simp [f, hx]
  have hSL : Disjoint (f ⁻¹' Ioi τ) (f ⁻¹' {τ}) :=
    disjoint_left.mpr fun x (hx : τ < f x) (he : f x = τ) => (ne_of_gt hx) he
  have hunion : f ⁻¹' Ioi τ ∪ f ⁻¹' {τ} = f ⁻¹' Ici τ := by
    ext x
    change τ < f x ∨ f x = τ ↔ τ ≤ f x
    constructor
    · rintro (hl | he)
      · exact hl.le
      · exact he.ge
    · exact fun h => h.lt_or_eq.imp_right Eq.symm
  have hpart : f ⁻¹' Ioi τ ∪ f ⁻¹' {τ} = (f ⁻¹' Iio τ)ᶜ := by
    rw [hunion]
    ext x
    change τ ≤ f x ↔ ¬ f x < τ
    exact not_lt.symm
  obtain ⟨N', Q, hN'C, hN'm, hbelow, _, habove, hQN, hQN', hrN, hrN'⟩ :=
    exists_fixed_mass_repair C N hNC (hf measurableSet_Ioi) (hf (measurableSet_singleton τ))
      hSL hpart hm
      (by rwa [Measure.real, agree C le_rfl (Ioi τ)])
      (by rwa [hunion, Measure.real, agree C le_rfl (Ici τ)])
  let : IsFiniteMeasure N := isFiniteMeasure_of_le C hNC
  let : IsFiniteMeasure N' := isFiniteMeasure_of_le C hN'C
  rw [agree N' hN'C (Iio τ)] at hbelow
  rw [agree (C - N') Measure.sub_le (Ioi τ)] at habove
  have h := moment_displacement_of_common hK hne (ae_mono hNC suppC) (ae_mono hN'C suppC)
    hQN hQN' hrN hrN'
  simp only [Measure.real, agree N hNC (Iio τ), agree (C - N) Measure.sub_le (Ioi τ)] at h
  exact ⟨N', hN'C, hN'm, hbelow, habove, h⟩


private theorem cutoff_violation_band {X : Type*} [MeasurableSpace X] {d : X → ℝ}
    (C N : Measure X) [IsFiniteMeasure C] (hNC : N ≤ C) (τ η : ℝ) :
    max (N.real {x | d x < τ}) ((C - N).real {x | τ < d x}) ≤
      max (C.real {x | 0 < τ - d x ∧ τ - d x < η})
          (C.real {x | 0 < d x - τ ∧ d x - τ < η}) +
        N.real {x | η ≤ τ - d x} + (C - N).real {x | η ≤ d x - τ} := by
  let : IsFiniteMeasure N := isFiniteMeasure_of_le C hNC
  have side (M : Measure X) [IsFiniteMeasure M] (hM : M ≤ C) (g : X → ℝ) :
      M.real {x | 0 < g x} ≤ C.real {x | 0 < g x ∧ g x < η} +
        M.real {x | η ≤ g x} := by
    calc
      _ ≤ M.real ({x | 0 < g x ∧ g x < η} ∪ {x | η ≤ g x}) :=
        measureReal_mono (fun x (hx : 0 < g x) =>
          if h : g x < η then Or.inl ⟨hx, h⟩ else Or.inr (le_of_not_gt h))
      _ ≤ _ := (measureReal_union_le _ _).trans
        (add_le_add (real_apply_mono hM _) le_rfl)
  have ha := side N hNC (fun x => τ - d x)
  have hs := side (C - N) Measure.sub_le (fun x => d x - τ)
  simp only [sub_pos] at ha hs ⊢
  apply max_le
  · linarith [le_max_left (C.real {x | d x < τ ∧ τ - d x < η})
      (C.real {x | τ < d x ∧ d x - τ < η}),
      measureReal_nonneg (μ := C - N) (s := {x | η ≤ d x - τ})]
  · linarith [le_max_right (C.real {x | d x < τ ∧ τ - d x < η})
      (C.real {x | τ < d x ∧ d x - τ < η}),
      measureReal_nonneg (μ := N) (s := {x | η ≤ τ - d x})]

private theorem addition_moment_bounds {K : Set ℝ} (hK : IsCompact K) {P : Measure ℝ}
    [IsFiniteMeasure P] (hPK : ∀ᵐ x ∂P, x ∈ K) {d : ℝ → ℝ} (hd : ContinuousOn d K)
    {l u η ω m : ℝ} (hl : l ∈ K) (hu : u ∈ K) (hω : 0 ≤ ω)
    (hm : P.real univ = m)
    (hnear : ∀ x ∈ K, d x < η → l - ω ≤ x ∧ x ≤ u + ω) :
    let e := m * ω + Metric.diam K * P.real {x | η ≤ d x}
    m * l - e ≤ (∫ x, x ∂P) ∧ (∫ x, x ∂P) ≤ m * u + e := by
  classical
  let f := K.piecewise d (fun _ => 0)
  have hf : Measurable f := hd.measurable_piecewise continuousOn_const hK.measurableSet
  have hi : Integrable (fun x : ℝ => x) P :=
    supported_integrable hK continuous_id.continuousOn ⟨P, inferInstance⟩ hPK
  let E := {x | η ≤ f x}
  have hE : MeasurableSet E := hf measurableSet_Ici
  let q : ℝ → ℝ := E.indicator (fun _ => Metric.diam K)
  have iq : Integrable q P := (integrable_const _).indicator hE
  have qmass : (∫ x, q x ∂P) = Metric.diam K * P.real {x | η ≤ d x} := by
    have hset : E =ᵐ[P] {x | η ≤ d x} := by
      filter_upwards [hPK] with x hx
      simp [E, f, hx]
    rw [show q = E.indicator (fun _ => Metric.diam K) from rfl,
      integral_indicator hE, setIntegral_const, smul_eq_mul, Measure.real,
      measure_congr hset, mul_comm]
    rfl
  have pointwise : ∀ᵐ x ∂P, l - ω - q x ≤ x ∧ x ≤ u + ω + q x := by
    filter_upwards [hPK] with x hx
    by_cases he : x ∈ E
    · have ldist := Metric.dist_le_diam_of_mem hK.isBounded hl hx
      have udist := Metric.dist_le_diam_of_mem hK.isBounded hx hu
      rw [Real.dist_eq] at ldist udist
      have ldist' := (le_abs_self (l - x)).trans ldist
      have udist' := (le_abs_self (x - u)).trans udist
      simp only [q, indicator_of_mem he]
      exact ⟨by linarith, by linarith⟩
    · have hlt : d x < η := by
        simpa [E, f, hx, not_le] using he
      simpa only [q, indicator_of_notMem he, sub_zero, add_zero] using hnear x hx hlt
  have hleft := integral_mono_ae ((integrable_const (l - ω)).sub iq) hi
    (pointwise.mono fun x hx => hx.1)
  have hright := integral_mono_ae hi ((integrable_const (u + ω)).add iq)
    (pointwise.mono fun x hx => hx.2)
  change (∫ x, (l - ω) - q x ∂P) ≤ (∫ x, x ∂P) at hleft
  change (∫ x, x ∂P) ≤ (∫ x, (u + ω) + q x ∂P) at hright
  rw [integral_sub (integrable_const _) iq, integral_const, smul_eq_mul, hm, qmass] at hleft
  rw [integral_add (integrable_const _) iq, integral_const, smul_eq_mul, hm, qmass] at hright
  dsimp only
  constructor <;> linarith



private theorem near_contact_modulus {K : Set ℝ} (hK : IsCompact K) {d : ℝ → ℝ}
    {l u η : ℝ} (hl : l ∈ K) (hlu : l ≤ u) (hlnear : d l < η) :
    let ω := sSup ((fun x : ℝ => Metric.infDist x (Icc l u)) '' {x ∈ K | d x < η})
    0 ≤ ω ∧ ∀ x ∈ K, d x < η → l - ω ≤ x ∧ x ≤ u + ω := by
  dsimp only
  let V := (fun x : ℝ => Metric.infDist x (Icc l u)) '' {x ∈ K | d x < η}
  have bdd : BddAbove V := by
    refine ⟨Metric.diam K, ?_⟩
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
    exact (Metric.infDist_le_dist_of_mem (left_mem_Icc.mpr hlu)).trans
      (Metric.dist_le_diam_of_mem hK.isBounded hx hl)
  have hsup (x : ℝ) (hx : x ∈ K) (hnear : d x < η) :
      Metric.infDist x (Icc l u) ≤ sSup V := le_csSup bdd ⟨x, ⟨hx, hnear⟩, rfl⟩
  refine ⟨Metric.infDist_nonneg.trans (hsup l hl hlnear), ?_⟩
  intro x hx hn
  have hlo : l - x ≤ Metric.infDist x (Icc l u) := by
    apply (Metric.le_infDist (nonempty_Icc.mpr hlu)).2
    intro y hy
    rw [Real.dist_eq, abs_sub_comm]
    exact (sub_le_sub_right hy.1 x).trans (le_abs_self _)
  have hhi : x - u ≤ Metric.infDist x (Icc l u) := by
    apply (Metric.le_infDist (nonempty_Icc.mpr hlu)).2
    intro y hy
    rw [Real.dist_eq]
    exact (sub_le_sub_left hy.2 x).trans (le_abs_self _)
  change l - sSup V ≤ x ∧ x ≤ u + sSup V
  constructor <;> linarith [hsup x hx hn]

private theorem distance_interval_of_bounds {x l u r : ℝ} (hlu : l ≤ u)
    (hl : l - r ≤ x) (hu : x ≤ u + r) (hr : 0 ≤ r) :
    Metric.infDist x (Icc l u) ≤ r := by
  by_cases hlo : x < l
  · apply (Metric.infDist_le_dist_of_mem (left_mem_Icc.mpr hlu)).trans
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo.le)]
    linarith
  · by_cases hhi : u < x
    · apply (Metric.infDist_le_dist_of_mem (right_mem_Icc.mpr hlu)).trans
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hhi.le)]
      linarith
    · rw [Metric.infDist_zero_of_mem (show x ∈ Icc l u from
        ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩)]
      exact hr

/-- A fixed-slope payoff gap bounds the distance of a first-moment difference to the
interval attained by exact optimizers. -/
theorem qualifying_cutoff_moment_stability {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ η : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hτ : 0 ≤ τ) (hη : 0 < η)
    (htail : (C : Measure ℝ).real {x | τ < gap F b top x} ≤ B)
    (hfill : τ = 0 ∨ B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x})
    (p n : FiniteMeasure ℝ) (hpn : Feasible K C (2 * B) p n) :
    let d := gap F b top
    let m := if τ = 0 then min B (C.mass : ℝ) else B
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    let δ := v - (readoutDifference F p n - b * momentDefect p n)
    ∃ l u : ℝ, IsLeast (contactSet K F b top) l ∧ IsGreatest (contactSet K F b top) u ∧
      let ω := sSup ((fun x : ℝ => Metric.infDist x (Icc l u)) '' {x ∈ K | d x < η})
      Metric.infDist (momentDefect p n) (activeDefects K F C B b v) ≤
        m * ω + Metric.diam K *
          (min m (max ((C : Measure ℝ).real {x | 0 < τ - d x ∧ τ - d x < η})
            ((C : Measure ℝ).real {x | 0 < d x - τ ∧ d x - τ < η})) + δ / η) := by
  classical
  let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
  let m := if τ = 0 then min B (C.mass : ℝ) else B
  let T := {x ∈ K | d x = 0}
  let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
  let δ := v - (readoutDifference F p n - b * momentDefect p n)
  let J := activeDefects K F C B b v
  let H := (C : Measure ℝ)
  change H.real {x | τ < d x} ≤ B at htail
  change τ = 0 ∨ B ≤ H.real {x | τ ≤ d x} at hfill
  have hd : ContinuousOn d K := continuousOn_const.sub
    (hF.sub (continuousOn_const.mul continuous_id.continuousOn))
  have hbounds : H.real {x | τ < d x} ≤ m ∧ m ≤ H.real {x | τ ≤ d x} := by
    by_cases hzero : τ = 0
    · subst τ
      have h := CostTransport.JointCappedZeroMoments.saturated_mass_bounds suppC htop htail
      simpa only [m, ite_eq_left rfl, H, d, CostTransport.JointCappedZeroMoments.gap] using h.2
    · simpa [m, hzero] using And.intro htail (hfill.resolve_left hzero)
  obtain ⟨hstrict, hclosed⟩ := hbounds
  have hm₀ : 0 ≤ m := measureReal_nonneg.trans hstrict
  have hmB : m ≤ B := by by_cases h : τ = 0 <;> simp [m, h]
  have hmC : m ≤ (C.mass : ℝ) :=
    hclosed.trans (by rw [← mass_real]; exact measureReal_mono (subset_univ _))
  have hτm : τ = 0 ∨ m = B := by
    by_cases h : τ = 0
    · exact Or.inl h
    · exact Or.inr (by simp [m, h])
  have hhalf : (2 * B) / 2 = B := by ring
  have hpm : (p.mass : ℝ) ≤ m := by
    by_cases hzero : τ = 0
    · simpa [m, hzero] using mass_le_budget_cap hpn
    · simpa [m, hzero, hhalf] using hpn.2.2.2
  obtain ⟨l, u, lo, hi, hl, hu, _, _, _, hface⟩ :=
    qualifying_cutoff_defect_interval hK hF suppC htopK htop hτ htail hfill
  let s := ∫ x, x ∂H.restrict {x | τ < d x}
  let lower := m * l - (s + hi)
  let upper := m * u - (s + lo)
  have hJfull : J = Icc lower upper := hface
  let ω := sSup ((fun x : ℝ => Metric.infDist x (Icc l u)) '' {x ∈ K | d x < η})
  have hlu : l ≤ u := hl.2 hu.1
  obtain ⟨hω, hnear⟩ := near_contact_modulus hK (d := d) hl.1.1 hlu (hl.1.2.trans_lt hη)
  obtain ⟨r, _, hpad, hP, hN, hmom, hread⟩ :=
    exists_common_padding hK hF suppC hpn hpm hmB hmC
  let P := ((p + r : FiniteMeasure ℝ) : Measure ℝ)
  let N := ((n + r : FiniteMeasure ℝ) : Measure ℝ)
  let R := H - N
  obtain ⟨M, hMC, hMm, hbelow, habove, hmomM⟩ :=
    exists_cutoff_repair hK ⟨top, htopK⟩ hd H N suppC hpad.2.1
      ((mass_real _).trans hN) hstrict hclosed
  let : IsFiniteMeasure M := isFiniteMeasure_of_le H hMC
  let N' : FiniteMeasure ℝ := ⟨M, inferInstance⟩
  have hN' : (N'.mass : ℝ) = m := (mass_real N').symm.trans hMm
  let a := ∫ x, x ∂M
  have opt_endpoint (t : ℝ) (ht : t ∈ T) : m * t - a ∈ J := by
    let P' := atom m t
    have hP' := atom_mass hm₀ t
    have hf : Feasible K C (2 * B) P' N' :=
      ⟨atom_supported ht.1 m, hMC, NNReal.eq (hP'.trans hN'.symm), by rwa [hhalf, hP']⟩
    have heq := (fixed_slope_eq_cutoff_cost_iff hK F hF C suppC
      (2 * B) b top τ htop hτ P' N' hf).2
    rw [hhalf] at heq
    have hsupp : ∀ᵐ x ∂(P' : Measure ℝ), d x = 0 :=
      (atom_supported (K := T) ht m).mono fun _ hx => hx.2
    refine ⟨P', N', hf, heq ⟨hsupp, hτm.imp_right (hP'.trans ·), hbelow, habove⟩, ?_⟩
    change (∫ x, x ∂(atom m t : Measure ℝ)) - a = m * t - a
    exact congrArg (fun x => x - a) (integral_atom id hm₀ t)
  have hleft := opt_endpoint l hl.1
  have hright := opt_endpoint u hu.1
  rw [hJfull] at hleft hright
  have hLU : lower ≤ upper := hleft.1.trans hleft.2
  let nearA := H.real {x | 0 < τ - d x ∧ τ - d x < η}
  let nearS := H.real {x | 0 < d x - τ ∧ d x - τ < η}
  let farP := P.real {x | η ≤ d x}
  let farA := N.real {x | η ≤ τ - d x}
  let farS := R.real {x | η ≤ d x - τ}
  have hfars : farP + farA + farS ≤ δ / η := by
    have h := fixed_slope_violation_mass_le hK F hF C suppC (2 * B) b top τ
      htop hτ (p + r) (n + r) hpad η hη
    dsimp only at h
    rwa [hhalf, hread, hmom] at h
  have hbad := cutoff_violation_band (d := d) H N hpad.2.1 τ η
  have hmass : max (N.real {x | d x < τ}) (R.real {x | τ < d x}) ≤ m :=
    max_le ((measureReal_mono (subset_univ _)).trans ((mass_real _).trans hN).le)
      ((real_apply_mono Measure.sub_le _).trans hstrict)
  let near := min m (max nearA nearS)
  have hbad' : max (N.real {x | d x < τ}) (R.real {x | τ < d x}) ≤ near + farA + farS := by
    rcases le_total m (max nearA nearS) with h | h
    · dsimp only [near]
      rw [min_eq_left h]
      linarith [measureReal_nonneg (μ := N) (s := {x | η ≤ τ - d x}),
        measureReal_nonneg (μ := R) (s := {x | η ≤ d x - τ})]
    · simpa only [near, min_eq_right h] using hbad
  have hmove : |a - ∫ x, x ∂N| ≤ Metric.diam K * (near + farA + farS) :=
    hmomM.trans (mul_le_mul_of_nonneg_left hbad' Metric.diam_nonneg)
  have hadd := addition_moment_bounds hK (P := P) hpad.1 hd hl.1.1 hu.1.1 hω
    ((mass_real _).trans hP) hnear
  let bound := m * ω + Metric.diam K * (near + δ / η)
  have hsum : m * ω + Metric.diam K * farP +
      Metric.diam K * (near + farA + farS) ≤ bound := by
    have h := mul_le_mul_of_nonneg_left hfars (Metric.diam_nonneg (s := K))
    simp only [bound, mul_add] at h ⊢
    linarith
  have hx : momentDefect p n = (∫ x, x ∂P) - ∫ x, x ∂N := hmom.symm
  have hlower : lower - bound ≤ momentDefect p n := by
    rw [hx]
    linarith [hleft.1, hadd.1, (abs_le.mp hmove).1]
  have hupper : momentDefect p n ≤ upper + bound := by
    rw [hx]
    linarith [hright.2, hadd.2, (abs_le.mp hmove).2]
  have hdist : Metric.infDist (momentDefect p n) J ≤ bound := by
    rw [hJfull]
    have hω' : 0 ≤ ω := hω
    have hfarP : 0 ≤ farP := measureReal_nonneg
    have hmove₀ := (abs_nonneg _).trans hmove
    have h₁ := mul_nonneg hm₀ hω'
    have h₂ := mul_nonneg (Metric.diam_nonneg (s := K)) hfarP
    exact distance_interval_of_bounds hLU hlower hupper (by linarith)
  exact ⟨l, u, hl, hu, hdist⟩

end CostTransport.CutoffEnvelope
