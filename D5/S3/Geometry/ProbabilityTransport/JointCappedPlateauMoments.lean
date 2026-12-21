/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedPlateauMoments
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Matching first moments at a positive cutoff for compact finite caps. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedCutoffLoss
import D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom

open scoped Pointwise

open MeasureTheory Set
open scoped ENNReal NNReal
open CostTransport.JointCappedCompactDual CostTransport.JointCappedMeasureCutoff

set_option autoImplicit false

namespace CostTransport.JointCappedPlateauMoments

private theorem exists_exact_upper_fill {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (hf : Measurable f)
    {m : ℝ} (hm : 0 < m) (hmC : m < C.real univ) :
    ∃ q : ℝ, ∃ θ : ℝ≥0∞, θ ≤ 1 ∧
      let R := C.restrict {x | q < f x} + θ • C.restrict {x | f x = q}
      R ≤ C ∧ R.real univ = m := by
  let ν := (C univ)⁻¹ • C.map f
  have hmass : 0 < C.real univ := hm.trans hmC
  have hzero : C univ ≠ 0 := fun h => hmass.ne' (by simp [Measure.real_def, h])
  have hfin := measure_ne_top C univ
  let : IsProbabilityMeasure ν := ⟨by
    change (C univ)⁻¹ * C.map f univ = 1
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, ENNReal.inv_mul_cancel hzero hfin]⟩
  let p := m / C.real univ
  let q := ν.quantile (1 - p)
  have tail := CostTransport.OneSidedSurvivalCorrection.quantile_tail_bounds ν
    (show 0 < p from div_pos hm hmass) (show p < 1 from (div_lt_one hmass).2 hmC)
  change ν.real (Ioi q) ≤ p ∧ p ≤ ν.real (Ici q) at tail
  have tail_eq (E : Set ℝ) (hE : MeasurableSet E) :
      ν.real E = C.real (f ⁻¹' E) / C.real univ := by
    change ((C univ)⁻¹ • C.map f).real E = _
    rw [measureReal_ennreal_smul_apply, map_measureReal_apply hf hE, ENNReal.toReal_inv]
    simp [Measure.real_def, div_eq_mul_inv, mul_comm]
  rw [tail_eq _ measurableSet_Ioi, tail_eq _ measurableSet_Ici] at tail
  have hlo : C.real (f ⁻¹' Ioi q) ≤ m := (div_le_div_iff_of_pos_right hmass).mp tail.1
  have hhi : m ≤ C.real (f ⁻¹' Ici q) := (div_le_div_iff_of_pos_right hmass).mp tail.2
  have het : MeasurableSet (f ⁻¹' {q}) := hf (measurableSet_singleton q)
  have hdis : Disjoint (f ⁻¹' Ioi q) (f ⁻¹' {q}) :=
    disjoint_left.mpr (fun x hx hy => (ne_of_gt hx) hy)
  have hun : (f ⁻¹' Ioi q) ∪ (f ⁻¹' {q}) = f ⁻¹' Ici q := by
    ext x
    simp only [mem_union, mem_preimage, mem_Ioi, mem_Ici, mem_singleton_iff]
    exact ⟨fun h => h.elim le_of_lt Eq.ge, fun h => h.lt_or_eq.imp_right Eq.symm⟩
  have hadd := measureReal_add_apply
    (μ₁ := C.restrict (f ⁻¹' Ioi q)) (μ₂ := C.restrict (f ⁻¹' {q})) (s := univ)
  rw [← Measure.restrict_union hdis het, measureReal_restrict_apply_univ, hun,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ] at hadd
  obtain ⟨θ, hθ, hR, hRm⟩ := exists_partial_restrict C het hdis hlo (hhi.trans_eq hadd)
  exact ⟨q, θ, hθ, hR, hRm⟩

private theorem upper_fill_is_max {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (hf : Measurable f)
    (ifC : Integrable f C) (q : ℝ) (θ : ℝ≥0∞)
    {m : ℝ}
    (hR : C.restrict {x | q < f x} + θ • C.restrict {x | f x = q} ≤ C)
    (hm : (C.restrict {x | q < f x} + θ • C.restrict {x | f x = q}).real univ = m)
    {N : Measure X} (hN : N ≤ C) (hmN : N.real univ = m) :
    (∫ x, f x ∂N) ≤ ∫ x, f x ∂(C.restrict {x | q < f x} + θ • C.restrict {x | f x = q}) := by
  let s := f ⁻¹' Ioi q
  let t := f ⁻¹' {q}
  let R := C.restrict s + θ • C.restrict t
  let g := fun x => max (f x - q) 0
  have ig : Integrable g C := (ifC.sub (integrable_const q)).sup (integrable_const 0)
  have hNR : N ≤ C := hN
  let : IsFiniteMeasure N := isFiniteMeasure_of_le C hNR
  let : IsFiniteMeasure R := isFiniteMeasure_of_le C hR
  have lower : (∫ x, f x ∂N) ≤ ∫ x, (q + g x) ∂N := by
    refine integral_mono (ifC.mono_measure hN)
      ((integrable_const q).add (ig.mono_measure hN)) (fun x => ?_)
    have hx : f x - q ≤ g x := le_max_left _ _
    linarith
  have mono : (∫ x, g x ∂N) ≤ ∫ x, g x ∂C :=
    integral_mono_measure hN (Filter.Eventually.of_forall (fun x => le_max_right _ _)) ig
  have hs : MeasurableSet s := hf measurableSet_Ioi
  have ht : MeasurableSet t := hf (measurableSet_singleton q)
  have offt : ∀ᵐ x ∂(θ • C.restrict t), g x = 0 := by
    apply Measure.ae_smul_measure _ _
    filter_upwards [ae_restrict_mem (μ := C) ht] with x hx
    have hfx : f x = q := hx
    simp [g, hfx]
  have offs : (∫ x in sᶜ, g x ∂C) = 0 := by
    have hz : ∀ᵐ x ∂C.restrict sᶜ, g x = 0 := by
      filter_upwards [ae_restrict_mem (μ := C) hs.compl] with x hx
      have hfx : f x ≤ q := le_of_not_gt hx
      exact max_eq_right (sub_nonpos.mpr hfx)
    simpa using integral_congr_ae hz
  have iθ : Integrable g (θ • C.restrict t) :=
    (integrable_congr offt).2 (integrable_zero _ _ _)
  have gR : (∫ x, g x ∂R) = ∫ x, g x ∂C := by
    change (∫ x, g x ∂(C.restrict s + θ • C.restrict t)) = _
    have hz : (∫ x, g x ∂(θ • C.restrict t)) = 0 := by
      simpa using integral_congr_ae offt
    rw [integral_add_measure (ig.mono_measure Measure.restrict_le_self) iθ, hz, add_zero]
    simpa only [offs, add_zero] using integral_add_compl hs ig
  have fR : ∀ᵐ x ∂R, f x = q + g x := by
    change ∀ᵐ x ∂(C.restrict s + θ • C.restrict t), _
    rw [ae_add_measure_iff]
    constructor
    · filter_upwards [ae_restrict_mem (μ := C) hs] with x hx
      have hfx : q < f x := hx
      dsimp [g]
      rw [max_eq_left (sub_nonneg.mpr hfx.le)]
      ring
    · apply Measure.ae_smul_measure _ _
      filter_upwards [ae_restrict_mem (μ := C) ht] with x hx
      have hfx : f x = q := hx
      simp [g, hfx]
  rw [integral_add (integrable_const q) (ig.mono_measure hN), integral_const, smul_eq_mul,
    hmN] at lower
  change (∫ x, f x ∂N) ≤ ∫ x, f x ∂R
  have igR : Integrable g R := ig.mono_measure hR
  rw [integral_congr_ae fR, integral_add (integrable_const q) igR,
    integral_const, smul_eq_mul, show R.real univ = m from hm, gR]
  linarith

/-- An upper coordinate fill of exact prescribed mass attains the largest integral. -/
theorem exists_greatest_upper_fill {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (hf : Measurable f)
    (ifC : Integrable f C) {m : ℝ} (hm : 0 < m) (hmC : m < C.real univ) :
    ∃ q : ℝ, ∃ θ : ℝ≥0∞, θ ≤ 1 ∧
      let R := C.restrict {x | q < f x} + θ • C.restrict {x | f x = q}
      R ≤ C ∧ R.real univ = m ∧
        ∀ N : Measure X, N ≤ C → N.real univ = m → (∫ x, f x ∂N) ≤ ∫ x, f x ∂R := by
  obtain ⟨q, θ, hθ, hR, hmR⟩ := exists_exact_upper_fill C hf hm hmC
  exact ⟨q, θ, hθ, hR, hmR, fun _ hN hmN => upper_fill_is_max C hf ifC q θ hR hmR hN hmN⟩

/-- A lower coordinate fill of exact prescribed mass attains the smallest integral. -/
theorem exists_least_lower_fill {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (hf : Measurable f)
    (ifC : Integrable f C) {m : ℝ} (hm : 0 < m) (hmC : m < C.real univ) :
    ∃ q : ℝ, ∃ θ : ℝ≥0∞, θ ≤ 1 ∧
      let R := C.restrict {x | f x < q} + θ • C.restrict {x | f x = q}
      R ≤ C ∧ R.real univ = m ∧
        ∀ N : Measure X, N ≤ C → N.real univ = m → (∫ x, f x ∂R) ≤ ∫ x, f x ∂N := by
  obtain ⟨q, θ, hθ, hR, hmR, hmax⟩ := exists_greatest_upper_fill C hf.neg ifC.neg hm hmC
  have hs : {x | q < (-f) x} = {x | f x < -q} := by
    ext x
    change q < -f x ↔ f x < -q
    constructor <;> intro h <;> linarith
  have ht : {x | (-f) x = q} = {x | f x = -q} := by ext x; exact neg_eq_iff_eq_neg
  rw [hs, ht] at hR hmR hmax
  refine ⟨-q, θ, hθ, hR, hmR, fun N hN hmN => ?_⟩
  have h := hmax N hN hmN
  simp only [Pi.neg_apply, integral_neg] at h
  exact neg_le_neg_iff.mp h

private theorem real_mass_eq_of_zero {X : Type*} [MeasurableSpace X]
    (N : Measure X) [IsFiniteMeasure N] (h : N.real univ = 0) : N = 0 :=
  Measure.measure_univ_eq_zero.mp ((ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right
    (measure_ne_top N univ))

private theorem eq_of_le_of_real_mass_eq {X : Type*} [MeasurableSpace X]
    {N C : Measure X} [IsFiniteMeasure C] (hN : N ≤ C)
    (hm : N.real univ = C.real univ) : N = C := by
  let : IsFiniteMeasure N := isFiniteMeasure_of_le C hN
  exact Measure.eq_of_le_of_measure_univ_eq hN
    ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top N univ) (measure_ne_top C univ)).mp hm)

private noncomputable def mixMeasure {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (a b : ℝ) : Measure X :=
  ENNReal.ofReal a • P + ENNReal.ofReal b • Q

private theorem mix_le {X : Type*} [MeasurableSpace X] {P Q C : Measure X}
    (hP : P ≤ C) (hQ : Q ≤ C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : mixMeasure P Q a b ≤ C := by
  refine Measure.le_iff'.2 (fun s => ?_)
  rw [mixMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal a * C s + ENNReal.ofReal b * C s :=
      by gcongr
    _ = C s := by rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

private theorem mix_mass {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (mixMeasure P Q a b).real univ = a * P.real univ + b * Q.real univ := by
  have iP : IsFiniteMeasure (ENNReal.ofReal a • P) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have iQ : IsFiniteMeasure (ENNReal.ofReal b • Q) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [mixMeasure, measureReal_add_apply, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private theorem mix_integral {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    {P Q : Measure X} (iP : Integrable f P) (iQ : Integrable f Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x, f x ∂(mixMeasure P Q a b)) = a * (∫ x, f x ∂P) + b * ∫ x, f x ∂Q := by
  rw [mixMeasure, integral_add_measure (iP.smul_measure ENNReal.ofReal_ne_top)
    (iQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

private theorem exists_mix_coefficients {lo hi z : ℝ} (hz : z ∈ Icc lo hi) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * lo + b * hi = z := by
  rcases lt_or_eq_of_le (hz.1.trans hz.2) with h | h
  · let b := (z - lo) / (hi - lo)
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr h.le)
    have hb' : b ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (by linarith [hz.2])
    have heq : b * (hi - lo) = z - lo := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
    exact ⟨1 - b, b, by linarith, hb, by ring, by nlinarith only [heq]⟩
  · have hz' : lo = z := le_antisymm hz.1 (hz.2.trans_eq h.symm)
    exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simpa using hz'⟩

/-- Integrals attained by submeasures of prescribed total mass. -/
def AttainableIntegral {X : Type*} [MeasurableSpace X]
    (C : Measure X) (f : X → ℝ) (m : ℝ) : Set ℝ :=
  {z | ∃ N : Measure X, N ≤ C ∧ N.real univ = m ∧ (∫ x, f x ∂N) = z}

private theorem attainable_integral_zero {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] (f : X → ℝ) :
    AttainableIntegral C f 0 = Icc 0 0 := by
  ext z
  constructor
  · rintro ⟨N, hN, hm, hz⟩
    let : IsFiniteMeasure N := isFiniteMeasure_of_le C hN
    rw [real_mass_eq_of_zero N hm, integral_zero_measure] at hz
    simp [← hz]
  · intro hz
    have hz' : z = 0 := le_antisymm hz.2 hz.1
    exact ⟨0, C.zero_le, by simp, by simp [hz']⟩

private theorem attainable_integral_full {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] (f : X → ℝ) :
    AttainableIntegral C f (C.real univ) = Icc (∫ x, f x ∂C) (∫ x, f x ∂C) := by
  ext z
  constructor
  · rintro ⟨N, hN, hm, hz⟩
    rw [eq_of_le_of_real_mass_eq hN hm] at hz
    simp [← hz]
  · intro hz
    exact ⟨C, le_rfl, rfl, le_antisymm hz.1 hz.2⟩

/-- Dominated submeasures of a fixed mass realize the whole closed integral interval. -/
theorem exists_attainable_integral_Icc {X : Type*} [MeasurableSpace X]
    (C : Measure X) [IsFiniteMeasure C] {f : X → ℝ} (hf : Measurable f)
    (ifC : Integrable f C) {m : ℝ} (hm : 0 ≤ m) (hmC : m ≤ C.real univ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ AttainableIntegral C f m = Icc lo hi := by
  rcases hm.eq_or_lt with hzero | hpos
  · exact ⟨0, 0, le_rfl, hzero ▸ attainable_integral_zero C f⟩
  rcases hmC.eq_or_lt with hfull | hlt
  · exact ⟨_, _, le_rfl, hfull.symm ▸ attainable_integral_full C f⟩
  obtain ⟨qL, θL, _, hL, hmL, hmin⟩ := exists_least_lower_fill C hf ifC hpos hlt
  obtain ⟨qU, θU, _, hU, hmU, hmax⟩ := exists_greatest_upper_fill C hf ifC hpos hlt
  let L := C.restrict {x | f x < qL} + θL • C.restrict {x | f x = qL}
  let U := C.restrict {x | qU < f x} + θU • C.restrict {x | f x = qU}
  let lo := ∫ x, f x ∂L
  let hi := ∫ x, f x ∂U
  let : IsFiniteMeasure L := isFiniteMeasure_of_le C hL
  let : IsFiniteMeasure U := isFiniteMeasure_of_le C hU
  refine ⟨lo, hi, hmax L hL hmL, ?_⟩
  ext z
  constructor
  · rintro ⟨N, hN, hNm, rfl⟩
    exact ⟨hmin N hN hNm, hmax N hN hNm⟩
  · intro hz
    obtain ⟨a, b, ha, hb, hab, hz'⟩ := exists_mix_coefficients hz
    refine ⟨mixMeasure L U a b, mix_le hL hU ha hb hab, ?_, ?_⟩
    · rw [mix_mass L U ha hb, show L.real univ = m from hmL, show U.real univ = m from hmU,
        ← add_mul, hab, one_mul]
    · exact (mix_integral (show Integrable f L from ifC.mono_measure hL)
        (show Integrable f U from ifC.mono_measure hU) ha hb).trans hz'

private theorem contact_iff_plateau_split {X : Type*} [MeasurableSpace X]
    {C N : Measure X} [IsFiniteMeasure C] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    (N ≤ C ∧ N (s ∪ t)ᶜ = 0 ∧ (C - N) s = 0) ↔
      ∃ M : Measure X, M ≤ C.restrict t ∧ N = C.restrict s + M := by
  constructor
  · rintro ⟨hn, hbelow, habove⟩
    let : IsFiniteMeasure N := isFiniteMeasure_of_le C hn
    have hS := congrArg (fun μ : Measure X => μ.restrict s) (Measure.sub_add_cancel_of_le hn)
    change ((C - N) + N).restrict s = C.restrict s at hS
    rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr habove, zero_add] at hS
    have hrestrict := Measure.restrict_add_restrict_compl (μ := N) (hs.union ht)
    rw [Measure.restrict_eq_zero.mpr hbelow, add_zero, Measure.restrict_union hd ht, hS]
      at hrestrict
    exact ⟨N.restrict t, Measure.restrict_mono_measure hn _, hrestrict.symm⟩
  · rintro ⟨M, hM, rfl⟩
    have hcap : C.restrict s + M ≤ C.restrict (s ∪ t) := by
      rw [Measure.restrict_union hd ht]
      exact add_le_add_right hM _
    have hn := hcap.trans Measure.restrict_le_self
    let : IsFiniteMeasure (C.restrict s + M) := isFiniteMeasure_of_le C hn
    have hbelow : (C.restrict s + M) (s ∪ t)ᶜ = 0 := by
      refine le_antisymm (hcap _ |>.trans_eq ?_) bot_le
      rw [Measure.restrict_apply (hs.union ht).compl, compl_inter_self, measure_empty]
    have habove : (C - (C.restrict s + M)) s = 0 := by
      rw [Measure.sub_apply hs hn, tsub_eq_zero_iff_le]
      calc
        C s = C.restrict s s := by rw [Measure.restrict_apply hs, inter_self]
        _ ≤ (C.restrict s + M) s := by
          rw [Measure.add_apply]
          exact le_self_add
    exact ⟨hn, hbelow, habove⟩

private theorem mass_and_integral_split {X : Type*} [MeasurableSpace X]
    {C M : Measure X} [IsFiniteMeasure C] {s t : Set X}
    (hM : M ≤ C.restrict t) {f : X → ℝ} (hf : Integrable f C) :
    (C.restrict s + M).real univ = (C.restrict s).real univ + M.real univ ∧
      (∫ x, f x ∂(C.restrict s + M)) =
        (∫ x, f x ∂C.restrict s) + ∫ x, f x ∂M := by
  have hm := hM.trans Measure.restrict_le_self
  let : IsFiniteMeasure M := isFiniteMeasure_of_le C hm
  exact ⟨measureReal_add_apply, integral_add_measure
    (hf.mono_measure Measure.restrict_le_self) (hf.mono_measure hm)⟩

private theorem exists_addition_Icc {T : Set ℝ} (hT : IsCompact T) (hne : T.Nonempty)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ l u : ℝ, IsLeast T l ∧ IsGreatest T u ∧
      {z | ∃ p : FiniteMeasure ℝ, (∀ᵐ x ∂(p : Measure ℝ), x ∈ T) ∧
        (p.mass : ℝ) = B ∧ (∫ x, x ∂(p : Measure ℝ)) = z} = Icc (B * l) (B * u) := by
  obtain ⟨l, hl, hmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨u, hu, hmax⟩ := hT.exists_isMaxOn hne continuous_id.continuousOn
  have hlo : IsLeast T l := ⟨hl, fun x hx => hmin hx⟩
  have hhi : IsGreatest T u := ⟨hu, fun x hx => hmax hx⟩
  refine ⟨l, u, hlo, hhi, ?_⟩
  ext z
  constructor
  · rintro ⟨p, hp, hm, rfl⟩
    have ip := supported_integrable hT continuous_id.continuousOn p hp
    have lb := integral_mono_ae (integrable_const l) ip (hp.mono fun x hx => hlo.2 hx)
    have ub := integral_mono_ae ip (integrable_const u) (hp.mono fun x hx => hhi.2 hx)
    rw [integral_const, smul_eq_mul, show (p : Measure ℝ).real univ = B from hm] at lb ub
    exact ⟨lb, ub⟩
  · intro hz
    obtain ⟨a, b, ha, hb, hab, heq⟩ := exists_mix_coefficients hz
    let L := CostTransport.JointCappedTwoAtom.atom B l
    let U := CostTransport.JointCappedTwoAtom.atom B u
    have hL : ∀ᵐ x ∂(L : Measure ℝ), x ∈ T :=
      CostTransport.JointCappedTwoAtom.atom_supported hl B
    have hU : ∀ᵐ x ∂(U : Measure ℝ), x ∈ T :=
      CostTransport.JointCappedTwoAtom.atom_supported hu B
    let M := mixMeasure (L : Measure ℝ) (U : Measure ℝ) a b
    let : IsFiniteMeasure (ENNReal.ofReal a • (L : Measure ℝ)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    let : IsFiniteMeasure (ENNReal.ofReal b • (U : Measure ℝ)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    let : IsFiniteMeasure M := by dsimp only [M, mixMeasure]; infer_instance
    let p : FiniteMeasure ℝ := ⟨M, inferInstance⟩
    refine ⟨p, ?_, ?_, ?_⟩
    · change ∀ᵐ x ∂(ENNReal.ofReal a • (L : Measure ℝ) +
        ENNReal.ofReal b • (U : Measure ℝ)), x ∈ T
      exact ae_add_measure_iff.mpr
        ⟨Measure.ae_smul_measure hL _, Measure.ae_smul_measure hU _⟩
    · change M.real univ = B
      have mL : (L : Measure ℝ).real univ = B :=
        CostTransport.JointCappedTwoAtom.atom_mass hB l
      have mU : (U : Measure ℝ).real univ = B :=
        CostTransport.JointCappedTwoAtom.atom_mass hB u
      rw [show M = mixMeasure (L : Measure ℝ) (U : Measure ℝ) a b from rfl,
        mix_mass _ _ ha hb, mL, mU, ← add_mul, hab, one_mul]
    · change (∫ x, x ∂M) = z
      have iL : Integrable (fun x : ℝ => x) (L : Measure ℝ) :=
        supported_integrable hT continuous_id.continuousOn L hL
      have iU : Integrable (fun x : ℝ => x) (U : Measure ℝ) :=
        supported_integrable hT continuous_id.continuousOn U hU
      rw [show M = mixMeasure (L : Measure ℝ) (U : Measure ℝ) a b from rfl,
        mix_integral iL iU ha hb]
      have vL : (∫ x, x ∂(L : Measure ℝ)) = B * l :=
        CostTransport.JointCappedTwoAtom.integral_atom id hB l
      have vU : (∫ x, x ∂(U : Measure ℝ)) = B * u :=
        CostTransport.JointCappedTwoAtom.integral_atom id hB u
      rw [vL, vU, heq]

private theorem cutoff_set_split_iff {K : Set ℝ} (hK : IsCompact K) {d : ℝ → ℝ}
    (hd : ContinuousOn d K) {C N : Measure ℝ} [IsFiniteMeasure C]
    (suppC : ∀ᵐ x ∂C, x ∈ K) (τ : ℝ) :
    (N ≤ C ∧ N {x | d x < τ} = 0 ∧ (C - N) {x | τ < d x} = 0) ↔
      ∃ M : Measure ℝ, M ≤ C.restrict {x | d x = τ} ∧
        N = C.restrict {x | τ < d x} + M := by
  classical
  let D := K.piecewise d (fun _ => 0)
  have hD : Measurable D := hd.measurable_piecewise continuousOn_const hK.measurableSet
  have agree (μ : Measure ℝ) (hμ : μ ≤ C) (E : Set ℝ) :
      D ⁻¹' E =ᵐ[μ] d ⁻¹' E := by
    filter_upwards [ae_mono hμ suppC] with x hx
    simp [D, hx]
  let s := D ⁻¹' Ioi τ
  let t := D ⁻¹' {τ}
  have hst : Disjoint s t := disjoint_left.mpr (fun x hx ht => (ne_of_gt hx) ht)
  have hcomp : (s ∪ t)ᶜ = D ⁻¹' Iio τ := by
    ext x
    change ¬ (τ < D x ∨ D x = τ) ↔ D x < τ
    constructor
    · intro h
      exact lt_of_not_ge (fun hx => h (hx.lt_or_eq.imp_right Eq.symm))
    · intro hx h
      exact h.elim hx.asymm (ne_of_lt hx)
  have split := contact_iff_plateau_split (C := C) (N := N) (hD measurableSet_Ioi)
    (hD (measurableSet_singleton τ)) hst
  change (N ≤ C ∧ N (s ∪ t)ᶜ = 0 ∧ (C - N) s = 0) ↔ _ at split
  rw [hcomp,
    show C.restrict t = C.restrict {x | d x = τ} from
      Measure.restrict_congr_set (agree C le_rfl _),
    show C.restrict s = C.restrict {x | τ < d x} from
      Measure.restrict_congr_set (agree C le_rfl _)] at split
  have below (hn : N ≤ C) : N (D ⁻¹' Iio τ) = N {x | d x < τ} :=
    measure_congr (agree N hn _)
  have above : (C - N) s = (C - N) {x | τ < d x} :=
    measure_congr (agree (C - N) Measure.sub_le _)
  constructor
  · rintro ⟨hn, hbelow, habove⟩
    exact split.mp ⟨hn, (below hn).trans hbelow, above.trans habove⟩
  · intro h
    obtain ⟨hn, hbelow, habove⟩ := split.mpr h
    exact ⟨hn, (below hn).symm.trans hbelow, above.symm.trans habove⟩

private theorem plateau_budget_bounds {K : Set ℝ} (hK : IsCompact K) {d : ℝ → ℝ}
    (hd : ContinuousOn d K) (C : Measure ℝ) [IsFiniteMeasure C]
    (suppC : ∀ᵐ x ∂C, x ∈ K) {B τ : ℝ}
    (hlo : C.real {x | τ < d x} ≤ B) (hhi : B ≤ C.real {x | τ ≤ d x}) :
    let r := B - (C.restrict {x | τ < d x}).real univ
    0 ≤ r ∧ r ≤ (C.restrict {x | d x = τ}).real univ := by
  dsimp only
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  refine ⟨sub_nonneg.mpr hlo, ?_⟩
  classical
  let D := K.piecewise d (fun _ => 0)
  have hD : Measurable D := hd.measurable_piecewise continuousOn_const hK.measurableSet
  have agree (E : Set ℝ) : C.real (D ⁻¹' E) = C.real (d ⁻¹' E) := by
    have h : D ⁻¹' E =ᵐ[C] d ⁻¹' E := by
      filter_upwards [suppC] with x hx
      simp [D, hx]
    simp only [Measure.real_def, measure_congr h]
  have hs : Disjoint (D ⁻¹' Ioi τ) (D ⁻¹' {τ}) :=
    disjoint_left.mpr (fun x hx ht => (ne_of_gt hx) ht)
  have hun : (D ⁻¹' Ioi τ) ∪ (D ⁻¹' {τ}) = D ⁻¹' Ici τ := by
    ext x
    simp only [mem_union, mem_preimage, mem_Ioi, mem_Ici, mem_singleton_iff]
    exact ⟨fun h => h.elim le_of_lt Eq.ge, fun h => h.lt_or_eq.imp_right Eq.symm⟩
  have hsum := measureReal_add_apply
    (μ₁ := C.restrict (D ⁻¹' Ioi τ)) (μ₂ := C.restrict (D ⁻¹' {τ})) (s := univ)
  rw [← Measure.restrict_union hs (hD (measurableSet_singleton τ)),
    measureReal_restrict_apply_univ, hun, measureReal_restrict_apply_univ,
    measureReal_restrict_apply_univ, agree, agree, agree] at hsum
  change C.real {x | τ ≤ d x} = C.real {x | τ < d x} + C.real {x | d x = τ} at hsum
  linarith

open CostTransport.JointCappedCutoffLoss

private theorem fixed_slope_le_certificate {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {rho b top τ : ℝ}
    (htop : IsMaxOn (fun x => F x - b * x) K top) (hτ : 0 ≤ τ)
    {p n : FiniteMeasure ℝ} (hpair : Feasible K C rho p n) :
    readoutDifference F p n - b * momentDefect p n ≤
      (rho / 2) * τ + ∫ x, max ((F top - b * top) - (F x - b * x) - τ) 0 ∂(C : Measure ℝ) := by
  have h := fixed_slope_violation_mass_le hK F hF C suppC rho b top τ htop hτ p n hpair
    1 zero_lt_one
  dsimp only at h
  rw [div_one] at h
  refine sub_nonneg.mp (le_trans ?_ h)
  exact add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg

/-- The full moment-defect interval at a prescribed common mass and the original budget. -/
theorem fixed_mass_defect_interval {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m b top τ : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hmB : m ≤ B) (hτ : 0 ≤ τ) (hτm : τ = 0 ∨ m = B)
    (hstrict : (C : Measure ℝ).real {x | τ < (F top - b * top) - (F x - b * x)} ≤ m)
    (hclosed : m ≤ (C : Measure ℝ).real {x | τ ≤ (F top - b * top) - (F x - b * x)}) :
    let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
    let T := {x ∈ K | d x = 0}
    let Cs := (C : Measure ℝ).restrict {x | τ < d x}
    let Cp := (C : Measure ℝ).restrict {x | d x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} v ∧
      {z : ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ (p.mass : ℝ) = m ∧
        readoutDifference F p n - b * momentDefect p n = v ∧ momentDefect p n = z} =
        Icc (m * l - (s + hi)) (m * u - (s + lo)) := by
  dsimp only
  let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
  let T := {x ∈ K | d x = 0}
  let Cs := (C : Measure ℝ).restrict {x | τ < d x}
  let Cp := (C : Measure ℝ).restrict {x | d x = τ}
  let r := m - Cs.real univ
  let s := ∫ x, x ∂Cs
  let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
  change ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
    AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧ _ ∧
    {z : ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ (p.mass : ℝ) = m ∧
        readoutDifference F p n - b * momentDefect p n = v ∧ momentDefect p n = z} = Icc (m * l - (s + hi)) (m * u - (s + lo))
  have hd : ContinuousOn d K := continuousOn_const.sub
    (hF.sub (continuousOn_const.mul continuous_id.continuousOn))
  have hclosedT : IsClosed T :=
    hd.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  have hT : IsCompact T := hK.of_isClosed_subset hclosedT (fun _ hx => hx.1)
  have hne : T.Nonempty := ⟨top, htopK, sub_self _⟩
  have hm₀ : 0 ≤ m := measureReal_nonneg.trans hstrict
  obtain ⟨l, u, hl, hu, hadd⟩ := exists_addition_Icc hT hne hm₀
  have iC : Integrable (fun x : ℝ => x) (C : Measure ℝ) :=
    supported_integrable hK continuous_id.continuousOn C suppC
  have hr : 0 ≤ r ∧ r ≤ Cp.real univ :=
    plateau_budget_bounds hK hd (C : Measure ℝ) suppC hstrict hclosed
  have iCp : Integrable (fun x : ℝ => x) Cp := iC.mono_measure Measure.restrict_le_self
  obtain ⟨lo, hi, hlohi, hremove⟩ :=
    exists_attainable_integral_Icc Cp (f := fun x : ℝ => x) measurable_id iCp hr.1 hr.2
  have hhalf : (2 * B) / 2 = B := by ring
  have cert (p n : FiniteMeasure ℝ) (hpair : Feasible K C (2 * B) p n) :
      readoutDifference F p n - b * momentDefect p n = v ↔
        (∀ᵐ x ∂(p : Measure ℝ), d x = 0) ∧
        (τ = 0 ∨ (p.mass : ℝ) = B) ∧
        (n : Measure ℝ) {x | d x < τ} = 0 ∧
        ((C : Measure ℝ) - (n : Measure ℝ)) {x | τ < d x} = 0 := by
    simpa only [hhalf, d, v] using
      fixed_slope_eq_cutoff_cost_iff hK F hF C suppC (2 * B) b top τ htop hτ p n hpair
  have split (N : Measure ℝ) :
      (N ≤ (C : Measure ℝ) ∧ N {x | d x < τ} = 0 ∧
        ((C : Measure ℝ) - N) {x | τ < d x} = 0) ↔
        ∃ M : Measure ℝ, M ≤ Cp ∧ N = Cs + M :=
    cutoff_set_split_iff hK hd suppC τ
  have read_split (M : Measure ℝ) (hM : M ≤ Cp) :
      (Cs + M).real univ = Cs.real univ + M.real univ ∧
      (∫ x, x ∂(Cs + M)) = s + ∫ x, x ∂M :=
    mass_and_integral_split hM iC
  have make (p : FiniteMeasure ℝ) (hp : ∀ᵐ x ∂(p : Measure ℝ), x ∈ T)
      (hpm : (p.mass : ℝ) = m) (M : Measure ℝ) (hM : M ≤ Cp) (hm : M.real univ = r) :
      ∃ n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = v ∧
        (∫ x, x ∂(n : Measure ℝ)) = s + ∫ x, x ∂M := by
    obtain ⟨hn, hbelow, habove⟩ := (split (Cs + M)).mpr ⟨M, hM, rfl⟩
    let n : FiniteMeasure ℝ := ⟨Cs + M, isFiniteMeasure_of_le (C : Measure ℝ) hn⟩
    have hnm : (n.mass : ℝ) = m := by
      change (Cs + M).real univ = m
      rw [(read_split M hM).1, hm]
      dsimp [r]
      ring
    have same : p.mass = n.mass := by exact_mod_cast hpm.trans hnm.symm
    have hpair : Feasible K C (2 * B) p n :=
      ⟨hp.mono (fun _ hx => hx.1), hn, same, hpm.le.trans (hmB.trans_eq hhalf.symm)⟩
    exact ⟨n, hpair, (cert p n hpair).mpr
      ⟨hp.mono (fun _ hx => hx.2), hτm.imp_right (hpm.trans ·), hbelow, habove⟩, (read_split M hM).2⟩
  refine ⟨l, u, lo, hi, hl, hu, hlohi, hremove, ?_, ?_⟩
  · constructor
    · have hmem : m * l ∈ Icc (m * l) (m * u) :=
        ⟨le_rfl, mul_le_mul_of_nonneg_left (hu.2 hl.1) hm₀⟩
      rw [← hadd] at hmem
      obtain ⟨p, hp, hpm, _⟩ := hmem
      have hmem' : lo ∈ Icc lo hi := ⟨le_rfl, hlohi⟩
      rw [← hremove] at hmem'
      obtain ⟨M, hM, hm, _⟩ := hmem'
      obtain ⟨n, hf, hv, _⟩ := make p hp hpm M hM hm
      exact ⟨p, n, hf, hv⟩
    · rintro z ⟨p, n, hpair, rfl⟩
      have h := fixed_slope_le_certificate hK hF suppC htop hτ hpair
      simpa only [hhalf, v, d] using h
  · have hinterval : Icc (m * l) (m * u) - Icc (s + lo) (s + hi) =
        Icc (m * l - (s + hi)) (m * u - (s + lo)) :=
      Icc_sub_Icc (mul_le_mul_of_nonneg_left (hu.2 hl.1) hm₀) (add_le_add_right hlohi s)
    rw [← hinterval]
    ext z
    rw [Set.mem_sub]
    constructor
    · rintro ⟨p, n, hpair, hpm, hv, hz⟩
      have hc := (cert p n hpair).mp hv
      have hnm : (n : Measure ℝ).real univ = m := by
        rw [CostTransport.JointCappedTwoAtom.mass_real, ← hpair.2.2.1, hpm]
      obtain ⟨M, hM, hn⟩ := (split (n : Measure ℝ)).mp ⟨hpair.2.1, hc.2.2⟩
      rw [hn, (read_split M hM).1] at hnm
      have hm : M.real univ = r := by dsimp [r]; linarith
      have hp : (∫ x, x ∂(p : Measure ℝ)) ∈ Icc (m * l) (m * u) := by
        rw [← hadd]
        exact ⟨p, hpair.1.and hc.1, hpm, rfl⟩
      have hx : (∫ x, x ∂M) ∈ Icc lo hi := by
        rw [← hremove]
        exact ⟨M, hM, hm, rfl⟩
      refine ⟨_, hp, s + ∫ x, x ∂M, ⟨add_le_add_right hx.1 s, add_le_add_right hx.2 s⟩, ?_⟩
      simpa only [momentDefect, hn, (read_split M hM).2] using hz
    · rintro ⟨a, ha, y, hy, hzy⟩
      rw [← hadd] at ha
      obtain ⟨p, hp, hpm, hpz⟩ := ha
      have hx : y - s ∈ Icc lo hi := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [← hremove] at hx
      obtain ⟨M, hM, hm, hMz⟩ := hx
      obtain ⟨n, hpair, hv, hnz⟩ := make p hp hpm M hM hm
      refine ⟨p, n, hpair, hpm, hv, ?_⟩
      unfold momentDefect
      rw [hpz, hnz, hMz]
      linarith

/-- The intersection criterion with a prescribed common mass and the original budget. -/
theorem fixed_mass_moment_intersection {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m b top τ : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hm₀ : 0 ≤ m) (hmB : m ≤ B) (hτ : 0 ≤ τ) (hτm : τ = 0 ∨ m = B)
    (hstrict : (C : Measure ℝ).real {x | τ < (F top - b * top) - (F x - b * x)} ≤ m)
    (hclosed : m ≤ (C : Measure ℝ).real {x | τ ≤ (F top - b * top) - (F x - b * x)}) :
    let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
    let T := {x ∈ K | d x = 0}
    let Cs := (C : Measure ℝ).restrict {x | τ < d x}
    let Cp := (C : Measure ℝ).restrict {x | d x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} v ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ (p.mass : ℝ) = m ∧
        momentDefect p n = 0 ∧ readoutDifference F p n = v) ↔ (Icc (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty) := by
  obtain ⟨l, u, lo, hi, hl, hu, hle, hplateau, hv, hdefect⟩ :=
    fixed_mass_defect_interval hK hF suppC htopK htop hmB hτ hτm hstrict hclosed
  let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
  let s := ∫ x, x ∂(C : Measure ℝ).restrict {x | τ < d x}
  let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
  have hinterval : Icc (m * l) (m * u) - Icc (s + lo) (s + hi) =
      Icc (m * l - (s + hi)) (m * u - (s + lo)) :=
    Icc_sub_Icc (mul_le_mul_of_nonneg_left (hu.2 hl.1) hm₀) (add_le_add_right hle s)
  refine ⟨l, u, lo, hi, hl, hu, hle, hplateau, hv, ?_⟩
  rw [← hinterval] at hdefect
  constructor
  · rintro ⟨p, n, hpair, hm, hz, hp⟩
    have h : (0 : ℝ) ∈ {z : ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        (p.mass : ℝ) = m ∧ readoutDifference F p n - b * momentDefect p n = v ∧
        momentDefect p n = z} := ⟨p, n, hpair, hm, by simpa [hz] using hp, hz⟩
    rw [hdefect, Set.mem_sub] at h
    obtain ⟨a, ha, c, hc, heq⟩ := h
    exact ⟨a, ha, (sub_eq_zero.mp heq) ▸ hc⟩
  · rintro ⟨a, ha, hc⟩
    have h : (0 : ℝ) ∈ Icc (m * l) (m * u) - Icc (s + lo) (s + hi) :=
      Set.mem_sub.mpr ⟨a, ha, a, hc, sub_self _⟩
    rw [← hdefect] at h
    obtain ⟨p, n, hpair, hm, hp, hz⟩ := h
    exact ⟨p, n, hpair, hm, hz, by simpa [hz] using hp⟩

/-- At a qualifying positive cutoff, a maximizing pair with equal moments exists
exactly when the addition and removal moment intervals intersect. -/
theorem positive_cutoff_moment_intersection {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hB : 0 < B) (hτ : 0 < τ)
    (hstrict : (C : Measure ℝ).real {x | τ < (F top - b * top) - (F x - b * x)} ≤ B)
    (hclosed : B ≤ (C : Measure ℝ).real {x | τ ≤ (F top - b * top) - (F x - b * x)}) :
    let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
    let T := {x ∈ K | d x = 0}
    let Cs := (C : Measure ℝ).restrict {x | τ < d x}
    let Cp := (C : Measure ℝ).restrict {x | d x = τ}
    let r := B - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} v ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ momentDefect p n = 0 ∧
        readoutDifference F p n = v) ↔ (Icc (B * l) (B * u) ∩ Icc (s + lo) (s + hi)).Nonempty) := by
  obtain ⟨l, u, lo, hi, hl, hu, hle, hremove, hgreatest, hiff⟩ :=
    fixed_mass_moment_intersection hK hF suppC htopK htop
      hB.le le_rfl hτ.le (Or.inr rfl) hstrict hclosed
  refine ⟨l, u, lo, hi, hl, hu, hle, hremove, hgreatest, ?_⟩
  rw [← hiff]
  constructor
  · rintro ⟨p, n, hpair, hmoment, hvalue⟩
    have heq := (fixed_slope_eq_cutoff_cost_iff hK F hF C suppC
      (2 * B) b top τ htop hτ.le p n hpair).mp (by
        rw [hmoment, mul_zero, sub_zero, hvalue]
        congr 1
        ring)
    have hmass := (heq.2.1.resolve_left hτ.ne').trans (show 2 * B / 2 = B by ring)
    exact ⟨p, n, hpair, hmass, hmoment, hvalue⟩
  · rintro ⟨p, n, hpair, _, hmoment, hvalue⟩
    exact ⟨p, n, hpair, hmoment, hvalue⟩

end CostTransport.JointCappedPlateauMoments
