/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCategoricalTesting
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCategoricalTesting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The physical six-address purity test has matching quartic categorical sample rates. -/

import D5.S3.Estimation.SampleComplexity
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassLocalStability
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Independent categorical testing of the six-address purity witness

The null law is the six readings of the specified reference state. Alternatives
are eight-address density matrices with fixed distance from the pure states.
-/

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCategoricalTesting

open MeasureTheory ProbabilityTheory
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassLocalStability
  (local_trace_distance_bound)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSharpnessWitness
  (six_readings_sharpness_witness)
open D5.S3.Quantum.PureState.TraceDistance (top_projection_minimizes_trace_distance)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.Divergence.ClassicalDPI (klDivergence)
open D5.S3.Estimation.SampleComplexity (sample_complexity_bretagnolle_huber)
open D5.S3.RenyiDivergence (IidSpace iidPower)
open scoped NNReal ComplexOrder

section Concentration
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One empirical frequency of independent bounded readings obeys the
usual one-sided Hoeffding estimate. -/
private theorem upper_frequency_tail {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (indep : iIndepFun X μ) (meas : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) 1)
    (mass : ℝ) (means : ∀ i, ∫ ω, X i ω ∂μ = mass) (e : ℝ) (e0 : 0 ≤ e) :
    μ.real {ω | mass+e ≤ (∑ i, X i ω)/(n:ℝ)} ≤ Real.exp (-2*(n:ℝ)*e^2) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let Y (i : Fin n) (ω : Ω) := X i ω - mass
  have hind : iIndepFun Y μ := indep.comp (fun _ x => x-mass)
    (fun _ => measurable_id.sub_const mass)
  have subG (i : Fin n) : HasSubgaussianMGF (Y i) (1/4:ℝ≥0) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (meas i) (bounded i)
    have coeff : (‖(1:ℝ)-0‖₊/2)^2 = (1/4:ℝ≥0) := by norm_num
    rw [coeff] at h
    simpa only [Y,means i] using h
  have bound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (s := Finset.univ) (c := fun _ => 1/4) (fun i _ => subG i)
    (ε := (n:ℝ)*e) (mul_nonneg hnR.le e0)
  have event :
      {ω | mass+e ≤ (∑ i, X i ω)/(n:ℝ)} = {ω | (n:ℝ)*e ≤ ∑ i, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Y,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [le_div_iff₀ hnR]
    constructor <;> intro h <;> linarith
  rw [event]
  convert bound using 1
  congr 1
  push_cast
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- A single empirical frequency deviates by at least e with
probability at most twice the one-sided Hoeffding bound. -/
private theorem frequency_absolute_tail {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (indep : iIndepFun X μ) (meas : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) 1)
    (mass : ℝ) (means : ∀ i, ∫ ω, X i ω ∂μ = mass) (e : ℝ) (e0 : 0 ≤ e) :
    μ.real {ω | e ≤ |(∑ i, X i ω)/(n:ℝ)-mass|} ≤ 2 * Real.exp (-2*(n:ℝ)*e^2) := by
  let Z (i : Fin n) (ω : Ω) := 1-X i ω
  have hind : iIndepFun Z μ := indep.comp (fun _ x => 1-x)
    (fun _ => measurable_const.sub measurable_id)
  have hmeas (i : Fin n) : AEMeasurable (Z i) μ := aemeasurable_const.sub (meas i)
  have hb (i : Fin n) : ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [bounded i] with ω h
    exact ⟨by dsimp [Z]; linarith [h.2],by dsimp [Z]; linarith [h.1]⟩
  have hm (i : Fin n) : ∫ ω, Z i ω ∂μ = 1-mass := by
    dsimp [Z]
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1 (meas i) (bounded i))]
    simp [means]
  have upper := upper_frequency_tail hn X indep meas bounded mass means e e0
  have lower := upper_frequency_tail hn Z hind hmeas hb (1-mass) hm e e0
  let S : Set Ω := {ω | mass+e ≤ (∑ i, X i ω)/(n:ℝ)}
  let T : Set Ω := {ω | 1-mass+e ≤ (∑ i, Z i ω)/(n:ℝ)}
  have expect : {ω | e ≤ |(∑ i, X i ω)/(n:ℝ)-mass|} ⊆ S ∪ T := by
    intro ω h
    change e ≤ |(∑ i, X i ω)/(n:ℝ)-mass| at h
    rcases le_abs.mp h with hi | lo
    · left
      change mass+e ≤ (∑ i, X i ω)/(n:ℝ)
      linarith
    · right
      change 1-mass+e ≤ (∑ i, Z i ω)/(n:ℝ)
      have hnR : (0:ℝ) < n := by exact_mod_cast hn
      have eq : (∑ i, Z i ω)/(n:ℝ) = 1-(∑ i, X i ω)/(n:ℝ) := by
        simp only [Z,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,mul_one,sub_div,div_self hnR.ne']
      rw [eq]
      linarith
  calc
    _ ≤ μ.real (S ∪ T) := measureReal_mono expect
    _ ≤ μ.real S + μ.real T := measureReal_union_le _ _
    _ ≤ _ := by dsimp [S,T]; linarith

section Categories
variable {J : Type} [MeasurableSpace J] [MeasurableSingletonClass J]
variable {n : ℕ}

private noncomputable def marked (observation : Fin n → Ω → J) (a : J)
    (i : Fin n) (ω : Ω) : ℝ :=
  ({a}:Set J).indicator 1 (observation i ω)

noncomputable def frequency (observation : Fin n → Ω → J) (a : J) (ω : Ω) : ℝ :=
  (∑ i, marked observation a i ω)/(n:ℝ)

def rejectEvent (observation : Fin n → Ω → J) (reference : J → ℝ) (e : ℝ) : Set Ω :=
  {ω | ∃ a, e ≤ |frequency observation a ω-reference a|}

/-- Empirical categorical frequencies use bounded independent indicator
variables and therefore satisfy the same two-sided concentration bound. -/
private theorem categorical_coordinate_tail (hn : 0 < n) (observation : Fin n → Ω → J)
    (indep : iIndepFun observation μ) (meas : ∀ i, Measurable (observation i))
    (law : J → ℝ) (marginal : ∀ i a, μ.real {ω | observation i ω = a} = law a)
    (a : J) (e : ℝ) (e0 : 0 ≤ e) :
    μ.real {ω | e ≤ |frequency observation a ω-law a|} ≤ 2*Real.exp (-2*(n:ℝ)*e^2) := by
  have indMeas : Measurable (({a}:Set J).indicator (1:J→ℝ)) :=
    measurable_const.indicator (measurableSet_singleton a)
  have hIndep : iIndepFun (marked observation a) μ :=
    indep.comp (fun _ => ({a}:Set J).indicator (1:J→ℝ)) (fun _ => indMeas)
  have hMeas (i : Fin n) : AEMeasurable (marked observation a i) μ :=
    (indMeas.comp (meas i)).aemeasurable
  have hb (i : Fin n) : ∀ᵐ ω ∂μ, marked observation a i ω ∈ Set.Icc (0:ℝ) 1 := by
    apply ae_of_all
    intro ω
    by_cases cut : observation i ω ∈ ({a}:Set J) <;> simp [marked,cut]
  have hm (i : Fin n) : ∫ ω, marked observation a i ω ∂μ = law a := by
    have hz : MeasurableSet {ω | observation i ω = a} := (meas i) (measurableSet_singleton a)
    have eq : marked observation a i = ({ω | observation i ω = a}:Set Ω).indicator 1 := by
      funext ω
      by_cases tag : observation i ω = a
      · simp [marked,tag]
      · simp [marked,tag]
    rw [eq]
    exact (integral_indicator_one hz).trans (marginal i a)
  exact frequency_absolute_tail hn _ hIndep hMeas hb _ hm e e0

/-- A histogram test controls the false alarm probability by the number
of categories and the miss probability by the separated category. -/
theorem categorical_testing_upper [Fintype J] (hn : 0 < n) (observation : Fin n → Ω → J)
    (indep : iIndepFun observation μ) (meas : ∀ i, Measurable (observation i))
    (law reference : J → ℝ)
    (marginal : ∀ i a, μ.real {ω | observation i ω = a} = law a)
    (e : ℝ) (e0 : 0 ≤ e) :
    (law=reference → μ.real (rejectEvent observation reference e) ≤
       2*(Fintype.card J:ℝ)*Real.exp (-2*(n:ℝ)*e^2)) ∧
    ((∃ a, 2*e ≤ |law a-reference a|) →
      μ.real (rejectEvent observation reference e)ᶜ ≤ 2*Real.exp (-2*(n:ℝ)*e^2)) := by
  constructor
  · intro eq
    subst reference
    have cover : rejectEvent observation law e = ⋃ a, {ω | e ≤ |frequency observation a ω-law a|} := by
      ext ω
      simp [rejectEvent]
    rw [cover]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _ : J, 2*Real.exp (-2*(n:ℝ)*e^2) :=
        Finset.sum_le_sum (fun a _ => categorical_coordinate_tail hn observation indep meas law marginal a e e0)
      _ = _ := by simp; ring
  · rintro ⟨a,distance⟩
    refine (measureReal_mono (s₂:={ω | e ≤ |frequency observation a ω-law a|}) ?_).trans
      (categorical_coordinate_tail hn observation indep meas law marginal a e e0)
    intro ω accepts
    have close : |frequency observation a ω-reference a| < e := by
      apply lt_of_not_ge
      exact fun ha => accepts ⟨a,ha⟩
    change e ≤ |frequency observation a ω-law a|
    have triangle := abs_sub_le (law a) (frequency observation a ω) (reference a)
    rw [abs_sub_comm (law a) (frequency observation a ω)] at triangle
    linarith

end Categories
end Concentration

section Entropy
variable {I : Type} [Fintype I]

/-- The KL divergence of positive normalized laws is at most their
weighted squared difference. -/
private theorem kl_le_weighted_square (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) :
    klDivergence p q ≤ ∑ i, (p i-q i)^2/q i := by
  unfold klDivergence
  calc
    _ ≤ ∑ i, p i * (p i / q i - 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp i) (hq i))) (hp i).le
    _ = ∑ i, (p i-q i)^2/q i := by
      have identity (i : I) : p i * (p i/q i-1) = (p i-q i)^2/q i + (p i-q i) := by
        field_simp [(hq i).ne']
        ring
      simp only [identity,Finset.sum_add_distrib,Finset.sum_sub_distrib,hpsum,hqsum,sub_self,add_zero]

/-- A positive reference law bounded below by c gives an explicit
quartic bound when all coordinate changes are of order epsilon squared. -/
theorem kl_le_quartic (p q : I → ℝ)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) (hp : ∀ i, 0 < p i)
    (c ε : ℝ) (c0 : 0 < c) (qFloor : ∀ i, c ≤ q i)
    (distance : ∀ i, |p i-q i| ≤ ε^2) :
    klDivergence p q ≤ (Fintype.card I:ℝ)*ε^4/c := by
  have hq i := c0.trans_le (qFloor i)
  apply (kl_le_weighted_square p q hp hq hpsum hqsum).trans
  calc
    _ ≤ ∑ _i : I, ε^4/c := by
      apply Finset.sum_le_sum
      intro i _
      have bound := (sq_le_sq₀ (abs_nonneg _) (sq_nonneg ε)).mpr (distance i)
      rw [sq_abs,← pow_mul] at bound
      exact (div_le_div_of_nonneg_right bound (hq i).le).trans
        (div_le_div_of_nonneg_left (by nlinarith [sq_nonneg (ε^2)]) c0 (qFloor i))
    _ = _ := by simp [mul_div_assoc]

/-- The finite testing divergence bound at error xi controls a fixed
positive fraction of log(1/xi) over the full interval ending at one quarter. -/
theorem confidence_log (ξ : ℝ) (ξ0 : 0 < ξ) (ξmax : ξ ≤ 1/4) :
    Real.log (1/ξ) / 64 ≤ Real.log (1/(4*ξ*(1-ξ))) := by
  have positive : 0 < 4*ξ*(1-ξ) := by
    exact mul_pos (mul_pos (by norm_num) ξ0) (by linarith)
  have ln0 : 0 ≤ Real.log (1/ξ) := Real.log_nonneg ((le_div_iff₀ ξ0).2 (by linarith))
  by_cases small : ξ ≤ 1/16
  · have root : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr ξ0
    have bound : 4*ξ ≤ Real.sqrt ξ := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg ξ)).mp
      rw [Real.sq_sqrt ξ0.le]
      nlinarith [mul_nonneg ξ0.le (sub_nonneg.mpr small)]
    have denom : 4*ξ*(1-ξ) ≤ Real.sqrt ξ := by
      exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans bound
    have reciprocal : 1/Real.sqrt ξ ≤ 1/(4*ξ*(1-ξ)) :=
      one_div_le_one_div_of_le positive denom
    have logs := Real.log_le_log (one_div_pos.mpr root) reciprocal
    rw [one_div,Real.log_inv,Real.log_sqrt ξ0.le] at logs
    rw [one_div,Real.log_inv] at ln0 ⊢
    linarith
  · have denom : 4*ξ*(1-ξ) ≤ 3/4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ξmax) (show 0 ≤ 3/4-ξ by linarith)]
    have logs := Real.log_le_log (by norm_num : (0:ℝ) < 1/(3/4))
      (one_div_le_one_div_of_le positive denom)
    have lower : 1/4 ≤ Real.log (1/(3/4:ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)
      rw [show (1/(3/4:ℝ)) = (3/4:ℝ)⁻¹ by norm_num,Real.log_inv]
      linarith
    have hi : 1/ξ ≤ 16 := (div_le_iff₀ ξ0).mpr (by linarith)
    have upper := (Real.log_le_log (one_div_pos.mpr ξ0) hi).trans
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16))
    linarith

end Entropy

noncomputable def reference : Slot → ℝ :=
  ![7/48,5/48,1/12,1/6,5/24,7/24]

/-- Every density separated from all pure states by eta has at least one
reading whose error exceeds the squared eta threshold. -/
theorem reading_separation (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1) (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1)
    (impure : ∀ P : StateMatrix, P.PosSemidef → P.trace = 1 → P*P=P →
      η ≤ traceNorm (ρ-P)/2) :
    ∃ a : Slot, (η/1200)^2 < |addressMass ρ a-reference a| := by
  let δ := (η/1200)^2
  have δmax : δ ≤ 1/1000000 := by
    have compare : (η/1200)^2 ≤ (1/1200:ℝ)^2 :=
      (sq_le_sq₀ (by positivity) (by norm_num)).mpr (by linarith)
    exact compare.trans (by norm_num)
  by_contra no
  push Not at no
  obtain ⟨P,hP,trP,idP,dist,_⟩ := local_trace_distance_bound ρ pos traceOne δ δmax no
  have lower := impure P hP trP idP
  have root : Real.sqrt δ = η/1200 := Real.sqrt_sq (by positivity)
  rw [root] at dist
  linarith


private theorem reference_floor (k : Slot) : 1/12 ≤ reference k := by
  fin_cases k <;> norm_num [reference]

private theorem reference_total : ∑ k, reference k = 1 := by
  norm_num [reference, Fin.sum_univ_succ]

open Classical in
/-- Some eight-address alternative with spectral impurity at least eta requires
an explicit multiple of eta to the negative fourth power times log(1/xi)
observations for any binary test with each error at most xi. -/
theorem six_readings_categorical_lower (η ξ : ℝ)
    (etaPositive : 0 < η) (etaSmall : η ≤ 1/12)
    (errorPositive : 0 < ξ) (errorSmall : ξ ≤ 1/4) :
    ∃ ρ : StateMatrix, ∃ pos : ρ.PosSemidef,
      ρ.trace = 1 ∧ (∀ j, pos.isHermitian.eigenvalues j ≤ 1-η) ∧
      ∀ (n : ℕ) (reject : Finset (IidSpace Slot n)),
        (∑ z ∈ reject, iidPower reference n z) ≤ ξ →
        (∑ z ∈ rejectᶜ, iidPower (addressMass ρ) n z) ≤ ξ →
        Real.log (1/ξ)/(73728*η^4) ≤ n := by
  let ε := 16 * η / (9 * (1 - η))
  have belowOne : 0 < 1 - η := by linarith
  have epsilonPositive : 0 < ε := by dsimp [ε]; positivity
  have epsilonBound : ε ≤ 2 * η := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < 9 * (1 - η))).2
    nlinarith [mul_nonneg etaPositive.le (sub_nonneg.mpr etaSmall)]
  have epsilonQuarter : ε ≤ 1 / 4 := by linarith
  obtain ⟨ρ, pos, tr, near, _, far⟩ :=
    six_readings_sharpness_witness ε epsilonPositive.le (by linarith)
  change ∀ k, |addressMass ρ k - reference k| ≤ ε^2 at near
  obtain ⟨k, _, largest⟩ := Finset.exists_max_image Finset.univ
    pos.isHermitian.eigenvalues Finset.univ_nonempty
  obtain ⟨P, ppos, ptr, idem, distance⟩ :=
    (top_projection_minimizes_trace_distance ρ pos tr k
      (fun j => largest j (Finset.mem_univ _))).1
  have gap : 9 * ε / (16 + 9 * ε) = η := by
    have denom : 16 + 9 * ε ≠ 0 := by positivity
    apply (div_eq_iff denom).2
    dsimp [ε]
    have h : 9 * (1 - η) ≠ 0 := by positivity
    field_simp
    ring
  have capped : ∀ j, pos.isHermitian.eigenvalues j ≤ 1-η := by
    intro j
    have bound := far P ppos ptr idem
    rw [gap, distance] at bound
    exact (largest j (Finset.mem_univ _)).trans (by linarith)
  have referencePositive (k : Slot) : 0 < reference k :=
    (by norm_num : (0:ℝ) < 1/12).trans_le (reference_floor k)
  have alternativePositive (k : Slot) : 0 < addressMass ρ k := by
    have coordinate := (abs_le.mp (near k)).1
    have floor := reference_floor k
    have small := (sq_le_sq₀ epsilonPositive.le (by norm_num : (0:ℝ) ≤ 1/4)).mpr epsilonQuarter
    linarith
  have normalize : ∑ k, addressMass ρ k = 1 := by
    apply address_masses_normalize
    apply (denominator_positive ρ _).ne'
    intro zero
    simp [zero] at tr
  have entropy := kl_le_quartic (addressMass ρ) reference normalize reference_total
    alternativePositive (1/12) ε (by norm_num) reference_floor near
  have entropy' : klDivergence (addressMass ρ) reference ≤ 1152 * η^4 := by
    have ep := pow_le_pow_left₀ epsilonPositive.le epsilonBound 4
    calc
      _ ≤ 72 * ε^4 := entropy.trans_eq (by norm_num [Slot]; ring)
      _ ≤ 72 * (2 * η)^4 := mul_le_mul_of_nonneg_left ep (by norm_num)
      _ = 1152 * η^4 := by ring
  refine ⟨ρ, pos, tr, capped, ?_⟩
  intro n reject first second
  have testing := sample_complexity_bretagnolle_huber (addressMass ρ) reference n rejectᶜ
    (2*ξ) normalize reference_total alternativePositive referencePositive
    (by positivity) (by linarith)
    (by rw [compl_compl]; linarith)
  have argument : 2*(2*ξ)-(2*ξ)^2 = 4*ξ*(1-ξ) := by ring
  rw [argument] at testing
  have combined := (confidence_log ξ errorPositive errorSmall).trans
    (testing.trans (mul_le_mul_of_nonneg_left entropy' (Nat.cast_nonneg n)))
  apply (div_le_iff₀ (by positivity : 0 < 73728*η^4)).2
  linarith


/-- A histogram threshold controls both errors on physical states. The null is the specified
six-mass table and each alternative is at distance at least eta from all pure states. -/
theorem six_readings_categorical_upper {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (observation : Fin n → Ω → Slot)
    (indep : iIndepFun observation μ) (meas : ∀ i, Measurable (observation i))
    (ρ : StateMatrix) (pos : ρ.PosSemidef) (tr : ρ.trace = 1)
    (marginal : ∀ i a, μ.real {ω | observation i ω = a} = addressMass ρ a)
    (η ξ : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) (ξ0 : 0 < ξ)
    (count : Real.log (12/ξ)/(2*((η/1200)^2/2)^2) ≤ n) :
    (addressMass ρ = reference →
      μ.real (rejectEvent observation reference ((η/1200)^2/2)) ≤ ξ) ∧
    ((∀ P : StateMatrix, P.PosSemidef → P.trace = 1 → P*P=P →
      η ≤ traceNorm (ρ-P)/2) →
      μ.real (rejectEvent observation reference ((η/1200)^2/2))ᶜ ≤ ξ) := by
  let e := (η/1200)^2/2
  have e0 : 0 < e := by dsimp [e]; positivity
  have c : Real.log (12/ξ) ≤ (n:ℝ)*(2*e^2) :=
    (div_le_iff₀ (by positivity : 0 < 2*e^2)).mp count
  have expBound : Real.exp (-2*(n:ℝ)*e^2) ≤ ξ/12 := by
    have h := Real.exp_le_exp.mpr (show -2*(n:ℝ)*e^2 ≤ -Real.log (12/ξ) by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 12/ξ)] at h
    simpa [inv_div] using h
  obtain ⟨first,second⟩ := categorical_testing_upper hn observation indep meas
    (addressMass ρ) reference marginal e e0.le
  constructor
  · intro law
    have bound := first law
    norm_num at bound expBound
    change μ.real (rejectEvent observation reference e) ≤ ξ
    linarith
  · intro impure
    obtain ⟨a,far⟩ := reading_separation ρ pos tr η η0 η1 impure
    have test := second ⟨a, by dsimp [e]; linarith⟩
    change μ.real (rejectEvent observation reference e)ᶜ ≤ ξ
    linarith


end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassCategoricalTesting
