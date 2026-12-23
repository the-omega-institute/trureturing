/- GID: D5/S3/Observer/Conditioning/SharedWiringExposure
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SharedWiringExposure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two independent exposures sharing an unread fair involution determine the original probability law up to global reversal. -/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace D5.S3.Observer.Conditioning.SharedWiringExposure

private theorem outer_identifies {I : Type*} (u v : I → ℝ)
    (rows : ∀ i j, u i * u j = v i * v j) : u = v ∨ u = -v := by
  by_cases zero : ∀ i, u i = 0
  · left
    funext i
    have h := rows i i
    rw [zero i, zero_mul] at h
    have h' : v i = 0 := (mul_self_eq_zero.mp h.symm)
    rw [zero i,h']
  · obtain ⟨i, nonzero⟩ := not_forall.mp zero
    have diagonal := rows i i
    have factors : (u i-v i)*(u i+v i)=0 := by nlinarith
    rcases mul_eq_zero.mp factors with plus|minus
    · left
      funext j
      have eq := rows i j
      rw [←sub_eq_zero.mp plus] at eq
      exact mul_left_cancel₀ nonzero eq
    · right
      funext j
      change u j = -(v j)
      have eq := rows i j
      have flip : v i = -(u i) := by linarith
      rw [flip] at eq
      apply mul_left_cancel₀ nonzero
      linarith

private def report {I : Type*} (u v : I → ℝ) (i j : I) : ℝ :=
  (u i * u j + v i * v j)/2

/-- A common normalized coordinate recovers the two marginal functions as an unordered pair. -/
private theorem identify_pair {I : Type*} (u v w z : I → ℝ) (e : I)
    (ue : u e=1) (ve : v e=1) (we : w e=1) (ze : z e=1)
    (eq : ∀ i j, report u v i j = report w z i j) :
    (u=w ∧ v=z) ∨ (u=z ∧ v=w) := by
  have marg (i : I) : u i+v i=w i+z i := by
    have h := eq i e
    unfold report at h
    rw [ue,ve,we,ze] at h
    linarith
  have rows (i j : I) : (u i-v i)*(u j-v j)=(w i-z i)*(w j-z j) := by
    have h := eq i j
    unfold report at h
    have cross := congrArg₂ (· * · : ℝ → ℝ → ℝ) (marg i) (marg j)
    nlinarith
  rcases outer_identifies (u-v) (w-z) rows with same|opposite
  · left
    constructor <;> funext i <;> have h := congrFun same i <;>
      change u i-v i = w i-z i at h <;> linarith [marg i]
  · right
    constructor <;> funext i <;> have h := congrFun opposite i <;>
      change u i-v i = -(w i-z i) at h <;> linarith [marg i]

section
variable {X : Type*} [MeasurableSpace X]

/-- Two independent draws use the same fair choice of wiring. -/
private def sharedJoint (e : X ≃ᵐ X) (μ : Measure X) : Measure (X × X) :=
  let ν := Measure.map e μ
  (1 / 2 : ℝ≥0∞) • (μ.prod μ + ν.prod ν)

/-- The average of the input law and its reflected law. -/
private def symmetricMarginal (e : X ≃ᵐ X) (μ : Measure X) : Measure X :=
  (1 / 2 : ℝ≥0∞) • (μ + Measure.map e μ)

private theorem sharedJoint_apply_rectangle (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (E F : Set X) :
    sharedJoint e μ (E ×ˢ F) =
      (1 / 2 : ℝ≥0∞) * (μ E * μ F + (Measure.map e μ) E * (Measure.map e μ) F) := by
  simp only [sharedJoint, Measure.smul_apply, Measure.add_apply, Measure.prod_prod, smul_eq_mul]

private theorem sharedJoint_real_rectangle (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (E F : Set X) :
    (sharedJoint e μ).real (E ×ˢ F) =
      (μ.real E * μ.real F + (Measure.map e μ).real E * (Measure.map e μ).real F) / 2 := by
  rw [sharedJoint, measureReal_ennreal_smul_apply,
    measureReal_add_apply (measure_ne_top (μ.prod μ) (E ×ˢ F))
      (measure_ne_top ((Measure.map e μ).prod (Measure.map e μ)) (E ×ˢ F))]
  simp only [measureReal_prod_prod]
  norm_num
  ring

private theorem symmetricMarginal_real (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (E : Set X) :
    (symmetricMarginal e μ).real E = (μ.real E + (Measure.map e μ).real E) / 2 := by
  rw [symmetricMarginal, measureReal_ennreal_smul_apply,
    measureReal_add_apply (measure_ne_top μ E) (measure_ne_top (Measure.map e μ) E)]
  norm_num
  ring

private theorem sharedJoint_rectangle_univ (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (E : Set X) : sharedJoint e μ (E ×ˢ univ) = symmetricMarginal e μ E := by
  simp only [sharedJoint_apply_rectangle, measure_univ, mul_one, symmetricMarginal,
    Measure.smul_apply, Measure.add_apply, smul_eq_mul]

private theorem sharedJoint_real_rectangle_univ (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (E : Set X) : (sharedJoint e μ).real (E ×ˢ univ) = (symmetricMarginal e μ).real E := by
  simp only [measureReal_def, sharedJoint_rectangle_univ]

/-- Applying the reflection twice restores the input law on the entire space. -/
private theorem map_involutive (e : X ≃ᵐ X) (he : Function.Involutive e) (μ : Measure X) :
    Measure.map e (Measure.map e μ) = μ := by
  have hcomp : (e : X → X) ∘ (e : X → X) = id := funext he
  rw [Measure.map_map e.measurable e.measurable, hcomp, Measure.map_id]

/-- A global change of wiring leaves the entire joint measure unchanged. -/
private theorem sharedJoint_map (e : X ≃ᵐ X) (he : Function.Involutive e) (μ : Measure X) :
    sharedJoint e (Measure.map e μ) = sharedJoint e μ := by
  dsimp only [sharedJoint]
  rw [map_involutive e he μ, add_comm]

/-- For probability measures the real-valued measurable-set readings determine the law. -/
private theorem measure_eq_of_real (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ E : Set X, MeasurableSet E → μ.real E = ν.real E) : μ = ν := by
  exact Measure.ext fun E hE =>
    (measureReal_eq_measureReal_iff (measure_ne_top μ E) (measure_ne_top ν E)).mp (h E hE)
end

/-- A calibrated reading space and the involution reversing its probe wiring. -/
structure Wiring where
  carrier : Type
  space : MeasurableSpace carrier
  flip : @MeasurableEquiv carrier carrier space space
  twice : Function.Involutive flip

instance (W : Wiring) : MeasurableSpace W.carrier := W.space

/-- Two independent exposures share one fair wiring bit. -/
def joint (W : Wiring) (μ : ProbabilityMeasure W.carrier) : Measure (W.carrier × W.carrier) :=
  let input := (μ : Measure W.carrier)
  let reflected := Measure.map W.flip input
  (1 / 2 : ℝ≥0∞) • (input.prod input + reflected.prod reflected)

/-- Equality of reports identifies the input law up to the same reflection throughout its space. -/
def wiringLaw (W : Wiring) (readout : ProbabilityMeasure W.carrier → Measure (W.carrier × W.carrier)) : Prop :=
  ∀ μ ν : ProbabilityMeasure W.carrier, readout μ = readout ν ↔
    (μ : Measure W.carrier) = ν ∨ Measure.map W.flip (μ : Measure W.carrier) = ν

/-- The probability of a specified binary observation with positive-label mass p. -/
private def bin (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p

/-- Independent fair relabelling at every draw averages each factor separately. -/
private def independentBinary {k : ℕ} (p : ℝ) (word : Fin k → Bool) : ℝ :=
  ∏ i, (bin p (word i)+bin p (!(word i)))/2

private def agrees (p : ℝ) : ℝ := p*p+(1-p)*(1-p)

private theorem redraws {k : ℕ} (p : ℝ) (word : Fin k → Bool) :
    independentBinary p word = (1/2 : ℝ)^k := by
  have fair (b : Bool) : (bin p b+bin p (!b))/2 = 1/2 := by
    cases b <;> simp [bin]
  simp [independentBinary, fair]

/-- The positive point mass and a 3:1 coin have identical redrawn-wiring word reports
at every length, and their shared-wiring two-exposure agreement probabilities differ. -/
private theorem binary_witness :
    (∀ (k : ℕ) (w : Fin k → Bool), independentBinary 1 w=independentBinary (3/4) w) ∧
    agrees 1=1 ∧ agrees (3/4)=5/8 := by
  refine ⟨fun k w => by rw [redraws,redraws],?_,?_⟩ <;> norm_num [agrees]

/-- The pair-report law recovers an arbitrary input distribution up to the common wiring involution. -/
theorem shared_wiring_identifies (W : Wiring) : wiringLaw W (joint W) := by
  intro μ ν
  let e := W.flip
  let m : Measure W.carrier := μ
  let n : Measure W.carrier := ν
  have : IsProbabilityMeasure m := μ.property
  have : IsProbabilityMeasure n := ν.property
  change sharedJoint e m = sharedJoint e n ↔ m=n ∨ Measure.map e m = n
  constructor
  · intro paired
    have eq (E F : Set W.carrier) := congrArg
      (fun η : Measure (W.carrier × W.carrier) => η.real (E ×ˢ F)) paired
    have matrix (E F : Set W.carrier) : report m.real (Measure.map e m).real E F =
        report n.real (Measure.map e n).real E F := by
      simpa only [sharedJoint_real_rectangle,report] using eq E F
    obtain same|opposite := identify_pair m.real (Measure.map e m).real n.real (Measure.map e n).real
      univ (by simp) (by simp) (by simp) (by simp) matrix
    · exact Or.inl (measure_eq_of_real m n (fun E _ => congrFun same.1 E))
    · exact Or.inr (measure_eq_of_real _ _ (fun E _ => congrFun opposite.2 E))
  · rintro (h|h)
    · rw [h]
    · rw [←h,sharedJoint_map e W.twice m]

end D5.S3.Observer.Conditioning.SharedWiringExposure
