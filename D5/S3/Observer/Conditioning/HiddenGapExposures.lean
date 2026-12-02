/- GID: D5/S3/Observer/Conditioning/HiddenGapExposures
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/HiddenGapExposures
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Erasing independent countable time gaps preserves every finite exposure word. -/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Retain-or-redraw exposures at independent random times -/

noncomputable section
namespace D5.S3.Observer.Conditioning.HiddenGapExposures

structure Clock where
  weight : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ weight k
  unitMass : HasSum weight 1

def retention (G : Clock) (ρ : ℝ) : ℝ := ∑' n, G.weight n * ρ ^ n

variable {A : Type*} [CommRing A] [Algebra ℝ A]

def step (E : A →ₗ[ℝ] ℝ) (u : ℝ) (a : A) : A :=
  u • a + ((1-u)*E a) • 1

/-- Likelihood of the remaining exposures with a stationary reset after each observed gap. -/
def future (E : A →ₗ[ℝ] ℝ) (u : ℝ) : List A → A
  | [] => 1
  | f :: fs => step E u (f * future E u fs)

/-- Sum the separately tagged likelihood over a new independent gap at each exposure. -/
def hidden (E : A →ₗ[ℝ] ℝ) (G : Clock) (ρ : ℝ) : List A → A → ℝ
  | [], h => E h
  | f :: fs, h => ∑' n, G.weight n * hidden E G ρ fs (step E (ρ^n) h * f)

private theorem sum_rate (G : Clock) {ρ : ℝ} (l : 0 ≤ ρ) (h : ρ ≤ 1) :
    HasSum (fun n => G.weight n * ρ^n) (retention G ρ) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (f := G.weight) _ _ G.unitMass.summable
  · intro n
    exact mul_nonneg (G.nonneg n) (pow_nonneg l n)
  · intro n
    exact mul_le_of_le_one_right (G.nonneg n) (pow_le_one₀ l h)

private theorem affine_pair (E : A →ₗ[ℝ] ℝ) (u : ℝ) (h f : A) :
    E (step E u h * f) = u * E (h*f) + (1-u) * E h * E f := by
  simp [step,add_mul]

private theorem right_pair (E : A →ₗ[ℝ] ℝ) (u : ℝ) (h f : A) :
    E (h * step E u f) = u * E (h*f) + (1-u) * E h * E f := by
  rw [mul_comm h (step E u f),affine_pair,mul_comm f h]
  ring

private theorem sum_affine (G : Clock) {ρ : ℝ} (l : 0 ≤ ρ) (h : ρ ≤ 1) (a b : ℝ) :
    HasSum (fun n => G.weight n * (ρ^n*a+(1-ρ^n)*b))
      (retention G ρ*a+(1-retention G ρ)*b) := by
  have r := sum_rate G l h
  convert (r.mul_right a).add ((G.unitMass.sub r).mul_right b) using 1
  ext n
  ring

private theorem erase (E : A →ₗ[ℝ] ℝ) (G : Clock) {ρ : ℝ} (l : 0 ≤ ρ) (u : ρ ≤ 1)
    (fs : List A) (h : A) : hidden E G ρ fs h = E (h * future E (retention G ρ) fs) := by
  induction fs generalizing h with
  | nil => simp [hidden,future]
  | cons f fs ih =>
    simp only [hidden,future,ih,mul_assoc,affine_pair,right_pair]
    exact (sum_affine G l u _ _).tsum_eq

private theorem compound (E : A →ₗ[ℝ] ℝ) (e : E 1 = 1) (u v : ℝ) (h : A) :
    step E u (step E v h) = step E (u*v) h := by
  have mean : E (step E v h) = E h := by simp [step,e]; ring
  rw [step,mean]
  simp only [step,smul_add,smul_smul,add_assoc]
  congr 1
  rw [← add_smul]
  congr 1
  ring

private theorem iterate (E : A →ₗ[ℝ] ℝ) (e : E 1 = 1) (ρ : ℝ) (n : ℕ) (f : A) :
    (step E ρ)^[n] f = step E (ρ^n) f := by
  induction n generalizing f with
  | zero => simp [step]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,compound E e,pow_succ]

private theorem centered (E : A →ₗ[ℝ] ℝ) (u v : ℝ) (f g h : A) (ef : E f = 0) (eh : E h = 0) :
    E (f * step E u g) = u*E (f*g) ∧
    E (f * step E u (g * step E v h)) = u*v*E (f*g*h) := by
  constructor
  · rw [right_pair,ef]; ring
  · rw [right_pair,ef,← mul_assoc f g (step E v h),right_pair,eh]; ring

def ExposureLaw (G : Clock) (ρ r : ℝ) : Prop :=
  0 ≤ ρ → ρ ≤ 1 →
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (E : A →ₗ[ℝ] ℝ), E 1 = 1 →
    (∀ n f, (step E ρ)^[n] f = step E (ρ^n) f) ∧
    (∀ fs h, hidden E G ρ fs h = E (h * future E r fs)) ∧
    (∀ (u v : ℝ) (f g h : A), E f = 0 → E h = 0 →
      E (f * step E u g) = u*E (f*g) ∧
      E (f * step E u (g * step E v h)) = u*v*E (f*g*h)) ∧
    (∀ f g h : A, E f = 0 → E h = 0 →
      hidden E G ρ [g] f = r*E (f*g) ∧ hidden E G ρ [g,h] f = r^2*E (f*g*h))

private theorem exposure_at_mean (G : Clock) (ρ : ℝ) : ExposureLaw G ρ (retention G ρ) := by
  intro l u A _ _ E e
  refine ⟨iterate E e ρ,erase E G l u,centered E,?_⟩
  intro f g h ef eh
  simpa only [erase E G l u,future,mul_one,pow_two] using
    centered E (retention G ρ) (retention G ρ) f g h ef eh

private def mean : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

private def contrast : ℝ × ℝ := (1,-1)

private theorem read_contrast (G : Clock) (ρ z : ℝ) (lower : 0 ≤ ρ) (upper : ρ ≤ 1)
    (law : ExposureLaw G ρ z) : hidden mean G ρ [contrast] contrast = z := by
  have norm : mean 1 = 1 := by norm_num [mean]
  have zero : mean contrast = 0 := by norm_num [mean,contrast]
  have unit : mean (contrast * contrast) = 1 := by norm_num [mean,contrast]
  have hr := (law lower upper _ mean norm).2.2.2
    contrast contrast contrast zero zero
  simpa [unit] using hr.1

/-- A candidate coefficient satisfies the window law precisely when it agrees with the
measured retention throughout the admissible parameter range. -/
def EffectiveLaw (G : Clock) (ρ r : ℝ) : Prop :=
  ∀ z : ℝ, ExposureLaw G ρ z ↔ (0 ≤ ρ → ρ ≤ 1 → z = r)

/-- On every admissible base retention, the mean of the gap retentions is exactly the
coefficient reproducing all finite exposure windows and the tagged central readings. -/
theorem hidden_gap_exposures (G : Clock) (ρ : ℝ) : EffectiveLaw G ρ (retention G ρ) := by
  intro z
  constructor
  · intro law lower upper
    exact (read_contrast G ρ z lower upper law).symm.trans
      (read_contrast G ρ _ lower upper (exposure_at_mean G ρ))
  · intro same lower upper
    rw [same lower upper]
    exact exposure_at_mean G ρ lower upper

end D5.S3.Observer.Conditioning.HiddenGapExposures
