/- GID: D5/S3/Quantum/Analysis/NullConeGravity/VorticityVarianceThreshold
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/VorticityVarianceThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The quadratic strain-vorticity uncertainty law gives a sharp weighted variance threshold. -/

module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.VorticityVarianceThreshold

/-- Enumerate the positive modes by naturals, starting with mode one. -/
def frequency (n : ℕ) : ℝ := (n + 1 : ℕ)

private theorem frequency_pos (n : ℕ) : 0 < frequency n := by
  unfold frequency
  positivity

/-- The diagonal variance sequence weighted by a Sobolev order. -/
noncomputable def weighted (s : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  frequency n ^ (2*s) * a n

/-- Positivity of the two variances and the uncertainty bound for a quadratic bracket. -/
def uncertainty (b : ℝ) (a v : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ a n ∧ 0 ≤ v n ∧ b^2 * frequency n^4 ≤ 4*a n*v n

private theorem scaled_product (x s t b A V : ℝ) (hx : 0 < x)
    (h : b^2 * x^4 ≤ 4*A*V) :
    (b * x^(s+t+2))^2 ≤ 4 * (x^(2*s)*A) * (x^(2*t)*V) := by
  have hweights : (x^(s+t+2))^2 = x^(2*s)*x^(2*t)*x^4 := by
    rw [pow_two, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_natCast,
      ← Real.rpow_add hx]
    norm_num
    congr 1
    ring
  calc
    (b * x^(s+t+2))^2 = (x^(2*s)*x^(2*t)) * (b^2*x^4) := by
      rw [mul_pow, hweights]
      ring
    _ ≤ (x^(2*s)*x^(2*t)) * (4*A*V) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem lower_summability {b s t : ℝ} (hb : 0 < b) {a v : ℕ → ℝ}
    (hu : uncertainty b a v) (ha : Summable (weighted s a))
    (hv : Summable (weighted t v)) : Summable (fun n => frequency n ^ (s+t+2)) := by
  have hscaled : Summable (fun n => b * frequency n ^ (s+t+2)) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg hb.le (Real.rpow_nonneg (frequency_pos n).le _)) _ (ha.add hv)
    intro n
    obtain ⟨han, hvn, hproduct⟩ := hu n
    let X := weighted s a n
    let Y := weighted t v n
    let L := b * frequency n ^ (s+t+2)
    have hx : 0 ≤ X := mul_nonneg (Real.rpow_nonneg (frequency_pos n).le _) han
    have hy : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg (frequency_pos n).le _) hvn
    have hsquare : L^2 ≤ 4*X*Y := scaled_product (frequency n) s t b _ _
      (frequency_pos n) hproduct
    change L ≤ X+Y
    by_contra! hlt
    have hsum : 0 ≤ X+Y := add_nonneg hx hy
    have hstrict : (X+Y)^2 < L^2 := by
      exact sq_lt_sq' (by linarith) hlt
    nlinarith [sq_nonneg (X-Y)]
  have hinv := hscaled.mul_left b⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] using hinv

/-- Variances balancing the two weighted series while saturating the uncertainty law. -/
noncomputable def balanced (b s t : ℝ) (n : ℕ) : ℝ :=
  (b/2) * frequency n ^ (2+t-s)

private theorem balanced_product (b s t : ℝ) (n : ℕ) :
    4 * balanced b s t n * balanced b t s n = b^2 * frequency n^4 := by
  have hfreq := frequency_pos n
  unfold balanced
  calc
    _ = b^2 * (frequency n ^ (2+t-s) * frequency n ^ (2+s-t)) := by ring
    _ = _ := by
      have hexp : (2+t-s) + (2+s-t) = ((4 : ℕ) : ℝ) := by push_cast; ring
      rw [← Real.rpow_add hfreq, hexp, Real.rpow_natCast]

private theorem balanced_weight (b s t : ℝ) (n : ℕ) :
    weighted s (balanced b s t) n = (b/2) * frequency n ^ (s+t+2) := by
  have hfreq := frequency_pos n
  unfold weighted balanced
  calc
    _ = (b/2) * (frequency n ^ (2*s) * frequency n ^ (2+t-s)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hfreq]
      congr 2
      ring

private theorem frequency_series (p : ℝ) :
    Summable (fun n => frequency n ^ p) ↔ p < -1 := by
  rw [← Real.summable_nat_rpow]
  simpa only [frequency] using
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^p) 1)

/-- For quadratic mode brackets, simultaneous weighted variances are summable
exactly on the open half-plane. Inside it the balanced sequence saturates
the uncertainty product at every mode. -/
theorem variance_threshold :
    let law : ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop := uncertainty
    ∀ b s t : ℝ, 0 < b →
      ((∃ a v : ℕ → ℝ, law b a v ∧ Summable (weighted s a) ∧ Summable (weighted t v)) ↔
        s+t < -3) ∧
      (s+t < -3 → law b (balanced b s t) (balanced b t s) ∧
        Summable (weighted s (balanced b s t)) ∧
        Summable (weighted t (balanced b t s)) ∧
        ∀ n, 4 * balanced b s t n * balanced b t s n = b^2 * frequency n^4) := by
  dsimp only
  intro b s t hb
  have hconstruct (hst : s+t < -3) :
      uncertainty b (balanced b s t) (balanced b t s) ∧
      Summable (weighted s (balanced b s t)) ∧
      Summable (weighted t (balanced b t s)) ∧
      ∀ n, 4 * balanced b s t n * balanced b t s n = b^2 * frequency n^4 := by
    have hsum := (frequency_series (s+t+2)).2 (by linarith)
    have hsum' := hsum.mul_left (b/2)
    refine ⟨?_, ?_, ?_, balanced_product b s t⟩
    · intro n
      have hfn := frequency_pos n
      exact ⟨by unfold balanced; positivity, by unfold balanced; positivity,
        (balanced_product b s t n).ge⟩
    · simpa only [← balanced_weight] using hsum'
    · have hswap := (frequency_series (t+s+2)).2 (by linarith)
      simpa only [← balanced_weight] using hswap.mul_left (b/2)
  refine ⟨⟨?_, ?_⟩, hconstruct⟩
  · rintro ⟨a, v, huv, ha, hv⟩
    have hp := (frequency_series _).1 (lower_summability hb huv ha hv)
    linarith
  · intro hst
    obtain ⟨h, ha, hv, _⟩ := hconstruct hst
    exact ⟨_, _, h, ha, hv⟩

end D5.S3.Quantum.Analysis.NullConeGravity.VorticityVarianceThreshold
