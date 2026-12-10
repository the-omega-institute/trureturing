/- GID: D5/S3/Analytic/FiniteReadoutEnvelope
   generality: G
   mirror-B: D5/B/S3/Analytic/FiniteReadoutEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite outcome energy budget fixes the sharp weighted readout remainder. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite outcome energy controls a shared readout under a small change in weights. -/

public section

open scoped BigOperators

namespace FiniteReadoutEnvelope

private theorem square_envelope (c a u : ℝ) (hc : 0 < c) :
    let b := a ^ 2 / (4 * c)
    b - (-c * u ^ 2 + a * u) = c * (u - a / (2 * c)) ^ 2 := by
  dsimp only
  apply mul_right_cancel₀ (show (4 * c : ℝ) ≠ 0 by positivity)
  field_simp [hc.ne']
  ring

/-- A bound on each outcome's change and a deficit budget control the
gain in the supremum of a tilted two-coordinate score. -/
private theorem quantitative_outcome_envelope {Z ι E F : Type*} [Fintype ι]
    [Norm E] [Norm F]
    (d transverse : Z → ℝ) (e : Z → ι → E) (q : Z → ι → F)
    (change : Z → ι → ℝ) (A V L N g ε : ℝ)
    (hL : 0 ≤ L) (hg : 0 < g)
    (hε : 0 ≤ ε) (hε₂ : ε < 2)
    (he : ∀ z, (∑ i, ‖e z i‖ ^ 2) ≤ N)
    (hq : ∀ z, g ^ 2 * (∑ i, ‖q z i‖ ^ 2) ≤ d z)
    (hChange : ∀ z i, change z i ≤ L * ‖e z i‖ * ‖q z i‖)
    (hTransverse : ∀ z, transverse z - V ≤ ∑ i, change z i)
    (hWitness : ∃ z, d z = 0 ∧ transverse z = V) :
    let K := L * Real.sqrt N / g
    let f := fun z => (2 - ε) * (A - d z) + ε * transverse z
    let H := ⨆ z, f z
    let base := (2 - ε) * A + ε * V
    let remainder := ε ^ 2 * K ^ 2 / (4 * (2 - ε))
    (∀ z, 0 ≤ d z ∧ transverse z - V ≤ K * Real.sqrt (d z)) ∧
    0 ≤ H - base ∧ H - base ≤ remainder ∧
    ∀ z, f z = H →
      (2 - ε) * (Real.sqrt (d z) - ε * K / (2 * (2 - ε))) ^ 2 ≤
        remainder - (H - base) := by
  let K := L * Real.sqrt N / g
  let f := fun z => (2 - ε) * (A - d z) + ε * transverse z
  let H := ⨆ z, f z
  let base := (2 - ε) * A + ε * V
  let remainder := ε ^ 2 * K ^ 2 / (4 * (2 - ε))
  have hc : 0 < 2 - ε := sub_pos.mpr hε₂
  have hmod (z : Z) : 0 ≤ d z ∧ transverse z - V ≤ K * Real.sqrt (d z) := by
    let Q := ∑ i, ‖q z i‖ ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hd : 0 ≤ d z := (mul_nonneg (sq_nonneg g) hQ).trans (hq z)
    have hsq : (g * Real.sqrt Q) ^ 2 ≤ (Real.sqrt (d z)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt hd]
      exact hq z
    have hroot : Real.sqrt Q ≤ Real.sqrt (d z) / g :=
      (le_div_iff₀ hg).2 (by
        rw [mul_comm]
        exact (sq_le_sq₀ (mul_nonneg hg.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hsq)
    refine ⟨hd, (hTransverse z).trans ?_⟩
    calc
      (∑ i, change z i) ≤ ∑ i, L * (‖e z i‖ * ‖q z i‖) :=
        Finset.sum_le_sum fun i _ => by simpa only [mul_assoc] using hChange z i
      _ = L * (∑ i, ‖e z i‖ * ‖q z i‖) := (Finset.mul_sum ..).symm
      _ ≤ L * (Real.sqrt N * Real.sqrt Q) := by
        apply mul_le_mul_of_nonneg_left _ hL
        exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i => ‖e z i‖) (fun i => ‖q z i‖)).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (he z)) (Real.sqrt_nonneg Q))
      _ ≤ L * (Real.sqrt N * (Real.sqrt (d z) / g)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)) hL
      _ = K * Real.sqrt (d z) := by dsimp only [K]; ring
  have hbound (z : Z) : f z - base ≤
      remainder - (2 - ε) * (Real.sqrt (d z) - ε * K / (2 * (2 - ε))) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (hmod z).2 hε
    have hsq := Real.sq_sqrt (hmod z).1
    have hcertificate := square_envelope (2 - ε) (ε * K) (Real.sqrt (d z)) hc
    dsimp only at hcertificate
    dsimp only [f, base, remainder]
    rw [← mul_pow]
    linarith only [h, hsq,
      show (ε * K) ^ 2 / (4 * (2 - ε)) -
          (-(2 - ε) * Real.sqrt (d z) ^ 2 + (ε * K) * Real.sqrt (d z)) =
        (2 - ε) * (Real.sqrt (d z) - ε * K / (2 * (2 - ε))) ^ 2 from hcertificate,
      show (2 - ε) * Real.sqrt (d z) ^ 2 = (2 - ε) * d z by rw [hsq]]
  have hUpper (z : Z) : f z ≤ base + remainder := by
    have hs := mul_nonneg hc.le (sq_nonneg (Real.sqrt (d z) - ε * K / (2 * (2 - ε))))
    linarith only [hbound z, hs]
  obtain ⟨z₀, hd₀, hy₀⟩ := hWitness
  let _ : Nonempty Z := ⟨z₀⟩
  have hBaseWitness : f z₀ = base := by simp only [f, base, hd₀, hy₀, sub_zero]
  have hLower : base ≤ H :=
    hBaseWitness ▸ le_ciSup (show BddAbove (Set.range f) from ⟨base + remainder,
      fun _ ⟨z, hz⟩ => hz ▸ hUpper z⟩) z₀
  have hSup : H ≤ base + remainder := ciSup_le hUpper
  change (∀ z, _) ∧ 0 ≤ H - base ∧ H - base ≤ remainder ∧ _
  refine ⟨hmod, sub_nonneg.mpr hLower, by linarith only [hSup], ?_⟩
  intro z hz
  have h := hbound z
  change f z = H at hz
  rw [hz] at h
  linarith only [h]

/-- With a single real outcome, two candidate data sets attain the
quantitative envelope bound for every allowed choice of the parameters. -/
private theorem quantitative_outcome_envelope_attained (A V L N g ε : ℝ)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hg : 0 < g) (hε : 0 ≤ ε) (hε₂ : ε < 2) :
    let K := L * Real.sqrt N / g
    ∃ (d transverse : Bool → ℝ) (e q change : Bool → Unit → ℝ),
      (∀ z, (∑ i, ‖e z i‖ ^ 2) = N) ∧
      (∀ z, g ^ 2 * (∑ i, ‖q z i‖ ^ 2) ≤ d z) ∧
      (∀ z i, change z i ≤ L * ‖e z i‖ * ‖q z i‖) ∧
      (∀ z, transverse z - V ≤ ∑ i, change z i) ∧
      (∃ z, d z = 0 ∧ transverse z = V) ∧
      (⨆ z, (2 - ε) * (A - d z) + ε * transverse z) =
        (2 - ε) * A + ε * V + ε ^ 2 * K ^ 2 / (4 * (2 - ε)) := by
  let K := L * Real.sqrt N / g
  let target := ε * K / (2 * (2 - ε))
  let magnitude := fun z : Bool => if z then target else 0
  let d := fun z => magnitude z ^ 2
  let transverse := fun z => V + K * magnitude z
  let e := fun (_ : Bool) (_ : Unit) => Real.sqrt N
  let q := fun (z : Bool) (_ : Unit) => magnitude z / g
  let change := fun (z : Bool) (_ : Unit) => K * magnitude z
  have hc : 0 < 2 - ε := sub_pos.mpr hε₂
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hL (Real.sqrt_nonneg _)) hg.le
  have htarget : 0 ≤ target := div_nonneg (mul_nonneg hε hK) (mul_pos two_pos hc).le
  have hm (z : Bool) : 0 ≤ magnitude z := by cases z <;> simp [magnitude, htarget]
  have he (z : Bool) : (∑ i, ‖e z i‖ ^ 2) = N := by
    simp only [Fintype.sum_unique, e, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg N), Real.sq_sqrt hN]
  have hq (z : Bool) : g ^ 2 * (∑ i, ‖q z i‖ ^ 2) ≤ d z := by
    simp only [Fintype.sum_unique, q, d, Real.norm_eq_abs, sq_abs, ← mul_pow]
    rw [mul_div_cancel₀ _ hg.ne']
  have hCh (z : Bool) (i : Unit) : change z i ≤ L * ‖e z i‖ * ‖q z i‖ := by
    dsimp only [change, e, q, K]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg N),
      abs_of_nonneg (div_nonneg (hm z) hg.le)]
    exact le_of_eq (by ring)
  have hTrans (z : Bool) : transverse z - V ≤ ∑ i, change z i := by
    simp only [Fintype.sum_unique, transverse, change, add_sub_cancel_left, le_refl]
  have hWitness : ∃ z, d z = 0 ∧ transverse z = V := by
    exact ⟨false, by simp [d, magnitude], by simp [transverse, magnitude]⟩
  refine ⟨d, transverse, e, q, change, he, hq, hCh, hTrans, hWitness, ?_⟩
  let f := fun z => (2 - ε) * (A - d z) + ε * transverse z
  let base := (2 - ε) * A + ε * V
  let remainder := ε ^ 2 * K ^ 2 / (4 * (2 - ε))
  have hR : 0 ≤ remainder :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos (by norm_num) hc).le
  have hTrue : f true = base + remainder := by
    have h := square_envelope (2 - ε) (ε * K) target hc
    dsimp only at h
    rw [show ε * K / (2 * (2 - ε)) = target from rfl, sub_self, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, mul_pow] at h
    change (2 - ε) * (A - target ^ 2) + ε * (V + K * target) = base + remainder
    dsimp only [base, remainder]
    linarith only [h]
  have hFalse : f false = base := by simp [f, d, transverse, magnitude, base]
  have hBound (z : Bool) : f z ≤ base + remainder := by
    cases z with
    | false => rw [hFalse]; exact le_add_of_nonneg_right hR
    | true => rw [hTrue]
  change (⨆ z, f z) = base + remainder
  have hAbove : BddAbove (Set.range f) :=
    ⟨base + remainder, fun _ ⟨z, hz⟩ => hz ▸ hBound z⟩
  exact le_antisymm (ciSup_le hBound) (hTrue ▸ le_ciSup hAbove true)

/-- The envelope law and a realization of its sharp remainder. -/
@[expose] noncomputable def envelopeLaw (A V L N g ε weightSquare : ℝ) : Prop :=
  let K := L * Real.sqrt N / g
  let base := (2 - ε) * A + ε * V
  let remainder := weightSquare * K ^ 2 / (4 * (2 - ε))
  (∀ {Z ι E F : Type} [Fintype ι] [Norm E] [Norm F]
    (d transverse : Z → ℝ) (e : Z → ι → E) (q : Z → ι → F)
    (change : Z → ι → ℝ),
    (∀ z, (∑ i, ‖e z i‖ ^ 2) ≤ N) →
    (∀ z, g ^ 2 * (∑ i, ‖q z i‖ ^ 2) ≤ d z) →
    (∀ z i, change z i ≤ L * ‖e z i‖ * ‖q z i‖) →
    (∀ z, transverse z - V ≤ ∑ i, change z i) →
    (∃ z, d z = 0 ∧ transverse z = V) →
    let f := fun z => (2 - ε) * (A - d z) + ε * transverse z
    let H := ⨆ z, f z
    (∀ z, 0 ≤ d z ∧ transverse z - V ≤ K * Real.sqrt (d z)) ∧
    0 ≤ H - base ∧ H - base ≤ remainder ∧
    ∀ z, f z = H →
      (2 - ε) * (Real.sqrt (d z) - ε * K / (2 * (2 - ε))) ^ 2 ≤
        remainder - (H - base)) ∧
  (∃ (d transverse : Bool → ℝ) (e q change : Bool → Unit → ℝ),
    (∀ z, (∑ i, ‖e z i‖ ^ 2) = N) ∧
    (∀ z, g ^ 2 * (∑ i, ‖q z i‖ ^ 2) ≤ d z) ∧
    (∀ z i, change z i ≤ L * ‖e z i‖ * ‖q z i‖) ∧
    (∀ z, transverse z - V ≤ ∑ i, change z i) ∧
    (∃ z, d z = 0 ∧ transverse z = V) ∧
    (⨆ z, (2 - ε) * (A - d z) + ε * transverse z) = base + remainder)

/-- The quadratic remainder from a finite outcome energy budget is sharp.
Every optimizer also obeys a square bound on its primary deficit. -/
theorem sharp_finite_readout_envelope (A V L N g ε : ℝ)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hg : 0 < g) (hε : 0 ≤ ε) (hε₂ : ε < 2) :
    let weightSquare := ε ^ 2
    envelopeLaw A V L N g ε weightSquare := by
  change envelopeLaw A V L N g ε (ε ^ 2)
  dsimp only [envelopeLaw]
  refine ⟨?_, quantitative_outcome_envelope_attained A V L N g ε hL hN hg hε hε₂⟩
  intro Z ι E F _ _ _ d transverse e q change he hq hChange hTransverse hWitness
  exact quantitative_outcome_envelope d transverse e q change A V L N g ε
    hL hg hε hε₂ he hq hChange hTransverse hWitness

end FiniteReadoutEnvelope
