/- GID: D5/S3/Geometry/Lorentz/RadialWardTide
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/RadialWardTide
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Radial Ward tide kernels have sharp exterior endpoint enclosures. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-radius derivative kernels for the two radial packet plateaus. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace RadialWardTide

open MeasureTheory Filter

noncomputable def earlyMagnitude (R d : ℝ) : ℝ :=
  24 / d ^ 5 + 12 / (R * d ^ 4) + 6 / (R ^ 2 * d ^ 3) + 3 / (R ^ 3 * d ^ 2)

noncomputable def lateKernel (R d : ℝ) : ℝ :=
  24 / d ^ 5 - 12 / (R * d ^ 4) + 6 / (R ^ 2 * d ^ 3) - 3 / (R ^ 3 * d ^ 2)

private theorem early_factor (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    earlyMagnitude R d = 3 * (2 + d / R) * ((d / R) ^ 2 + 4) / d ^ 5 := by
  unfold earlyMagnitude
  field_simp
  ring

private theorem late_factor (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    lateKernel R d = (2 * R - d) * (3 * ((d / R) ^ 2 + 4) / (R * d ^ 5)) := by
  unfold lateKernel
  field_simp
  ring

private theorem inv_pow_lt (x y : ℝ) (hx : 0 < x) (hxy : x < y) (n : ℕ) (hn : n ≠ 0) :
    1 / y ^ n < 1 / x ^ n :=
  one_div_lt_one_div_of_lt (pow_pos hx _) (pow_lt_pow_left₀ hxy hx.le hn)

private theorem early_anti (R x y : ℝ) (hR : 0 < R) (hx : 0 < x) (hxy : x < y) :
    earlyMagnitude R y < earlyMagnitude R x := by
  have h5 := inv_pow_lt x y hx hxy 5 (by decide)
  have h4 := inv_pow_lt x y hx hxy 4 (by decide)
  have h3 := inv_pow_lt x y hx hxy 3 (by decide)
  have h2 := inv_pow_lt x y hx hxy 2 (by decide)
  have h5' := mul_lt_mul_of_pos_left h5 (show (0 : ℝ) < 24 by norm_num)
  have h4' := mul_lt_mul_of_pos_left h4 (show 0 < 12 / R by positivity)
  have h3' := mul_lt_mul_of_pos_left h3 (show 0 < 6 / R ^ 2 by positivity)
  have h2' := mul_lt_mul_of_pos_left h2 (show 0 < 3 / R ^ 3 by positivity)
  have h5'' : 24 / y ^ 5 < 24 / x ^ 5 := by simpa only [div_eq_mul_inv, one_mul] using h5'
  unfold earlyMagnitude
  simpa only [div_mul_div_comm, mul_one] using
    add_lt_add (add_lt_add (add_lt_add h5'' h4') h3') h2'

private theorem late_anti (R x y : ℝ) (hR : 0 < R) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ 2 * R) : lateKernel R y < lateKernel R x := by
  let residual := fun d : ℝ => 12 / (R * d ^ 5) + 3 / (R ^ 3 * d ^ 3)
  have hfactor (d : ℝ) (hd : 0 < d) :
      3 * ((d / R) ^ 2 + 4) / (R * d ^ 5) = residual d := by
    dsimp [residual]
    field_simp
    ring
  have h5 := mul_lt_mul_of_pos_left (inv_pow_lt x y hx hxy 5 (by decide))
    (show 0 < 12 / R by positivity)
  have h3 := mul_lt_mul_of_pos_left (inv_pow_lt x y hx hxy 3 (by decide))
    (show 0 < 3 / R ^ 3 by positivity)
  have hres : residual y < residual x := by
    simpa only [residual, div_mul_div_comm, mul_one] using add_lt_add h5 h3
  have hpositive : 0 < residual y := by
    dsimp [residual]
    have : 0 < y := hx.trans hxy
    positivity
  rw [late_factor R y hR (hx.trans hxy), late_factor R x hR hx,
    hfactor y (hx.trans hxy), hfactor x hx]
  exact mul_lt_mul (by linarith) hres.le hpositive (by linarith)

private theorem weighted_lower {ι : Type*} [Fintype ι] (w v : ι → ℝ) (bound : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, bound ≤ v i) :
    (∑ i, w i) * bound ≤ ∑ i, w i * v i ∧
    ((∑ i, w i) * bound = ∑ i, w i * v i ↔ ∀ i, 0 < w i → v i = bound) := by
  have hdiff : (∑ i, w i * (v i - bound)) =
      (∑ i, w i * v i) - (∑ i, w i) * bound := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hn (i : ι) : 0 ≤ w i * (v i - bound) :=
    mul_nonneg (hw i) (sub_nonneg.mpr (hv i))
  have hs : 0 ≤ (∑ i, w i * (v i - bound)) := Finset.sum_nonneg (fun i _ => hn i)
  refine ⟨by linarith only [hdiff, hs], ?_⟩
  constructor
  · intro heq i hi
    have hz : (∑ i, w i * (v i - bound)) = 0 := by linarith
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hi.ne')
  · intro h
    have hz : (∑ i, w i * (v i - bound)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases (hw i).eq_or_lt with hz | hp
      · simp [← hz]
      · simp [h i hp]
    linarith

/-- The two endpoints bound every positive-weight mixture of interval values.
Equality records precisely the occupied endpoint locations. -/
noncomputable def endpointEnclosure (K : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (w d : ι → ℝ), (∀ i, 0 ≤ w i) →
    (∀ i, a ≤ d i ∧ d i ≤ b) →
    let total := ∑ i, w i
    let response := ∑ i, w i * K (d i)
    total * K b ≤ response ∧ response ≤ total * K a ∧
    (total * K b = response ↔ ∀ i, 0 < w i → d i = b) ∧
    (response = total * K a ↔ ∀ i, 0 < w i → d i = a)

private theorem enclose (K : ℝ → ℝ) (a b : ℝ)
    (hanti : ∀ x y : ℝ, a ≤ x → y ≤ b → x < y → K y < K x) :
    endpointEnclosure K a b := by
  intro ι inst w d hw hd
  let total := ∑ i, w i
  let response := ∑ i, w i * K (d i)
  have lower (i : ι) : K b ≤ K (d i) := by
    rcases (hd i).2.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (hanti _ _ (hd i).1 le_rfl hlt).le
  have upper (i : ι) : K (d i) ≤ K a := by
    rcases (hd i).1.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (hanti _ _ le_rfl (hd i).2 hlt).le
  obtain ⟨hmin, heqmin⟩ := weighted_lower w (fun i => K (d i)) (K b) hw lower
  obtain ⟨hmax, heqmax⟩ := weighted_lower w (fun i => -K (d i)) (-K a) hw
    (fun i => neg_le_neg (upper i))
  simp only [mul_neg, Finset.sum_neg_distrib] at hmax heqmax
  refine ⟨hmin, by linarith, ?_, ?_⟩
  · rw [heqmin]
    constructor
    · intro h i hi
      rcases (hd i).2.eq_or_lt with heq | hlt
      · exact heq
      · exact ((hanti _ _ (hd i).1 le_rfl hlt).ne (h i hi).symm).elim
    · intro h i hi
      rw [h i hi]
  · change response = total * K a ↔ _
    have hsign : response = total * K a ↔ - (total * K a) = -response := by
      constructor <;> intro h <;> linarith
    rw [hsign, heqmax]
    constructor
    · intro h i hi
      rcases (hd i).1.eq_or_lt with heq | hlt
      · exact heq.symm
      · exact ((hanti _ _ le_rfl (hd i).2 hlt).ne (neg_injective (h i hi))).elim
    · intro h i hi
      rw [h i hi]

/-- Sharp endpoint bounds for a positive integrable density with almost
everywhere interval support on its nonzero set. -/
noncomputable def integralEnclosure (K : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (w d : X → ℝ),
    Integrable w μ → Measurable d →
    (∀ᵐ i ∂μ, 0 ≤ w i) → (∀ᵐ i ∂μ, w i ≠ 0 → a ≤ d i ∧ d i ≤ b) →
    let total := ∫ i, w i ∂μ
    let response := ∫ i, w i * K (d i) ∂μ
    Integrable (fun i => w i * K (d i)) μ ∧
    total * K b ≤ response ∧ response ≤ total * K a ∧
    (total * K b = response ↔ ∀ᵐ i ∂μ, 0 < w i → d i = b) ∧
    (response = total * K a ↔ ∀ᵐ i ∂μ, 0 < w i → d i = a)

private theorem enclose_integral (K : ℝ → ℝ) (a b : ℝ) (hK : Measurable K) (hb : 0 ≤ K b)
    (hanti : ∀ x y : ℝ, a ≤ x → y ≤ b → x < y → K y < K x) :
    integralEnclosure K a b := by
  intro X inst μ w d hw hmeas hnonneg hsupport
  let response := fun i => w i * K (d i)
  have hpoint : ∀ᵐ i ∂μ, w i * K b ≤ response i ∧ response i ≤ w i * K a := by
    filter_upwards [hnonneg, hsupport] with i hi hs
    by_cases hz : w i = 0
    · simp [response, hz]
    obtain ⟨hlo, hhi⟩ := hs hz
    have hlo' : K (d i) ≤ K a := by
      rcases hlo.eq_or_lt with h | h
      · rw [← h]
      · exact (hanti _ _ le_rfl hhi h).le
    have hhi' : K b ≤ K (d i) := by
      rcases hhi.eq_or_lt with h | h
      · rw [h]
      · exact (hanti _ _ hlo le_rfl h).le
    exact ⟨mul_le_mul_of_nonneg_left hhi' hi, mul_le_mul_of_nonneg_left hlo' hi⟩
  have hleft : Integrable (fun i => w i * K b) μ := hw.mul_const _
  have hright : Integrable (fun i => w i * K a) μ := hw.mul_const _
  have hresp : Integrable response μ := hright.mono_nonneg
    (hw.aestronglyMeasurable.mul (hK.comp hmeas).aestronglyMeasurable)
    ((hnonneg.and hpoint).mono fun _ h => (mul_nonneg h.1 hb).trans h.2.1)
    (hpoint.mono fun _ h => h.2)
  have hlo := integral_mono_ae hleft hresp (hpoint.mono fun _ h => h.1)
  have hhi := integral_mono_ae hresp hright (hpoint.mono fun _ h => h.2)
  have heqlo := integral_eq_iff_of_ae_le hleft hresp (hpoint.mono fun _ h => h.1)
  have heqhi := integral_eq_iff_of_ae_le hresp hright (hpoint.mono fun _ h => h.2)
  rw [integral_mul_const] at hlo hhi heqlo heqhi
  refine ⟨hresp, hlo, hhi, heqlo.trans ?_, heqhi.trans ?_⟩
  · constructor
    · intro h
      filter_upwards [h, hsupport] with i he hs hp
      change w i * K b = w i * K (d i) at he
      rcases (hs hp.ne').2.eq_or_lt with heq | hlt
      · exact heq
      · exact ((hanti _ _ (hs hp.ne').1 le_rfl hlt).ne
          (mul_left_cancel₀ hp.ne' he)).elim
    · intro h
      filter_upwards [h, hnonneg] with i hi hn
      rcases hn.eq_or_lt with heq | hlt
      · simp [response, ← heq]
      · simp [response, hi hlt]
  · constructor
    · intro h
      filter_upwards [h, hsupport] with i he hs hp
      change w i * K (d i) = w i * K a at he
      rcases (hs hp.ne').1.eq_or_lt with heq | hlt
      · exact heq.symm
      · exact ((hanti _ _ le_rfl (hs hp.ne').2 hlt).ne
          (mul_left_cancel₀ hp.ne' he)).elim
    · intro h
      filter_upwards [h, hnonneg] with i hi hn
      rcases hn.eq_or_lt with heq | hlt
      · simp [response, ← heq]
      · simp [response, hi hlt]

/-- The signed late tide changes sign at the cutoff distance. Both kernel
magnitudes decrease in the exterior interval used for endpoint enclosures. -/
noncomputable def kernelLaw (R cutoff : ℝ) : Prop :=
  (∀ d : ℝ, 0 < d →
    earlyMagnitude R d = 3 * (2 + d / R) * ((d / R) ^ 2 + 4) / d ^ 5 ∧
    lateKernel R d = (cutoff - d) * (3 * ((d / R) ^ 2 + 4) / (R * d ^ 5)) ∧
    0 < earlyMagnitude R d ∧
    (0 < lateKernel R d ↔ d < cutoff) ∧ (lateKernel R d = 0 ↔ d = cutoff) ∧
    (lateKernel R d < 0 ↔ cutoff < d)) ∧
  (∀ x y : ℝ, 0 < x → x < y →
    earlyMagnitude R y < earlyMagnitude R x ∧
    (y ≤ cutoff → lateKernel R y < lateKernel R x)) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b →
    endpointEnclosure (earlyMagnitude R) a b ∧ integralEnclosure (earlyMagnitude R) a b) ∧
  ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ cutoff →
    endpointEnclosure (lateKernel R) a b ∧ integralEnclosure (lateKernel R) a b

private theorem kernelLaw_at_twice_radius (R : ℝ) (hR : 0 < R) :
    kernelLaw R (2 * R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    have hfactor := late_factor R d hR hd
    have hpos : 0 < 3 * ((d / R) ^ 2 + 4) / (R * d ^ 5) := by positivity
    refine ⟨early_factor R d hR hd, hfactor, ?_, ?_, ?_, ?_⟩
    · unfold earlyMagnitude
      positivity
    · rw [hfactor, mul_pos_iff_of_pos_right hpos, sub_pos]
    · rw [hfactor, mul_eq_zero, or_iff_left hpos.ne', sub_eq_zero, eq_comm]
    · rw [hfactor, ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hpos, neg_pos, sub_neg]
  · intro x y hx hxy
    exact ⟨early_anti R x y hR hx hxy, late_anti R x y hR hx hxy⟩
  · intro a b ha hab
    have hanti (x y : ℝ) (hax : a ≤ x) (_ : y ≤ b) (hxy : x < y) :=
      early_anti R x y hR (ha.trans_le hax) hxy
    refine ⟨enclose _ a b hanti, enclose_integral _ a b ?_ ?_ hanti⟩
    · unfold earlyMagnitude
      fun_prop
    · have : 0 < b := ha.trans_le hab
      unfold earlyMagnitude
      positivity
  · intro a b ha hab hb
    have hanti (x y : ℝ) (hax : a ≤ x) (hyb : y ≤ b) (hxy : x < y) :=
      late_anti R x y hR (ha.trans_le hax) hxy (hyb.trans hb)
    refine ⟨enclose _ a b hanti, enclose_integral _ a b ?_ ?_ hanti⟩
    · unfold lateKernel
      fun_prop
    · have hpos : 0 < b := ha.trans_le hab
      rw [late_factor R b hR hpos]
      exact mul_nonneg (sub_nonneg.mpr hb) (by positivity)

/-- The finite-radius radial kernels have sharp weighted endpoint enclosures.
The incoming sign boundary is uniquely twice the observer radius. -/
theorem radial_ward_tide_enclosure (R cutoff : ℝ) (hR : 0 < R) :
    let boundary := 2 * R
    kernelLaw R cutoff ↔ cutoff = boundary := by
  change kernelLaw R cutoff ↔ cutoff = 2 * R
  have h := kernelLaw_at_twice_radius R hR
  constructor
  · intro hc
    have hp : 0 < 2 * R := by positivity
    have hz := ((h.1 (2 * R) hp).2.2.2.2.1).mpr rfl
    exact (((hc.1 (2 * R) hp).2.2.2.2.1).mp hz).symm
  · rintro rfl
    exact h

end RadialWardTide
