/- GID: D5/S3/Arith/CyclotomicFields/ReflectionNormRow
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionNormRow
   mirror-E: none(waiver:reflection-norm-calibration)
   anchors: []
   utility: none
   digest: The translated norm and divided trace connect a calibrated dual-number jet to the finite golden-target test. -/
import D5.S3.Arith.CyclotomicFields.ReflectionTwoResidues
import D5.S3.Arith.CyclotomicFields.ReflectionTraceRow
import D5.S3.Arith.CyclotomicFields.ReflectionTraceCalibration
import D5.S3.Arith.CyclotomicFields.ReflectionWildJet
import Mathlib.Algebra.Field.ZMod

namespace D5.S3.Arith.CyclotomicFields.ReflectionNormRow

variable {F ι : Type*} [Field F] [DecidableEq ι]

/-- Any calibrated nonzero common scale of the wild row gives the same
criterion for a golden target in its kernel. -/
private theorem scaled_wild_row_criterion (s : Finset ι) (gold wild normRow : ι → F)
    (scale : F) (hscale : scale ≠ 0) (hrow : ∀ i, normRow i = scale * wild i) :
    (∃ c : ι → F, (∑ i ∈ s, c i * gold i) = 1 ∧
        (∑ i ∈ s, c i * normRow i) = 0) ↔
    (∃ i ∈ s, wild i = 0 ∧ gold i ≠ 0) ∨
    (∃ i ∈ s, ∃ j ∈ s, gold i * wild j - gold j * wild i ≠ 0) := by
  rw [ReflectionTwoResidues.twoRowCriterion]
  have hzero (i : ι) : normRow i = 0 ↔ wild i = 0 := by
    rw [hrow i, mul_eq_zero]
    simp [hscale]
  have hminor (i j : ι) :
      gold i * normRow j - gold j * normRow i =
        scale * (gold i * wild j - gold j * wild i) := by
    rw [hrow i, hrow j]
    ring
  have hnonzero (i j : ι) :
      gold i * normRow j - gold j * normRow i ≠ 0 ↔
        gold i * wild j - gold j * wild i ≠ 0 := by
    rw [hminor, mul_ne_zero_iff]
    exact ⟨And.right, fun h => ⟨hscale, h⟩⟩
  simp only [hzero, hnonzero]

open ReflectionWildJet (jetUnit reflection_unit_readout)
open ReflectionTraceCalibration (dividedTrace)

private theorem cancel_divided_modulus (p : ℕ) (hp : p.Prime) (n t : ℤ)
    (h : ((p : ZMod (p^2)) * (n : ZMod (p^2))) = -((p : ZMod (p^2)) * (t : ZMod (p^2)))) :
    (n : ZMod p) = -(t : ZMod p) := by
  have hz : (((p : ℤ) * (n+t) : ℤ) : ZMod (p^2)) = 0 := by
    push_cast
    rw [mul_add,h,neg_add_cancel]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  obtain ⟨k,hk⟩ := hd
  push_cast at hk
  have hnz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (p : ℤ) * (n+t) = (p : ℤ) * ((p : ℤ)*k) := by
    rw [hk]
    ring
  have heq := mul_left_cancel₀ hnz he
  have h' : ((n+t : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k,heq⟩
  push_cast at h'
  exact eq_neg_of_add_eq_zero_left h'

variable {p : ℕ} [Fact p.Prime]

/-- A calibrated realized square-zero jet gives the normalized divided
trace and hence the divided translated norm row via the Newton inputs.
The arithmetic field attachment supplies the trace, norm and operator
identifications in these hypotheses. -/
theorem trace_jet_norm_row
    (hp3 : 3 ≤ p) (k n t : ℤ) (cal : ZMod p)
    (w : (DualNumber (ZMod p))ˣ) (J : Finset ι) (coef : ι → ℤ)
    (f : ι → (DualNumber (ZMod p))ˣ)
    (hf : ∀ j ∈ J, f j = w) (haug : (∑ j ∈ J, coef j) = -1)
    (hjet : (∏ j ∈ J, f j ^ coef j) =
      (jetUnit (TrivSqZeroExt.inr cal) (by simp))^k)
    (e s : ℕ → ZMod (p^2)) (hs1 : s 1 * s 1 = 0)
    (hs : ∀ j ≥ 2, s j = 0) (he1 : e 1 = s 1)
    (hn : ∀ i, 0 < i → i < p →
      (i : ZMod (p^2)) * e i =
        ∑ j ∈ Finset.range i, (-1 : ZMod (p^2))^j * e (i-1-j) * s (j+1))
    (hnorm : (∑ i ∈ Finset.Icc 1 p, e i) = 0)
    (hN : e p = (p : ZMod (p^2))*(n : ZMod (p^2)))
    (hT : s 1 = (p : ZMod (p^2))*(t : ZMod (p^2)))
    (hTrace : (t : ZMod p) = dividedTrace ((w : DualNumber (ZMod p))-1)) :
    (n : ZMod p) = cal * (k : ZMod p) := by
  have hm : TrivSqZeroExt.inl cal * (DualNumber.eps : DualNumber (ZMod p)) = TrivSqZeroExt.inr cal := by
    change TrivSqZeroExt.inl cal * TrivSqZeroExt.inr 1 = TrivSqZeroExt.inr cal
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  have hjet' : (∏ j ∈ J, f j ^ coef j) =
      (jetUnit (TrivSqZeroExt.inl cal * (DualNumber.eps : DualNumber (ZMod p)))
        (by rw [hm]; exact TrivSqZeroExt.inr_mul_inr _ _ _))^k := by
    simpa only [hm] using hjet
  have hw := reflection_unit_readout (DualNumber.eps : DualNumber (ZMod p))
    (TrivSqZeroExt.inl cal) (by simp) k J coef w f hf haug hjet'
  rw [hw] at hTrace
  simp only [dividedTrace, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_intCast, TrivSqZeroExt.fst_neg,
    TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, DualNumber.fst_eps, DualNumber.snd_eps, Int.cast_neg,
    mul_zero, zero_mul, mul_one, add_zero, zero_add] at hTrace
  have h := ReflectionTraceRow.translated_norm_eq_neg_trace p Fact.out hp3 e s
    hs1 hs he1 hn hnorm
  rw [hN,hT] at h
  rw [cancel_divided_modulus p Fact.out n t h, hTrace]
  ring

/-- The measured local data of one reflection unit, with all quotient,
trace and norm observations tied to a common calibration. -/
structure TraceJetCertificate (ρ : Type*) (k n : ℤ) (cal : ZMod p) where
  t : ℤ
  w : (DualNumber (ZMod p))ˣ
  rotations : Finset ρ
  coef : ρ → ℤ
  f : ρ → (DualNumber (ZMod p))ˣ
  rotation_eq : ∀ j ∈ rotations, f j = w
  augmentation : (∑ j ∈ rotations, coef j) = -1
  powered_jet : (∏ j ∈ rotations, f j ^ coef j) =
    (jetUnit (TrivSqZeroExt.inr cal) (by simp))^k
  e : ℕ → ZMod (p^2)
  s : ℕ → ZMod (p^2)
  square_zero : s 1 * s 1 = 0
  higher_zero : ∀ j ≥ 2, s j = 0
  first : e 1 = s 1
  newton : ∀ i, 0 < i → i < p →
    (i : ZMod (p^2)) * e i =
      ∑ j ∈ Finset.range i, (-1 : ZMod (p^2))^j * e (i-1-j) * s (j+1)
  norm_one : (∑ i ∈ Finset.Icc 1 p, e i) = 0
  norm_read : e p = (p : ZMod (p^2))*(n : ZMod (p^2))
  trace_read : s 1 = (p : ZMod (p^2))*(t : ZMod (p^2))
  quotient_trace : (t : ZMod p) = dividedTrace ((w : DualNumber (ZMod p))-1)

/-- One common realized-jet calibration supplies the exact finite
criterion for the divided norm row on all the selected units. -/
theorem trace_calibrated_row_criterion {ρ : Type*} [DecidableEq ρ]
    (hp3 : 3 ≤ p) (s : Finset ι) (gold : ι → ZMod p)
    (k n : ι → ℤ) (cal : ZMod p) (hcal : cal ≠ 0)
    (cert : ∀ i, TraceJetCertificate ρ (k i) (n i) cal) :
    (∃ c : ι → ZMod p, (∑ i ∈ s, c i * gold i) = 1 ∧
        (∑ i ∈ s, c i * (n i : ZMod p)) = 0) ↔
    (∃ i ∈ s, (k i : ZMod p) = 0 ∧ gold i ≠ 0) ∨
      (∃ i ∈ s, ∃ j ∈ s, gold i*(k j : ZMod p)-gold j*(k i : ZMod p) ≠ 0) := by
  apply scaled_wild_row_criterion s gold (fun i => (k i : ZMod p))
    (fun i => (n i : ZMod p)) cal hcal
  intro i
  let C := cert i
  exact trace_jet_norm_row hp3 (k i) (n i) C.t cal C.w C.rotations C.coef C.f
    C.rotation_eq C.augmentation C.powered_jet C.e C.s C.square_zero C.higher_zero
    C.first C.newton C.norm_one C.norm_read C.trace_read C.quotient_trace

end D5.S3.Arith.CyclotomicFields.ReflectionNormRow
