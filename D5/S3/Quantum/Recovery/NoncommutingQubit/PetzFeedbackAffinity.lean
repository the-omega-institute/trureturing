/- GID: D5/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/NoncommutingQubit/PetzFeedbackAffinity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Affine qubit affinity, feedback gaps, and a two-sign Fisher bound. -/

import D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
import D5.S3.TotalVariation.Bhattacharyya
import D5.S3.Quantum.CommutingMidpoint
import D5.S3.Quantum.ProcessReconstruction.LiuWildProductProbes

/-!
# Feedback affinity for affine qubits

The conditional affinity factors over the extensions of a common finite feedback policy.
The affine qubit bound follows from the disk constraint on each positive effect.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators ComplexOrder Matrix

namespace D5.S3.Quantum.Recovery.PetzFeedbackAffinity

open D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
open D5.S3.TotalVariation.Bhattacharyya
  (bhattacharyya total_variation_sq_le_one_sub_bhattacharyya_sq)
open D5.S3.TotalVariation.Metric (total_variation_nonneg)
open UnitaryReconstruction.LiuWildProductProbes (FinitePOVM bornMass sum_bornMass)
open UnitaryReconstruction.LiuWildProductProbes.Adaptive
  (one_sub_totalVariation_eq_sum_min)

section Feedback

universe u v w

variable {M : Type u} {O : M → Type v} [∀ m, Fintype (O m)]
variable (P : FeedbackPolicy.{u, v, w} M O) (law : (m : M) → ℝ → O m → ℝ)

/-- At each parameter with nonnegative normalized outcome laws, the prefix
law is itself nonnegative and normalized, including at support zeros. -/
theorem prefixMass_probability {t : ℝ}
    (ht : ∀ m, (∀ x, 0 ≤ law m t x) ∧ ∑ x, law m t x = 1) (n : ℕ) :
    (∀ h, 0 ≤ prefixMass P law n t h) ∧ ∑ h, prefixMass P law n t h = 1 := by
  induction n with
  | zero =>
      refine ⟨fun _ => zero_le_one, ?_⟩
      rw [← Equiv.sum_comp P.empty.symm (prefixMass P law 0 t)]
      simp only [prefixMass, Fintype.sum_unique]
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro next
        obtain ⟨⟨h, x⟩, rfl⟩ := (P.extend n).surjective next
        rw [prefixMass_extend]
        exact mul_nonneg (ih.1 h) ((ht (P.choose n h)).1 x)
      · let : ∀ h : P.History n, Fintype (O (P.choose n h)) := fun _ => inferInstance
        rw [← Equiv.sum_comp (P.extend n) (prefixMass P law (n + 1) t), Fintype.sum_sigma]
        calc
          _ = ∑ h, prefixMass P law n t h := by
            apply Finset.sum_congr rfl
            intro h _
            simp only [prefixMass_extend, ← Finset.mul_sum, (ht (P.choose n h)).2, mul_one]
          _ = 1 := ih.2

/-- Conditional Bhattacharyya factorization over the common policy's prefixes.
The identity only needs nonnegativity of the stage masses at the two parameters. -/
theorem prefix_bhattacharyya_succ {p q : ℝ}
    (hp : ∀ m x, 0 ≤ law m p x) (hq : ∀ m x, 0 ≤ law m q x) (n : ℕ) :
    bhattacharyya (prefixMass P law (n + 1) p) (prefixMass P law (n + 1) q) =
      ∑ h, Real.sqrt (prefixMass P law n p h * prefixMass P law n q h) *
        bhattacharyya (law (P.choose n h) p) (law (P.choose n h) q) := by
  change (∑ next, Real.sqrt
    (prefixMass P law (n + 1) p next * prefixMass P law (n + 1) q next)) = _
  let : ∀ h : P.History n, Fintype (O (P.choose n h)) := fun _ => inferInstance
  rw [← Equiv.sum_comp (P.extend n)
    (fun next => Real.sqrt (prefixMass P law (n + 1) p next * prefixMass P law (n + 1) q next)),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [bhattacharyya, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [prefixMass_extend]
  rw [mul_mul_mul_comm, Real.sqrt_mul' _ (mul_nonneg (hp (P.choose n h) x) (hq _ x))]

/-- A uniform one-copy affinity lower bound multiplies along the feedback
transcript, even when the chosen POVM changes with the prefix. -/
theorem pow_le_prefix_bhattacharyya {p q f : ℝ}
    (hp : ∀ m x, 0 ≤ law m p x) (hq : ∀ m x, 0 ≤ law m q x)
    (hf : 0 ≤ f) (hone : ∀ m, f ≤ bhattacharyya (law m p) (law m q)) (n : ℕ) :
    f ^ n ≤ bhattacharyya (prefixMass P law n p) (prefixMass P law n q) := by
  induction n with
  | zero =>
      rw [pow_zero, bhattacharyya, ← Equiv.sum_comp P.empty.symm
        (fun h => Real.sqrt (prefixMass P law 0 p h * prefixMass P law 0 q h))]
      simp only [prefixMass, one_mul, Real.sqrt_one, Fintype.sum_unique, le_refl]
  | succ n ih =>
      rw [pow_succ, prefix_bhattacharyya_succ P law hp hq]
      calc
        f ^ n * f ≤ bhattacharyya (prefixMass P law n p) (prefixMass P law n q) * f :=
          mul_le_mul_of_nonneg_right ih hf
        _ = ∑ h, Real.sqrt (prefixMass P law n p h * prefixMass P law n q h) * f := by
          rw [bhattacharyya, Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hone (P.choose n h)) (Real.sqrt_nonneg _)

theorem prefixOverlap_ge_of_affinity {θ₁ θ₂ f : ℝ}
    (hp : ∀ m, (∀ x, 0 ≤ law m θ₁ x) ∧ ∑ x, law m θ₁ x = 1)
    (hq : ∀ m, (∀ x, 0 ≤ law m θ₂ x) ∧ ∑ x, law m θ₂ x = 1)
    (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ m, f ≤ bhattacharyya (law m θ₁) (law m θ₂)) (n : ℕ) :
    1 - Real.sqrt (1 - f ^ (2 * n)) ≤ prefixOverlap P law n θ₁ θ₂ := by
  have hp' := prefixMass_probability P law hp n
  have hq' := prefixMass_probability P law hq n
  have hpow := pow_le_prefix_bhattacharyya P law (fun m => (hp m).1)
    (fun m => (hq m).1) hf.1 hone n
  have hsq : f ^ (2 * n) ≤
      bhattacharyya (prefixMass P law n θ₁) (prefixMass P law n θ₂) ^ 2 := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hf.1 _) hpow 2
  have htv := (total_variation_sq_le_one_sub_bhattacharyya_sq _ _ hp' hq').trans
    (sub_le_sub_left hsq 1)
  have hrad : 0 ≤ 1 - f ^ (2 * n) := sub_nonneg.mpr (by
    simpa only [one_pow] using pow_le_pow_left₀ hf.1 hf.2 (2 * n))
  have hdist := (Real.le_sqrt
    (total_variation_nonneg (prefixMass P law n θ₁) (prefixMass P law n θ₂)) hrad).2 htv
  unfold prefixOverlap
  rw [← one_sub_totalVariation_eq_sum_min _ _ hp'.2 hq'.2]
  exact sub_le_sub_left hdist 1

theorem worstSignFisher_le_of_affinity {θ Q C f : ℝ}
    (plus : RegularAt law θ) (minus : RegularAt law (-θ))
    (bounds : OneCopyBounds law θ (-θ) Q C) (hgap : C ≤ Q)
    (hf : f ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ m, f ≤ bhattacharyya (law m θ) (law m (-θ))) (n : ℕ) :
    min (transcriptFisher P law n θ) (transcriptFisher P law n (-θ)) ≤
      (n : ℝ) * Q - (Q - C) * ∑ i ∈ Finset.range n, (1 - Real.sqrt (1 - f ^ (2 * i))) := by
  have hp (m : M) : (∀ x, 0 ≤ law m θ x) ∧ ∑ x, law m θ x = 1 :=
    ⟨fun x => (plus.nonnegative m x).self_of_nhds, (plus.sum_one m).eq_of_nhds⟩
  have hq (m : M) : (∀ x, 0 ≤ law m (-θ) x) ∧ ∑ x, law m (-θ) x = 1 :=
    ⟨fun x => (minus.nonnegative m x).self_of_nhds, (minus.sum_one m).eq_of_nhds⟩
  calc
    min (transcriptFisher P law n θ) (transcriptFisher P law n (-θ)) ≤
        (transcriptFisher P law n θ + transcriptFisher P law n (-θ)) / 2 := by
      linarith only [min_le_left (transcriptFisher P law n θ)
          (transcriptFisher P law n (-θ)),
        min_le_right (transcriptFisher P law n θ)
          (transcriptFisher P law n (-θ))]
    _ ≤ (n : ℝ) * Q - (Q - C) *
        ∑ i ∈ Finset.range n, prefixOverlap P law i θ (-θ) :=
      averageTranscriptFisher_le P law plus minus bounds n
    _ ≤ (n : ℝ) * Q - (Q - C) *
        ∑ i ∈ Finset.range n, (1 - Real.sqrt (1 - f ^ (2 * i))) := by
      apply sub_le_sub_left _ _
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hgap)
      exact Finset.sum_le_sum (fun i _ =>
        prefixOverlap_ge_of_affinity P law hp hq hf hone i)

end Feedback

/-- The disk bound gives an affine lower support for the geometric mean. -/
theorem affine_le_sqrt_of_disk {s b x z : ℝ}
    (hstate : s ^ 2 + b ^ 2 ≤ 1) (hb : b ^ 2 < 1) (heffect : x ^ 2 + z ^ 2 ≤ 1) :
    Real.sqrt (1 - b ^ 2) + s * x / Real.sqrt (1 - b ^ 2) ≤
      Real.sqrt ((1 + s * x) ^ 2 - b ^ 2 * z ^ 2) := by
  let r := Real.sqrt (1 - b ^ 2)
  change r + s * x / r ≤ _
  by_cases hsign : 0 ≤ r + s * x / r
  · have hbpos := sub_pos.mpr hb
    have hr : 0 < r := Real.sqrt_pos.2 hbpos
    have hrr : r ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hbpos.le
    have hcross : r * (s * x / r) = s * x := mul_div_cancel₀ _ hr.ne'
    have hquot : (s * x / r) ^ 2 = (s ^ 2 / (1 - b ^ 2)) * x ^ 2 := by
      rw [div_pow, hrr]
      ring
    have hcoeff : s ^ 2 = (1 - b ^ 2) * (s ^ 2 / (1 - b ^ 2)) :=
      (mul_div_cancel₀ _ hbpos.ne').symm
    have hcertificate :
        (1 + s * x) ^ 2 - b ^ 2 * z ^ 2 - (r + s * x / r) ^ 2 =
          b ^ 2 * (1 - x ^ 2 - z ^ 2) + b ^ 2 * (1 - s ^ 2 / (1 - b ^ 2)) * x ^ 2 := by
      calc
        _ = (1 + s * x) ^ 2 - b ^ 2 * z ^ 2 -
            (r ^ 2 + 2 * (r * (s * x / r)) + (s * x / r) ^ 2) := by ring
        _ = _ := by
          rw [hrr, hcross, hquot]
          linear_combination x ^ 2 * hcoeff
    have hdiv : s ^ 2 / (1 - b ^ 2) ≤ 1 := (div_le_iff₀ hbpos).2 (by linarith)
    have hsq : (r + s * x / r) ^ 2 ≤ (1 + s * x) ^ 2 - b ^ 2 * z ^ 2 := by
      apply sub_nonneg.mp
      rw [hcertificate]
      exact add_nonneg
        (mul_nonneg (sq_nonneg b) (by linarith only [heffect]))
        (mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hdiv)) (sq_nonneg x))
    exact (Real.le_sqrt hsign ((sq_nonneg _).trans hsq)).2 hsq
  · exact (le_of_not_ge hsign).trans (Real.sqrt_nonneg _)

/-- The pointwise lower bound on the gap above the affine support.
The state condition allows the boundary `s ^ 2 + b ^ 2 = 1` when `b ^ 2 < 1`. -/
theorem affine_sqrt_gap_ge_of_disk {s b x z : ℝ}
    (hstate : s ^ 2 + b ^ 2 ≤ 1) (hb : b ^ 2 < 1) (heffect : x ^ 2 + z ^ 2 ≤ 1) :
    let r := Real.sqrt (1 - b ^ 2)
    b ^ 2 / 4 * ((1 - x ^ 2 - z ^ 2) + (1 - s ^ 2 / r ^ 2) * x ^ 2) ≤
      Real.sqrt ((1 + s * x) ^ 2 - b ^ 2 * z ^ 2) - (r + s * x / r) := by
  let r := Real.sqrt (1 - b ^ 2)
  let H := Real.sqrt ((1 + s * x) ^ 2 - b ^ 2 * z ^ 2)
  let A := r + s * x / r
  let d := (1 - x ^ 2 - z ^ 2) + (1 - s ^ 2 / r ^ 2) * x ^ 2
  change b ^ 2 / 4 * d ≤ H - A
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hb)
  have hrr : r ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (sub_pos.mpr hb).le
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
  have hratio : s ^ 2 / r ^ 2 ≤ 1 := (div_le_iff₀ hr2).2 (by
    rw [one_mul, hrr]
    linarith only [hstate])
  have hd : 0 ≤ d :=
    add_nonneg (by linarith only [heffect])
      (mul_nonneg (sub_nonneg.mpr hratio) (sq_nonneg x))
  have hcross : r * (s * x / r) = s * x := mul_div_cancel₀ _ hr.ne'
  have hquot : (s * x / r) ^ 2 = (s ^ 2 / r ^ 2) * x ^ 2 := by
    rw [div_pow]
    ring
  have hcoeff : s ^ 2 = r ^ 2 * (s ^ 2 / r ^ 2) :=
    (mul_div_cancel₀ _ hr2.ne').symm
  have hcertificate : (1 + s * x) ^ 2 - b ^ 2 * z ^ 2 - A ^ 2 = b ^ 2 * d := by
    calc
      _ = (1 + s * x) ^ 2 - b ^ 2 * z ^ 2 -
          (r ^ 2 + 2 * (r * (s * x / r)) + (s * x / r) ^ 2) := by
        dsimp only [A]
        ring
      _ = _ := by
        rw [hrr] at hcoeff
        dsimp only [d]
        rw [hcross, hquot, hrr]
        linear_combination x ^ 2 * hcoeff
  have hrad : 0 ≤ (1 + s * x) ^ 2 - b ^ 2 * z ^ 2 :=
    (sq_nonneg A).trans (sub_nonneg.mp (by
      rw [hcertificate]
      exact mul_nonneg (sq_nonneg b) hd))
  have hHsq : H ^ 2 = (1 + s * x) ^ 2 - b ^ 2 * z ^ 2 := Real.sq_sqrt hrad
  have hs : |s| ≤ 1 := (sq_le_sq₀ (abs_nonneg s) zero_le_one).mp (by
    rw [sq_abs, one_pow]
    linarith only [hstate, sq_nonneg b])
  have hx : |x| ≤ 1 := (sq_le_sq₀ (abs_nonneg x) zero_le_one).mp (by
    rw [sq_abs, one_pow]
    linarith only [heffect, sq_nonneg z])
  have hsx : |s * x| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hs hx (abs_nonneg x) zero_le_one
  have hbase0 : 0 ≤ 1 + s * x := by linarith only [(abs_le.mp hsx).1]
  have hbase2 : 1 + s * x ≤ 2 := by linarith only [(abs_le.mp hsx).2]
  have hHbase : H ≤ 1 + s * x := calc
    H ≤ Real.sqrt ((1 + s * x) ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_self _ (mul_nonneg (sq_nonneg b) (sq_nonneg z)))
    _ = 1 + s * x := Real.sqrt_sq hbase0
  have hAH : A ≤ H := affine_le_sqrt_of_disk hstate hb heffect
  have hH2 : H ≤ 2 := hHbase.trans hbase2
  have hA2 : A ≤ 2 := hAH.trans hH2
  have hsum : H + A ≤ 4 := by linarith only [hH2, hA2]
  calc
    _ = ((H - A) * (H + A)) / 4 := by
      rw [show (H - A) * (H + A) = H ^ 2 - A ^ 2 by ring, hHsq, hcertificate]
      ring
    _ ≤ H - A := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hAH))

private theorem sum_affine_support {ι : Type*} [Fintype ι] (w x : ι → ℝ) (s r : ℝ)
    (hw : ∑ i, w i = 1) (hx : ∑ i, w i * x i = 0) :
    (∑ i, w i * (r + s * x i / r)) = r := by
  have hlinear : (∑ i, w i * (s * x i / r)) = (s / r) * ∑ i, w i * x i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, hlinear, hx,
    mul_zero, one_mul, add_zero]

/-- The weighted coefficient bound allows zero weights and the pure opposite-state
boundary `b ^ 2 = 1`. -/
theorem weighted_affinity_ge {ι : Type*} [Fintype ι] (w x z : ι → ℝ) {s b : ℝ}
    (hstate : s ^ 2 + b ^ 2 ≤ 1) (hw0 : ∀ i, 0 ≤ w i)
    (hdisk : ∀ i, x i ^ 2 + z i ^ 2 ≤ 1)
    (hw : ∑ i, w i = 1) (hx : ∑ i, w i * x i = 0) :
    Real.sqrt (1 - b ^ 2) ≤
      ∑ i, w i * Real.sqrt ((1 + s * x i) ^ 2 - b ^ 2 * z i ^ 2) := by
  have hb : b ^ 2 ≤ 1 := by linarith only [hstate, sq_nonneg s]
  rcases hb.eq_or_lt with hb | hb
  · rw [hb, sub_self, Real.sqrt_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (Real.sqrt_nonneg _)
  · let r := Real.sqrt (1 - b ^ 2)
    change r ≤ _
    calc
      r = ∑ i, w i * (r + s * x i / r) := by
        exact (sum_affine_support w x s r hw hx).symm
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (affine_le_sqrt_of_disk hstate hb (hdisk i)) (hw0 i)

section Qubit

open Matrix
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix blochMatrix_trace norm_bloch_le_trace_of_posSemidef)
open D5.S3.Quantum.CommutingMidpoint (bloch_physical)

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- The matrix of `(I + s X + b Z) / 2`. -/
def affineQubitState (s b : ℝ) : Qubit :=
  blochMatrix 1 (WithLp.toLp 2 ![s, 0, b])

theorem affineQubitState_physical {s b : ℝ} (h : s ^ 2 + b ^ 2 ≤ 1) :
    (affineQubitState s b).PosSemidef ∧ (affineQubitState s b).trace = 1 := by
  constructor
  · unfold affineQubitState
    apply bloch_physical
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    have hnorm :
        ‖(WithLp.toLp 2 ![s, 0, b] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = s ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three]
    rw [hnorm]
    simpa using h
  · simp only [affineQubitState, blochMatrix_trace, Complex.ofReal_one]

theorem bornMass_probability {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι)
    {s b : ℝ} (h : s ^ 2 + b ^ 2 ≤ 1) :
    (∀ i, 0 ≤ bornMass E (affineQubitState s b) i) ∧
      ∑ i, bornMass E (affineQubitState s b) i = 1 := by
  have hρ := affineQubitState_physical h
  refine ⟨fun i => RHLinalg.trace_mul_nonneg_of_posSemidef (E.positive i) hρ.1, ?_⟩
  rw [sum_bornMass, hρ.2, Complex.one_re]

def effectWeight (A : Qubit) : ℝ := A.trace.re / 2
private def xNumerator (A : Qubit) : ℝ := (A 0 1).re
private def zNumerator (A : Qubit) : ℝ := ((A 0 0).re - (A 1 1).re) / 2
def effectX (A : Qubit) : ℝ := xNumerator A / effectWeight A
def effectZ (A : Qubit) : ℝ := zNumerator A / effectWeight A

theorem effectWeight_nonneg {A : Qubit} (h : A.PosSemidef) :
    0 ≤ effectWeight A :=
  div_nonneg (Complex.nonneg_iff.mp h.trace_nonneg).1 (by norm_num)

private theorem numerator_disk {A : Qubit} (h : A.PosSemidef) :
    xNumerator A ^ 2 + zNumerator A ^ 2 ≤ effectWeight A ^ 2 := by
  have hn := (sq_le_sq₀ (norm_nonneg (bloch A))
    (Complex.nonneg_iff.mp h.trace_nonneg).1).mpr (norm_bloch_le_trace_of_posSemidef A h)
  rw [EuclideanSpace.real_norm_sq_eq] at hn
  simp [bloch, Fin.sum_univ_three] at hn
  unfold xNumerator zNumerator effectWeight
  nlinarith only [hn, sq_nonneg ((A 0 1).im)]

theorem effect_disk {A : Qubit} (h : A.PosSemidef) :
    effectX A ^ 2 + effectZ A ^ 2 ≤ 1 := by
  by_cases hw : effectWeight A = 0
  · simp [effectX, effectZ, hw]
  · unfold effectX effectZ
    rw [div_pow, div_pow, ← add_div]
    exact (div_le_iff₀ (sq_pos_of_ne_zero hw)).mpr (by simpa using numerator_disk h)

private theorem weighted_coordinates {A : Qubit} (h : A.PosSemidef) :
    effectWeight A * effectX A = xNumerator A ∧
    effectWeight A * effectZ A = zNumerator A := by
  by_cases hw : effectWeight A = 0
  · have hd := numerator_disk h
    rw [hw, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hd
    have hx : xNumerator A = 0 := by
      by_contra hn
      linarith only [hd, sq_pos_of_ne_zero hn, sq_nonneg (zNumerator A)]
    have hz : zNumerator A = 0 := by
      by_contra hn
      linarith only [hd, sq_pos_of_ne_zero hn, sq_nonneg (xNumerator A)]
    simp [hw, hx, hz]
  · exact ⟨mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw⟩

private theorem trace_mul_affineQubitState {A : Qubit} (h : A.PosSemidef) (s b : ℝ) :
    (A * affineQubitState s b).trace.re =
      effectWeight A + s * xNumerator A + b * zNumerator A := by
  have h10 : (A 1 0).re = (A 0 1).re := by
    have he := congrArg Complex.re (h.isHermitian.apply 1 0)
    simpa using he.symm
  simp [affineQubitState, blochMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    effectWeight, xNumerator, zNumerator, Complex.mul_re, h10]
  ring

theorem bornMass_coordinates {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι)
    (s b : ℝ) (i : ι) :
    bornMass E (affineQubitState s b) i =
      effectWeight (E.effect i) * (1 + s * effectX (E.effect i) + b * effectZ (E.effect i)) := by
  obtain ⟨hx, hz⟩ := weighted_coordinates (E.positive i)
  rw [bornMass, trace_mul_affineQubitState (E.positive i), ← hx, ← hz]
  ring

theorem sum_effectWeight {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι) :
    ∑ i, effectWeight (E.effect i) = 1 := by
  have h := congrArg (fun A : Qubit => A.trace.re / 2) E.complete
  change (∑ i, E.effect i).trace.re / 2 = (1 : Qubit).trace.re / 2 at h
  rw [Matrix.trace_sum, Complex.re_sum] at h
  have hone : (1 : Qubit).trace.re / 2 = 1 := by
    norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.one_apply]
  simpa only [effectWeight, Finset.sum_div, hone] using h

theorem sum_weighted_effectX {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι) :
    ∑ i, effectWeight (E.effect i) * effectX (E.effect i) = 0 := by
  have h := congrArg (fun A : Qubit => (A 0 1).re) E.complete
  change ((∑ i, E.effect i) 0 1).re = ((1 : Qubit) 0 1).re at h
  rw [Matrix.sum_apply, Complex.re_sum] at h
  have hone : ((1 : Qubit) 0 1).re = 0 := by norm_num [Matrix.one_apply]
  rw [hone] at h
  calc
    _ = ∑ i, xNumerator (E.effect i) :=
      Finset.sum_congr rfl (fun i _ => (weighted_coordinates (E.positive i)).1)
    _ = 0 := h

/-- The geometric-mean contribution of a single POVM outcome at opposite biases. -/
theorem bornMass_geometric_mean {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι)
    (s b : ℝ) (i : ι) :
    Real.sqrt (bornMass E (affineQubitState s b) i * bornMass E (affineQubitState s (-b)) i) =
      effectWeight (E.effect i) * Real.sqrt
        ((1 + s * effectX (E.effect i)) ^ 2 - b ^ 2 * effectZ (E.effect i) ^ 2) := by
  rw [bornMass_coordinates E s b i, bornMass_coordinates E s (-b) i]
  let w := effectWeight (E.effect i)
  let x := effectX (E.effect i)
  let z := effectZ (E.effect i)
  change Real.sqrt ((w * (1 + s * x + b * z)) * (w * (1 + s * x + (-b) * z))) = _
  rw [show (w * (1 + s * x + b * z)) * (w * (1 + s * x + (-b) * z)) =
      w ^ 2 * ((1 + s * x) ^ 2 - b ^ 2 * z ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq (effectWeight_nonneg (E.positive i))]

theorem bornMass_geometric_mean_ge {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι)
    {s b : ℝ} (h : s ^ 2 + b ^ 2 ≤ 1) (hb : b ^ 2 < 1) (i : ι) :
    effectWeight (E.effect i) *
        (Real.sqrt (1 - b ^ 2) + s * effectX (E.effect i) / Real.sqrt (1 - b ^ 2)) ≤
      Real.sqrt (bornMass E (affineQubitState s b) i * bornMass E (affineQubitState s (-b)) i) := by
  rw [bornMass_geometric_mean]
  exact mul_le_mul_of_nonneg_left (affine_le_sqrt_of_disk h hb (effect_disk (E.positive i)))
    (effectWeight_nonneg (E.positive i))

/-- Every finite POVM on the physical affine qubit pair has the same uniform
lower bound on one-copy affinity. -/
theorem born_bhattacharyya_ge {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι)
    {s b : ℝ} (h : s ^ 2 + b ^ 2 ≤ 1) :
    Real.sqrt (1 - b ^ 2) ≤
      bhattacharyya (bornMass E (affineQubitState s b)) (bornMass E (affineQubitState s (-b))) := by
  have hb : b ^ 2 ≤ 1 := by linarith only [h, sq_nonneg s]
  rcases hb.eq_or_lt with hb | hb
  · unfold bhattacharyya
    simp_rw [bornMass_geometric_mean]
    exact weighted_affinity_ge (fun i => effectWeight (E.effect i))
      (fun i => effectX (E.effect i)) (fun i => effectZ (E.effect i)) h
      (fun i => effectWeight_nonneg (E.positive i)) (fun i => effect_disk (E.positive i))
      (sum_effectWeight E) (sum_weighted_effectX E)
  · let r := Real.sqrt (1 - b ^ 2)
    calc
      r = ∑ i, effectWeight (E.effect i) * (r + s * effectX (E.effect i) / r) :=
        (sum_affine_support _ _ s r (sum_effectWeight E) (sum_weighted_effectX E)).symm
      _ ≤ _ := Finset.sum_le_sum fun i _ => bornMass_geometric_mean_ge E h hb i

/-- The weighted disk and transverse-coordinate terms of a finite qubit POVM. -/
def povmAffinityDefect {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι) (s b : ℝ) : ℝ :=
  ∑ i, effectWeight (E.effect i) *
    ((1 - effectX (E.effect i) ^ 2 - effectZ (E.effect i) ^ 2) +
      (1 - s ^ 2 / (Real.sqrt (1 - b ^ 2)) ^ 2) * effectX (E.effect i) ^ 2)

/-- The Born affinity gap controls the weighted POVM defect, including zero-weight
outcomes. -/
theorem born_bhattacharyya_gap_ge {ι : Type*} [Fintype ι] (E : FinitePOVM (Fin 2) ι)
    {s b : ℝ} (hstate : s ^ 2 + b ^ 2 ≤ 1) (hb : b ^ 2 < 1) :
    b ^ 2 / 4 * povmAffinityDefect E s b ≤
      bhattacharyya (bornMass E (affineQubitState s b)) (bornMass E (affineQubitState s (-b))) -
        Real.sqrt (1 - b ^ 2) := by
  let r := Real.sqrt (1 - b ^ 2)
  let w (i : ι) := effectWeight (E.effect i)
  let x (i : ι) := effectX (E.effect i)
  let z (i : ι) := effectZ (E.effect i)
  have hsum : (∑ i, w i * (r + s * x i / r)) = r :=
    sum_affine_support w x s r (sum_effectWeight E) (sum_weighted_effectX E)
  have hgap :
      b ^ 2 / 4 * povmAffinityDefect E s b ≤
        (∑ i, w i * Real.sqrt ((1 + s * x i) ^ 2 - b ^ 2 * z i ^ 2)) -
          (∑ i, w i * (r + s * x i / r)) := by
    unfold povmAffinityDefect
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub (w i), mul_left_comm (b ^ 2 / 4)]
    exact mul_le_mul_of_nonneg_left
      (affine_sqrt_gap_ge_of_disk hstate hb (effect_disk (E.positive i)))
      (effectWeight_nonneg (E.positive i))
  rw [bhattacharyya]
  simp_rw [bornMass_geometric_mean]
  rw [hsum] at hgap
  exact hgap

/-- The computational basis projectors measure Pauli Z. -/
def zPOVM : FinitePOVM (Fin 2) (Fin 2) where
  effect i := Matrix.single i i 1
  positive i := by
    rw [← Matrix.diagonal_single]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro j
    by_cases h : j = i <;> simp [h]
  complete := Matrix.sum_single_one

theorem zPOVM_bhattacharyya (s b : ℝ) :
    bhattacharyya (bornMass zPOVM (affineQubitState s b))
      (bornMass zPOVM (affineQubitState s (-b))) = Real.sqrt (1 - b ^ 2) := by
  have hzero (t : ℝ) : bornMass zPOVM (affineQubitState s t) 0 = (1 + t) / 2 := by
    rw [bornMass, trace_mul_affineQubitState (zPOVM.positive 0)]
    norm_num [zPOVM, effectWeight, xNumerator, zNumerator, Matrix.single_apply, Matrix.trace,
      Fin.sum_univ_two]
    ring
  have hone (t : ℝ) : bornMass zPOVM (affineQubitState s t) 1 = (1 - t) / 2 := by
    rw [bornMass, trace_mul_affineQubitState (zPOVM.positive 1)]
    norm_num [zPOVM, effectWeight, xNumerator, zNumerator, Matrix.single_apply, Matrix.trace,
      Fin.sum_univ_two]
    ring
  rw [bhattacharyya, Fin.sum_univ_two, hzero b, hzero (-b), hone b, hone (-b)]
  rw [show (1 - b) / 2 * ((1 - (-b)) / 2) = (1 + b) / 2 * ((1 + (-b)) / 2) by ring,
    show (1 + b) / 2 * ((1 + (-b)) / 2) = (1 / 2 : ℝ) ^ 2 * (1 - b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (1 / 2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- In the strict state interior with distinct biases, the minimum affinity
is attained exactly at the two disk poles on positive-weight outcomes. -/
theorem born_bhattacharyya_eq_iff_z_coordinates {ι : Type*} [Fintype ι]
    (E : FinitePOVM (Fin 2) ι) {s b : ℝ} (hstate : s ^ 2 + b ^ 2 < 1) (hb : b ≠ 0) :
    bhattacharyya (bornMass E (affineQubitState s b)) (bornMass E (affineQubitState s (-b))) =
        Real.sqrt (1 - b ^ 2) ↔
      ∀ i, 0 < effectWeight (E.effect i) →
        effectX (E.effect i) = 0 ∧ effectZ (E.effect i) ^ 2 = 1 := by
  constructor
  · intro heq i hi
    let w (j : ι) := effectWeight (E.effect j)
    let x (j : ι) := effectX (E.effect j)
    let z (j : ι) := effectZ (E.effect j)
    let r := Real.sqrt (1 - b ^ 2)
    let c := 1 - s ^ 2 / r ^ 2
    let d (j : ι) := (1 - x j ^ 2 - z j ^ 2) + c * x j ^ 2
    have hb' : b ^ 2 < 1 := by linarith only [hstate, sq_nonneg s]
    have hrr : r ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (sub_pos.mpr hb').le
    have hr2 : 0 < r ^ 2 := by
      rw [hrr]
      exact sub_pos.mpr hb'
    have hc : 0 < c := sub_pos.mpr ((div_lt_iff₀ hr2).2 (by
      rw [one_mul, hrr]
      linarith only [hstate]))
    have hdisk (j : ι) : 0 ≤ 1 - x j ^ 2 - z j ^ 2 := by
      linarith only [show x j ^ 2 + z j ^ 2 ≤ 1 from effect_disk (E.positive j)]
    have hnonneg (j : ι) : 0 ≤ w j * d j :=
      mul_nonneg (effectWeight_nonneg (E.positive j))
        (add_nonneg (hdisk j) (mul_nonneg hc.le (sq_nonneg (x j))))
    have hgap := born_bhattacharyya_gap_ge E hstate.le hb'
    rw [heq, sub_self] at hgap
    change b ^ 2 / 4 * (∑ j, w j * d j) ≤ 0 at hgap
    have hcoeff : 0 < b ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hb) (by norm_num)
    have hsum_nonpos : (∑ j, w j * d j) ≤ 0 :=
      (mul_le_mul_iff_right₀ hcoeff).mp (by simpa only [mul_zero] using hgap)
    have hsum : (∑ j, w j * d j) = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg fun j _ => hnonneg j)
    have hzero : w i * d i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum i (Finset.mem_univ i)
    have hdi : d i = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hi)
    change (1 - x i ^ 2 - z i ^ 2) + c * x i ^ 2 = 0 at hdi
    have hx : x i = 0 := by
      by_contra hne
      have hpos := mul_pos hc (sq_pos_of_ne_zero hne)
      linarith only [hdi, hdisk i, hpos]
    refine ⟨hx, ?_⟩
    have hz : 1 - z i ^ 2 = 0 := by simpa [hx, sub_eq_zero] using hdi
    exact (sub_eq_zero.mp hz).symm
  · intro hsupport
    rw [bhattacharyya]
    calc
      _ = ∑ i, effectWeight (E.effect i) * Real.sqrt (1 - b ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [bornMass_geometric_mean]
        rcases (effectWeight_nonneg (E.positive i)).eq_or_lt with hw | hw
        · simp [← hw]
        · obtain ⟨hx, hz⟩ := hsupport i hw
          simp [hx, hz]
      _ = _ := by rw [← Finset.sum_mul, sum_effectWeight, one_mul]

private theorem effect_eq_single_at_z_pole {A : Qubit} (h : A.PosSemidef)
    (hx : effectX A = 0) (hz : effectZ A ^ 2 = 1) :
    ∃ j : Fin 2, A = Matrix.single j j (A.trace.re : ℂ) := by
  obtain ⟨hxw, hzw⟩ := weighted_coordinates h
  have hre : (A 0 1).re = 0 := by simpa [hx, xNumerator] using hxw.symm
  have htraceZ : (A 0 0).re - (A 1 1).re = A.trace.re * effectZ A := by
    calc
      _ = 2 * zNumerator A := by unfold zNumerator; ring
      _ = _ := by rw [← hzw, effectWeight]; ring
  have him : (A 0 1).im = 0 := by
    have hn := (sq_le_sq₀ (norm_nonneg (bloch A))
      (Complex.nonneg_iff.mp h.trace_nonneg).1).mpr (norm_bloch_le_trace_of_posSemidef A h)
    rw [EuclideanSpace.real_norm_sq_eq] at hn
    simp [bloch, Fin.sum_univ_three, hre, htraceZ, mul_pow, hz] at hn
    by_contra hne
    nlinarith only [hn, sq_pos_of_ne_zero hne]
  have hmatrix :=
    (D5.S3.Quantum.Information.ActualPureQubitCostInfimum.bloch_geometry_of_isHermitian
      A h.isHermitian).1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show effectZ A ^ 2 = (1 : ℝ) ^ 2 by simpa using hz)
    with hsign | hsign
  · refine ⟨0, hmatrix.trans ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [blochMatrix, bloch, hre, him, htraceZ, hsign, Matrix.single_apply]
  · refine ⟨1, hmatrix.trans ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [blochMatrix, bloch, hre, him, htraceZ, hsign, Matrix.single_apply]

/-- The minimizing finite POVMs in the strict interior are precisely the
refinements of Pauli Z. Each effect is a nonnegative multiple of one of the
two computational-basis projectors, with zero effects allowed. Completeness
gives total coefficient one for each projector. -/
theorem born_bhattacharyya_eq_iff_z_support {ι : Type*} [Fintype ι]
    (E : FinitePOVM (Fin 2) ι) {s b : ℝ} (hstate : s ^ 2 + b ^ 2 < 1) (hb : b ≠ 0) :
    bhattacharyya (bornMass E (affineQubitState s b)) (bornMass E (affineQubitState s (-b))) =
        Real.sqrt (1 - b ^ 2) ↔
      ∀ i, ∃ (j : Fin 2) (t : ℝ), 0 ≤ t ∧ E.effect i = Matrix.single j j (t : ℂ) := by
  rw [born_bhattacharyya_eq_iff_z_coordinates E hstate hb]
  constructor
  · intro h i
    have hA := E.positive i
    have ht := Complex.nonneg_iff.mp hA.trace_nonneg
    rcases (effectWeight_nonneg hA).eq_or_lt with hw | hw
    · have hre : (E.effect i).trace.re = 0 := by
        unfold effectWeight at hw
        linarith only [hw]
      have hzero : (E.effect i).trace = 0 := Complex.ext hre ht.2.symm
      exact ⟨0, 0, le_rfl, by simpa using hA.trace_eq_zero_iff.mp hzero⟩
    · obtain ⟨hx, hz⟩ := h i hw
      obtain ⟨j, hj⟩ := effect_eq_single_at_z_pole hA hx hz
      exact ⟨j, (E.effect i).trace.re, ht.1, hj⟩
  · intro h i hi
    obtain ⟨j, t, _, hj⟩ := h i
    rw [hj] at hi ⊢
    fin_cases j <;>
      norm_num [effectWeight, effectX, effectZ, xNumerator, zNumerator, Matrix.trace,
        Fin.sum_univ_two, Matrix.single_apply] at hi ⊢
    all_goals
      have ht : t ≠ 0 := by linarith only [hi]
      field_simp [ht] <;> simp [ht]

end Qubit

section AffineFeedback

variable {M : Type*} {O : M → Type*} [∀ m, Fintype (O m)]

/-- The actual one-stage Born curve of each available POVM in the parameter `t`. -/
def affineBornLaw (E : (m : M) → FinitePOVM (Fin 2) (O m)) (s a : ℝ)
    (m : M) (t : ℝ) (i : O m) : ℝ :=
  bornMass (E m) (affineQubitState s (a * t)) i

theorem affineBornLaw_probability (E : (m : M) → FinitePOVM (Fin 2) (O m))
    {s a t : ℝ} (h : s ^ 2 + (a * t) ^ 2 ≤ 1) (m : M) :
    (∀ i, 0 ≤ affineBornLaw E s a m t i) ∧ ∑ i, affineBornLaw E s a m t i = 1 :=
  bornMass_probability (E m) h

/-- The prefix affinity gap bounds the sum of the chosen POVMs' defects weighted
by the geometric means of the two history masses and the remaining powers of `r`.
A history contributes zero when either mass vanishes. -/
theorem prefix_bhattacharyya_affine_gap_ge (P : FeedbackPolicy M O)
    (E : (m : M) → FinitePOVM (Fin 2) (O m)) {s a θ : ℝ}
    (hstate : s ^ 2 + (a * θ) ^ 2 ≤ 1) (hb : (a * θ) ^ 2 < 1) (n : ℕ) :
    let law := affineBornLaw E s a
    let r := Real.sqrt (1 - (a * θ) ^ 2)
    (a * θ) ^ 2 / 4 * (∑ k ∈ Finset.range n, r ^ (n - (k + 1)) *
        ∑ h : P.History k, Real.sqrt (prefixMass P law k θ h * prefixMass P law k (-θ) h) *
          povmAffinityDefect (E (P.choose k h)) s (a * θ)) ≤
      bhattacharyya (prefixMass P law n θ) (prefixMass P law n (-θ)) - r ^ n := by
  let law := affineBornLaw E s a
  let b := a * θ
  let r := Real.sqrt (1 - b ^ 2)
  let c := b ^ 2 / 4
  let affinity (k : ℕ) := bhattacharyya (prefixMass P law k θ) (prefixMass P law k (-θ))
  let defect (k : ℕ) := ∑ h : P.History k,
    Real.sqrt (prefixMass P law k θ h * prefixMass P law k (-θ) h) *
      povmAffinityDefect (E (P.choose k h)) s b
  change c * (∑ k ∈ Finset.range n, r ^ (n - (k + 1)) * defect k) ≤ affinity n - r ^ n
  have hp (m : M) (i : O m) : 0 ≤ law m θ i := (affineBornLaw_probability E hstate m).1 i
  have hstate' : s ^ 2 + (a * (-θ)) ^ 2 ≤ 1 := by simpa only [mul_neg, neg_sq] using hstate
  have hq (m : M) (i : O m) : 0 ≤ law m (-θ) i := (affineBornLaw_probability E hstate' m).1 i
  have hstep (k : ℕ) : affinity k * r + c * defect k ≤ affinity (k + 1) := by
    dsimp only [affinity, defect]
    rw [prefix_bhattacharyya_succ P law hp hq k]
    change (∑ h : P.History k, Real.sqrt (prefixMass P law k θ h * prefixMass P law k (-θ) h)) *
      r + _ ≤ _
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    have hlocal : c * povmAffinityDefect (E (P.choose k h)) s b ≤
        bhattacharyya (law (P.choose k h) θ) (law (P.choose k h) (-θ)) - r := by
      change _ ≤ bhattacharyya (bornMass _ (affineQubitState s (a * θ)))
        (bornMass _ (affineQubitState s (a * (-θ)))) - r
      rw [mul_neg]
      exact born_bhattacharyya_gap_ge (E (P.choose k h)) hstate hb
    calc
      _ = Real.sqrt (prefixMass P law k θ h * prefixMass P law k (-θ) h) *
          (r + c * povmAffinityDefect (E (P.choose k h)) s b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [add_comm]
        exact le_sub_iff_add_le.mp hlocal) (Real.sqrt_nonneg _)
  induction n with
  | zero =>
      have hzero : affinity 0 = 1 := by
        dsimp only [affinity]
        rw [bhattacharyya, ← Equiv.sum_comp P.empty.symm
          (fun h => Real.sqrt (prefixMass P law 0 θ h * prefixMass P law 0 (-θ) h))]
        simp only [prefixMass, one_mul, Real.sqrt_one, Fintype.sum_unique]
      simp [hzero]
  | succ n ih =>
      have hsum : (∑ k ∈ Finset.range n, r ^ (n + 1 - (k + 1)) * defect k) =
          (∑ k ∈ Finset.range n, r ^ (n - (k + 1)) * defect k) * r := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [show n + 1 - (k + 1) = n - (k + 1) + 1 by omega, pow_succ r (n - (k + 1))]
        ring
      rw [Finset.sum_range_succ, hsum, Nat.sub_self, pow_zero, one_mul, pow_succ r n]
      apply le_sub_iff_add_le.mpr
      calc
        _ = (c * (∑ k ∈ Finset.range n, r ^ (n - (k + 1)) * defect k) + r ^ n) * r +
            c * defect n := by ring
        _ ≤ affinity n * r + c * defect n := add_le_add_left
          (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp ih) (Real.sqrt_nonneg _)) _
        _ ≤ _ := hstep n

/-- The finite feedback Fisher bound for the ordinary affine-qubit readout.
The Fisher assumptions apply at the two measured biases. -/
theorem worstSignFisher_affine_le (P : FeedbackPolicy M O)
    (E : (m : M) → FinitePOVM (Fin 2) (O m)) {s a θ Q C : ℝ}
    (h : s ^ 2 + (a * θ) ^ 2 ≤ 1) (hgap : C ≤ Q)
    (plus : RegularAt (affineBornLaw E s a) θ)
    (minus : RegularAt (affineBornLaw E s a) (-θ))
    (bounds : OneCopyBounds (affineBornLaw E s a) θ (-θ) Q C) (n : ℕ) :
    min (transcriptFisher P (affineBornLaw E s a) n θ)
        (transcriptFisher P (affineBornLaw E s a) n (-θ)) ≤
      (n : ℝ) * Q - (Q - C) *
        ∑ i ∈ Finset.range n, (1 - Real.sqrt (1 - (1 - (a * θ) ^ 2) ^ i)) := by
  have hb : 0 ≤ 1 - (a * θ) ^ 2 := by linarith only [h, sq_nonneg s]
  have hf : Real.sqrt (1 - (a * θ) ^ 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith only [sq_nonneg (a * θ)])⟩
  have hone (m : M) : Real.sqrt (1 - (a * θ) ^ 2) ≤
      bhattacharyya (affineBornLaw E s a m θ) (affineBornLaw E s a m (-θ)) := by
    change _ ≤ bhattacharyya (bornMass (E m) (affineQubitState s (a * θ)))
      (bornMass (E m) (affineQubitState s (a * (-θ))))
    rw [mul_neg]
    exact born_bhattacharyya_ge (E m) h
  simpa only [pow_mul, Real.sq_sqrt hb] using
    worstSignFisher_le_of_affinity P (affineBornLaw E s a) plus minus bounds hgap hf hone n

end AffineFeedback

end D5.S3.Quantum.Recovery.PetzFeedbackAffinity
