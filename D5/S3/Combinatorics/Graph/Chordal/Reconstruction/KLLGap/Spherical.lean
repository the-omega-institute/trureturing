/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Spherical
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The traceless fourth-order tensor yields the spherical majorant and its quantitative slack. -/
import OmegaBuild.Commands
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open scoped BigOperators
open Finset

noncomputable def kllBound (d : ℕ) : ℝ :=
  (2 + ((d : ℝ) - 1) * Real.sqrt (d + 2)) / (d + 1)

noncomputable def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ a, u a * v a

private def delta {d : ℕ} (a b : Fin d) : ℝ := if a = b then 1 else 0

private theorem delta_symm {d : ℕ} (a b : Fin d) :
    delta a b = delta b a := by simp [delta, eq_comm]

private abbrev Tensor (d : ℕ) := Fin d → Fin d → Fin d → Fin d → ℝ

private noncomputable def sum4 {d : ℕ} (f : Tensor d) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ e, f a b c e

private noncomputable def pairing {d : ℕ} (f g : Tensor d) : ℝ :=
  sum4 (fun a b c e => f a b c e * g a b c e)

private theorem sum4_swap12 {d : ℕ} (f : Tensor d) :
    sum4 (fun a b c e => f b a c e) = sum4 f := by
  unfold sum4
  exact sum_comm

private theorem sum4_swap23 {d : ℕ} (f : Tensor d) :
    sum4 (fun a b c e => f a c b e) = sum4 f := by
  unfold sum4
  apply sum_congr rfl
  intro a _
  exact sum_comm

private theorem sum4_swap34 {d : ℕ} (f : Tensor d) :
    sum4 (fun a b c e => f a b e c) = sum4 f := by
  unfold sum4
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  exact sum_comm

private def Symmetric4 {d : ℕ} (f : Tensor d) : Prop :=
  (∀ a b c e, f b a c e = f a b c e) ∧
  (∀ a b c e, f a c b e = f a b c e) ∧
  (∀ a b c e, f a b e c = f a b c e)

private theorem pairing_swap12 {d : ℕ} {f : Tensor d} (hf : Symmetric4 f)
    (g : Tensor d) :
    pairing f (fun a b c e => g b a c e) = pairing f g := by
  unfold pairing
  simpa only [hf.1] using
    (sum4_swap12 (fun a b c e => f a b c e * g a b c e))

private theorem pairing_swap23 {d : ℕ} {f : Tensor d} (hf : Symmetric4 f)
    (g : Tensor d) :
    pairing f (fun a b c e => g a c b e) = pairing f g := by
  unfold pairing
  simpa only [hf.2.1] using
    (sum4_swap23 (fun a b c e => f a b c e * g a b c e))

private theorem pairing_swap34 {d : ℕ} {f : Tensor d} (hf : Symmetric4 f)
    (g : Tensor d) :
    pairing f (fun a b c e => g a b e c) = pairing f g := by
  unfold pairing
  simpa only [hf.2.2] using
    (sum4_swap34 (fun a b c e => f a b c e * g a b c e))

private theorem pairing_add {d : ℕ} (f g h : Tensor d) :
    pairing f (g + h) = pairing f g + pairing f h := by
  simp [pairing, sum4, mul_add, sum_add_distrib]

private theorem pairing_sub {d : ℕ} (f g h : Tensor d) :
    pairing f (g - h) = pairing f g - pairing f h := by
  simp [pairing, sum4, mul_sub, sum_sub_distrib]

private theorem pairing_smul {d : ℕ} (f g : Tensor d) (r : ℝ) :
    pairing f (r • g) = r * pairing f g := by
  simp only [pairing, sum4, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (f _ _ _ _) r, ← mul_sum]

private theorem pairing_comm {d : ℕ} (f g : Tensor d) :
    pairing f g = pairing g f := by
  unfold pairing
  simp only [mul_comm]

private def pure {d : ℕ} (u : Fin d → ℝ) : Tensor d :=
  fun a b c e => u a * u b * u c * u e

private def correction {d : ℕ} (u : Fin d → ℝ) : Tensor d :=
  (fun a b c e => u a * u b * delta c e) +
  (fun a b c e => u a * u c * delta b e) +
  (fun a b c e => u a * u e * delta b c) +
  (fun a b c e => u b * u c * delta a e) +
  (fun a b c e => u b * u e * delta a c) +
  (fun a b c e => u c * u e * delta a b)

private def metricSquared (d : ℕ) : Tensor d :=
  (fun a b c e => delta a b * delta c e) +
  (fun a b c e => delta a c * delta b e) +
  (fun a b c e => delta a e * delta b c)

private noncomputable def harmonic {d : ℕ} (u : Fin d → ℝ) : Tensor d :=
  pure u - ((d : ℝ) + 4)⁻¹ • correction u +
    (((d : ℝ) + 2) * ((d : ℝ) + 4))⁻¹ • metricSquared d

private theorem pure_symm {d : ℕ} (u : Fin d → ℝ) : Symmetric4 (pure u) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> unfold pure <;> ring

private theorem harmonic_symm {d : ℕ} (u : Fin d → ℝ) : Symmetric4 (harmonic u) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    intro a b c e <;>
    simp only [harmonic, pure, correction, metricSquared, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  · rw [delta_symm b a]
    ring
  · rw [delta_symm c b]
    ring
  · rw [delta_symm e c]
    ring

private noncomputable def trace4 {d : ℕ} (f : Tensor d) (a b : Fin d) : ℝ :=
  ∑ c, f a b c c

private theorem delta_sum {d : ℕ} (a b : Fin d) :
    (∑ c : Fin d, delta a c * delta b c) = delta a b := by
  simp [delta, mul_ite]

private theorem harmonic_trace {d : ℕ} (u : Fin d → ℝ) (hu : dot u u = 1)
    (a b : Fin d) : trace4 (harmonic u) a b = 0 := by
  have h1 : trace4 (pure u) a b = u a * u b := by
    unfold trace4 pure
    calc
      (∑ c, u a * u b * u c * u c) = u a * u b * dot u u := by
        unfold dot
        rw [mul_sum]
        apply sum_congr rfl
        intro c _
        ring
      _ = _ := by rw [hu, mul_one]
  have h2 : trace4 (correction u) a b =
      ((d : ℝ) + 4) * (u a * u b) + delta a b := by
    unfold trace4 correction
    simp only [Pi.add_apply, sum_add_distrib]
    have hdiag : ∀ c : Fin d, delta c c = 1 := fun c => by simp [delta]
    simp only [hdiag, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs (x y : Fin d) :
        (∑ c, u x * u c * delta y c) = u x * u y := by
      simp [delta, mul_ite]
    have hh : (∑ c, u c * u c * delta a b) = delta a b := by
      rw [← sum_mul]
      change dot u u * delta a b = delta a b
      rw [hu, one_mul]
    rw [hs, hs, hh]
    ring
  have h3 : trace4 (metricSquared d) a b = ((d : ℝ) + 2) * delta a b := by
    unfold trace4 metricSquared
    simp only [Pi.add_apply, sum_add_distrib, show ∀ c : Fin d, delta c c = 1 from
      fun c => by simp [delta], mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, delta_sum]
    ring
  unfold trace4 harmonic
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  change trace4 (pure u) a b - ((d : ℝ) + 4)⁻¹ * trace4 (correction u) a b +
    (((d : ℝ) + 2) * ((d : ℝ) + 4))⁻¹ * trace4 (metricSquared d) a b = 0
  rw [h1, h2, h3]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  field_simp
  ring

private theorem pairing_baseCorrection {d : ℕ} (f : Tensor d) (u : Fin d → ℝ) :
    pairing f (fun a b c e => u a * u b * delta c e) =
      ∑ a, ∑ b, u a * u b * trace4 f a b := by
  unfold pairing sum4 trace4
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  simp [delta, mul_ite, mul_comm]

private theorem pairing_correction {d : ℕ} {f : Tensor d} (hf : Symmetric4 f)
    (u : Fin d → ℝ) :
    pairing f (correction u) = 6 * ∑ a, ∑ b, u a * u b * trace4 f a b := by
  let base : Tensor d := fun a b c e => u a * u b * delta c e
  let t2 : Tensor d := fun a b c e => u a * u c * delta b e
  let t3 : Tensor d := fun a b c e => u a * u e * delta b c
  let t4 : Tensor d := fun a b c e => u b * u c * delta a e
  let t5 : Tensor d := fun a b c e => u b * u e * delta a c
  let t6 : Tensor d := fun a b c e => u c * u e * delta a b
  have e2 : pairing f t2 = pairing f base := pairing_swap23 hf base
  have e3 : pairing f t3 = pairing f t2 := pairing_swap34 hf t2
  have e4 : pairing f t4 = pairing f t2 := pairing_swap12 hf t2
  have e5 : pairing f t5 = pairing f t3 := pairing_swap12 hf t3
  have e6 : pairing f t6 = pairing f t5 := pairing_swap23 hf t5
  change pairing f (base + t2 + t3 + t4 + t5 + t6) = _
  simp only [pairing_add, e2, e3, e4, e5, e6]
  rw [show pairing f base = _ from pairing_baseCorrection f u]
  ring

private theorem pairing_baseMetric {d : ℕ} (f : Tensor d) :
    pairing f (fun a b c e => delta a b * delta c e) = ∑ a, trace4 f a a := by
  unfold pairing sum4 trace4
  simp_rw [delta, mul_ite, mul_one, mul_zero]
  -- Resolve each of the two diagonal constraints in the corresponding sums.
  simp

private theorem pairing_metric {d : ℕ} {f : Tensor d} (hf : Symmetric4 f) :
    pairing f (metricSquared d) = 3 * ∑ a, trace4 f a a := by
  let base : Tensor d := fun a b c e => delta a b * delta c e
  let t2 : Tensor d := fun a b c e => delta a c * delta b e
  let t3 : Tensor d := fun a b c e => delta a e * delta b c
  have e2 : pairing f t2 = pairing f base := pairing_swap23 hf base
  have e3 : pairing f t3 = pairing f t2 := pairing_swap34 hf t2
  change pairing f (base + t2 + t3) = _
  simp only [pairing_add, e2, e3]
  rw [show pairing f base = _ from pairing_baseMetric f]
  ring

private theorem pairing_pure {d : ℕ} (u v : Fin d → ℝ) :
    pairing (pure u) (pure v) = (dot u v)^4 := by
  unfold pairing pure sum4 dot
  simp_rw [show ∀ a b c e : Fin d,
    u a * u b * u c * u e * (v a * v b * v c * v e) =
      (u a * v a) * ((u b * v b) * ((u c * v c) * (u e * v e))) by
      intros; ring, ← mul_sum]
  simp_rw [← sum_mul]
  ring

private theorem trace_pure {d : ℕ} (u : Fin d → ℝ) (hu : dot u u = 1) (a b : Fin d) :
    trace4 (pure u) a b = u a * u b := by
  unfold trace4 pure
  calc
    (∑ c, u a * u b * u c * u c) = u a * u b * dot u u := by
      unfold dot
      rw [mul_sum]
      apply sum_congr rfl
      intro c _
      ring
    _ = _ := by rw [hu, mul_one]

noncomputable def H4 (d : ℕ) (t : ℝ) : ℝ :=
  t^4 - 6 / ((d : ℝ) + 4) * t^2 + 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))

private theorem pairing_harmonic {d : ℕ} (u v : Fin d → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) :
    pairing (harmonic u) (harmonic v) = H4 d (dot u v) := by
  have hc : pairing (harmonic u) (correction v) = 0 := by
    rw [pairing_correction (harmonic_symm u)]
    simp [harmonic_trace u hu]
  have hm : pairing (harmonic u) (metricSquared d) = 0 := by
    rw [pairing_metric (harmonic_symm u)]
    simp [harmonic_trace u hu]
  unfold harmonic at *
  -- First project the second vector, using vanishing contractions.
  rw [pairing_add, pairing_sub, pairing_smul, pairing_smul, hc, hm]
  simp only [mul_zero, sub_zero, add_zero]
  rw [pairing_comm, pairing_add, pairing_sub, pairing_smul, pairing_smul]
  have hpc : pairing (pure v) (correction u) = 6 * (dot u v)^2 := by
    rw [pairing_correction (pure_symm v)]
    simp_rw [trace_pure v hv]
    unfold dot
    congr 1
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have hpm : pairing (pure v) (metricSquared d) = 3 := by
    rw [pairing_metric (pure_symm v)]
    simp_rw [trace_pure v hv]
    change 3 * dot v v = 3
    rw [hv, mul_one]
  have hd : dot v u = dot u v := by simp only [dot, mul_comm]
  rw [pairing_pure, hd, hpc, hpm]
  unfold H4
  ring

private theorem sum_sum4_comm {I : Type*} [Fintype I] {d : ℕ}
    (f : I → Tensor d) :
    (∑ i, sum4 (f i)) = sum4 (fun a b c e => ∑ i, f i a b c e) := by
  unfold sum4
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  exact sum_comm

private theorem harmonic_pair_squared {I : Type*} [Fintype I] {d : ℕ}
    (u : I → Fin d → ℝ) (ν : I → ℝ) (hu : ∀ i, dot (u i) (u i) = 1) :
    (∑ i, ∑ j, ν i * ν j * H4 d (dot (u i) (u j))) =
      sum4 (fun a b c e => (∑ i, ν i * harmonic (u i) a b c e)^2) := by
  simp_rw [← pairing_harmonic _ _ (hu _) (hu _)]
  have h (i j : I) : ν i * ν j * pairing (harmonic (u i)) (harmonic (u j)) =
      sum4 (fun a b c e => ν i * ν j *
        (harmonic (u i) a b c e * harmonic (u j) a b c e)) := by
    simp [pairing, sum4, mul_sum]
  simp_rw [h, sum_sum4_comm]
  congr 1
  funext a b c e
  change (∑ i, ∑ j, ν i * ν j *
      (harmonic (u i) a b c e * harmonic (u j) a b c e)) =
    (∑ i, ν i * harmonic (u i) a b c e)^2
  rw [pow_two, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- The degree-four zonal harmonic has nonnegative weighted pair average. -/
theorem harmonic_nonneg {I : Type*} [Fintype I] {d : ℕ}
    (u : I → Fin d → ℝ) (ν : I → ℝ) (hu : ∀ i, dot (u i) (u i) = 1) :
    0 ≤ ∑ i, ∑ j, ν i * ν j * H4 d (dot (u i) (u j)) := by
  rw [harmonic_pair_squared u ν hu]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _

private theorem sum4_cauchy {d : ℕ} (f g : Tensor d) :
    (sum4 (fun a b c e => f a b c e * g a b c e))^2 ≤
      sum4 (fun a b c e => f a b c e ^ 2) * sum4 (fun a b c e => g a b c e ^ 2) := by
  simpa only [sum4, Fintype.sum_prod_type] using
    (Finset.sum_mul_sq_le_sq_mul_sq
      (univ : Finset (Fin d × Fin d × Fin d × Fin d))
      (fun k => f k.1 k.2.1 k.2.2.1 k.2.2.2)
      (fun k => g k.1 k.2.1 k.2.2.1 k.2.2.2))

/-- Pair energy bounds the squared harmonic average seen from any unit direction. -/
theorem harmonic_directional_cauchy {I : Type*} [Fintype I] {d : ℕ}
    (u : I → Fin d → ℝ) (ν : I → ℝ) (hu : ∀ i, dot (u i) (u i) = 1)
    (v : Fin d → ℝ) (hv : dot v v = 1) :
    (∑ i, ν i * H4 d (dot (u i) v))^2 ≤
      H4 d 1 * ∑ i, ∑ j, ν i * ν j * H4 d (dot (u i) (u j)) := by
  let f : Tensor d := fun a b c e => ∑ i, ν i * harmonic (u i) a b c e
  let g := harmonic v
  have hfirst : (∑ i, ν i * H4 d (dot (u i) v)) =
      sum4 (fun a b c e => f a b c e * g a b c e) := by
    symm
    have h (i : I) : ν i * H4 d (dot (u i) v) =
        sum4 (fun a b c e => ν i * (harmonic (u i) a b c e * g a b c e)) := by
      rw [← pairing_harmonic _ _ (hu i) hv]
      simp [g, pairing, sum4, mul_sum]
    rw [show (∑ i, ν i * H4 d (dot (u i) v)) =
      (∑ i, sum4 (fun a b c e => ν i * (harmonic (u i) a b c e * g a b c e))) by
        exact sum_congr rfl fun i _ => h i, sum_sum4_comm]
    congr 1
    funext a b c e
    dsimp [f]
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have hself : H4 d 1 = sum4 (fun a b c e => g a b c e ^ 2) := by
    rw [← hv, ← pairing_harmonic v v hv hv]
    simp only [pairing, g, pow_two]
  rw [hfirst, harmonic_pair_squared u ν hu, hself, mul_comm]
  exact sum4_cauchy f g

noncomputable def kllS (d : ℕ) : ℝ := (Real.sqrt ((d : ℝ) + 2))⁻¹

noncomputable def kllC (d : ℕ) : ℝ := (2 * kllS d * (1 + kllS d)^2)⁻¹

noncomputable def kllA (d : ℕ) : ℝ :=
  kllC d * ((1 + 2 * kllS d) * (kllS d)^2 +
    3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))

noncomputable def kllB (d : ℕ) : ℝ :=
  kllC d * (1 + 2 * kllS d + 3 * (kllS d)^2 - 6 / ((d : ℝ) + 4))

noncomputable def kllQ (d : ℕ) (t : ℝ) : ℝ :=
  kllC d * (1 - t) * (t - kllS d)^2 * (t + 1 + 2 * kllS d)

theorem kllS_pos (d : ℕ) : 0 < kllS d := by
  unfold kllS
  positivity

theorem kllC_pos (d : ℕ) : 0 < kllC d := by
  unfold kllC
  have := kllS_pos d
  positivity

theorem kllA_pos (d : ℕ) : 0 < kllA d := by
  unfold kllA
  have := kllS_pos d
  have := kllC_pos d
  positivity

theorem kllB_pos {d : ℕ} (hd : 2 ≤ d) : 0 < kllB d := by
  unfold kllB
  apply mul_pos (kllC_pos d)
  have hs := kllS_pos d
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiv : 6 / ((d : ℝ) + 4) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 4)).2 (by linarith)
  nlinarith

theorem kllQ_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ kllQ d t := by
  unfold kllQ
  have hs := kllS_pos d
  have hc := kllC_pos d
  have hz : 0 ≤ 1 - t := by linarith
  positivity

private theorem kll_majorant_identity (d : ℕ) (t : ℝ) :
    t + kllQ d t = kllA d + kllB d * t^2 - kllC d * H4 d t := by
  have hs := kllS_pos d
  have hc : 2 * kllS d * (1 + kllS d)^2 * kllC d = 1 := by
    unfold kllC
    exact mul_inv_cancel₀ (by positivity)
  unfold kllQ kllA kllB H4
  linear_combination -t * hc

theorem kll_A_B (d : ℕ) :
    (d : ℝ) * kllA d + kllB d = kllBound d := by
  unfold kllA kllB kllBound kllC kllS
  let q := Real.sqrt ((d : ℝ) + 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hsq : q^2 = (d : ℝ) + 2 := by
    dsimp [q]
    exact Real.sq_sqrt (by positivity)
  have hd : (d : ℝ) = q^2 - 2 := by linarith
  change (d : ℝ) *
      ((2 * q⁻¹ * (1 + q⁻¹)^2)⁻¹ *
        ((1 + 2 * q⁻¹) * (q⁻¹)^2 + 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)))) +
    (2 * q⁻¹ * (1 + q⁻¹)^2)⁻¹ *
      (1 + 2 * q⁻¹ + 3 * (q⁻¹)^2 - 6 / ((d : ℝ) + 4)) =
    (2 + ((d : ℝ) - 1) * q) / ((d : ℝ) + 1)
  rw [hd]
  have hq1 : 0 < q^2 - 1 := by nlinarith [show 0 ≤ (d : ℝ) by positivity]
  have hq2 : 0 < q^2 + 2 := by positivity
  field_simp [ne_of_gt hq, ne_of_gt hq1, ne_of_gt hq2]
  ring_nf
  have hq1' : -1 + q^2 ≠ 0 := by linarith
  have hq2' : 2 + q^2 ≠ 0 := by linarith
  field_simp [hq1', hq2']
  ring

theorem dot_abs_le_one {d : ℕ} (u v : Fin d → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) : |dot u v| ≤ 1 := by
  have hminus : 0 ≤ ∑ a, (u a - v a)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hplus : 0 ≤ ∑ a, (u a + v a)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have e1 : (∑ a, (u a - v a)^2) = dot u u + dot v v - 2 * dot u v := by
    simp [dot, sum_add_distrib, sum_sub_distrib, mul_sum,
      show ∀ x y : ℝ, (x - y)^2 = x*x + y*y - 2*(x*y) by intros; ring]
  have e2 : (∑ a, (u a + v a)^2) = dot u u + dot v v + 2 * dot u v := by
    simp [dot, sum_add_distrib, mul_sum,
      show ∀ x y : ℝ, (x + y)^2 = x*x + y*y + 2*(x*y) by intros; ring]
  rw [e1, hu, hv] at hminus
  rw [e2, hu, hv] at hplus
  rw [abs_le]
  constructor <;> linarith

/-- The quartic majorant identity includes the full harmonic contribution. -/
theorem spherical_slack_with_harmonic {I : Type*} [Fintype I] {d : ℕ}
    (u : I → Fin d → ℝ) (ν : I → ℝ) :
    kllA d * ((d : ℝ) - (∑ i, ν i)^2) +
      kllB d * (1 - ∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) +
      (∑ i, ∑ j, ν i * ν j * kllQ d |dot (u i) (u j)|) +
      kllC d * (∑ i, ∑ j, ν i * ν j * H4 d (dot (u i) (u j))) =
    kllBound d - ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)| := by
  have heven (t : ℝ) : H4 d |t| = H4 d t := by
    unfold H4
    rw [show |t|^4 = t^4 by calc
      |t|^4 = (|t|^2)^2 := by ring
      _ = t^4 := by rw [sq_abs]; ring, sq_abs]
  have hpoint (i j : I) :
      ν i * ν j * |dot (u i) (u j)| + ν i * ν j * kllQ d |dot (u i) (u j)| =
        kllA d * (ν i * ν j) + kllB d * (ν i * ν j * (dot (u i) (u j))^2) -
        kllC d * (ν i * ν j * H4 d (dot (u i) (u j))) := by
    have h := kll_majorant_identity d |dot (u i) (u j)|
    rw [sq_abs, heven] at h
    linear_combination ν i * ν j * h
  have hsum := congrArg (fun r : I → I → ℝ => ∑ i, ∑ j, r i j)
    (funext fun i => funext fun j => hpoint i j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  have hmass : (∑ i, ν i * ∑ j, ν j) = (∑ i, ν i)^2 := by
    rw [← sum_mul, pow_two]
  rw [hmass] at hsum
  have hK := kll_A_B d
  linarith

/-- The quartic majorant leaves three explicit nonnegative deficits. -/
theorem spherical_slack {I : Type*} [Fintype I] {d : ℕ} (_hd : 2 ≤ d)
    (u : I → Fin d → ℝ) (ν : I → ℝ) (_hν : ∀ i, 0 ≤ ν i)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (_h0 : (∑ i, ν i)^2 ≤ (d : ℝ))
    (_h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1) :
    kllA d * ((d : ℝ) - (∑ i, ν i)^2) +
      kllB d * (1 - ∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) +
      (∑ i, ∑ j, ν i * ν j * kllQ d |dot (u i) (u j)|) ≤
    kllBound d - ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)| := by
  have h := spherical_slack_with_harmonic u ν
  have hh := mul_nonneg (kllC_pos d).le (harmonic_nonneg u ν hu)
  linarith

theorem spherical_bound {I : Type*} [Fintype I] {d : ℕ} (hd : 2 ≤ d)
    (u : I → Fin d → ℝ) (ν : I → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : (∑ i, ν i)^2 ≤ (d : ℝ))
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1) :
    (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) ≤ kllBound d := by
  have hs := spherical_slack hd u ν hν hu h0 h2
  have hA := mul_nonneg (kllA_pos d).le (sub_nonneg.mpr h0)
  have hB := mul_nonneg (kllB_pos hd).le (sub_nonneg.mpr h2)
  have hQ : 0 ≤ ∑ i, ∑ j, ν i * ν j * kllQ d |dot (u i) (u j)| :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hν i) (hν j))
        (kllQ_nonneg d (abs_nonneg _) (dot_abs_le_one _ _ (hu i) (hu j)))
  linarith

end KLLChordalGap
