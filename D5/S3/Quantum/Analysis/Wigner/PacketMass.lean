/- GID: D5/S3/Quantum/Analysis/Wigner/PacketMass
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/PacketMass
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Interference between ternary-separated Gaussian packets gives unbounded Wigner mass. -/

import D5.S3.Quantum.Analysis.Wigner.GaussianPackets
import D5.S3.Analytic.Measure.SeparatedTranslateNorms
import D5.S3.Quantum.Analysis.GaussianSchwartz
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Card
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Group.Prod
import OmegaBuild.Commands
import Mathlib.Tactic

/-! # Absolute Wigner mass of a Gaussian packet sum -/

compile_only_with_mathlib

noncomputable section

open MeasureTheory Filter Function Set
open scoped BigOperators Topology SchwartzMap

set_option autoImplicit false

namespace D5.S3.Quantum.Analysis.Wigner

private def gauss (p : ℝ) : ℝ := Real.exp (-p ^ 2)

private theorem gauss_integrable : Integrable gauss := by
  unfold gauss
  simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)

private theorem gauss_integral : ∫ p, gauss p = Real.sqrt Real.pi := by
  simpa [gauss] using integral_gaussian 1

private theorem integrable_gauss_cos (d : ℝ) :
    Integrable (fun p => gauss p * Real.cos (d * p)) := by
  refine gauss_integrable.mono' (by unfold gauss; fun_prop) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < gauss p from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private theorem integral_gauss_cos (d : ℝ) :
    (∫ p, gauss p * Real.cos (d * p)) = Real.sqrt Real.pi * Real.exp (-d ^ 2 / 4) := by
  let f := fun p : ℝ => Complex.exp (Complex.I * (d : ℂ) * p) * (gauss p : ℂ)
  have hnorm (p : ℝ) : ‖f p‖ = gauss p := by
    simp [f, gauss, Complex.norm_exp, Complex.mul_re]
    norm_cast
  have hf : Integrable f := gauss_integrable.mono' (by unfold f gauss; fun_prop)
    (.of_forall fun p => (hnorm p).le)
  have hre (p : ℝ) : (f p).re = gauss p * Real.cos (d * p) := by
    have he : Complex.I * (d : ℂ) * (p : ℂ) = ((d * p : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    change (Complex.exp (Complex.I * (d : ℂ) * p) * (gauss p : ℂ)).re = _
    rw [he, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp [mul_comm]
  have hi := gaussian_fourier (b := 1) (by norm_num) d
  simp only [neg_mul, one_mul, div_one, mul_one] at hi
  change (∫ p, f p) = ((Real.sqrt Real.pi * Real.exp (-d ^ 2 / 4) : ℝ) : ℂ) at hi
  simp_rw [← hre]
  have h := integral_re hf
  change (∫ p, (f p).re) = (∫ p, f p).re at h
  rw [h, hi, Complex.ofReal_re]

private theorem integrable_gauss_abs_cos (d : ℝ) :
    Integrable (fun p => gauss p * |Real.cos (d * p)|) := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), gauss] using
    (integrable_gauss_cos d).norm

private theorem sqrt_pi_le_twice_abs_cos_mass (d : ℝ) :
    Real.sqrt Real.pi ≤ 2 * ∫ p, gauss p * |Real.cos (d * p)| := by
  have h (p : ℝ) :
      gauss p + gauss p * Real.cos ((2 * d) * p) ≤ 2 * (gauss p * |Real.cos (d * p)|) := by
    rw [mul_assoc, Real.cos_two_mul]
    have hs : Real.cos (d * p) ^ 2 ≤ |Real.cos (d * p)| := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (Real.cos (d * p)))
        (sub_nonneg.mpr (Real.abs_cos_le_one (d * p)))]
    have hpos : 0 ≤ gauss p := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hs hpos]
  have hi := integral_mono (gauss_integrable.add (integrable_gauss_cos (2 * d)))
    ((integrable_gauss_abs_cos d).const_mul 2) h
  change (∫ p, gauss p + gauss p * Real.cos ((2 * d) * p)) ≤
    ∫ p, 2 * (gauss p * |Real.cos (d * p)|) at hi
  rw [integral_add gauss_integrable (integrable_gauss_cos _), gauss_integral,
    integral_gauss_cos, integral_const_mul] at hi
  linarith [show 0 ≤ Real.sqrt Real.pi * Real.exp (-(2 * d) ^ 2 / 4) by positivity]

private def interference (c d : ℝ) (z : ℝ × ℝ) : ℝ :=
  (Real.pi⁻¹ * gauss (z.1 - c)) * (gauss z.2 * Real.cos (d * z.2))

private theorem interference_integrable (c d : ℝ) : Integrable (interference c d) := by
  exact ((gauss_integrable.comp_add_right (-c)).const_mul _).mul_prod
    (integrable_gauss_cos d)

private theorem interference_norm (c d : ℝ) (z : ℝ × ℝ) :
    ‖interference c d z‖ =
      (Real.pi⁻¹ * gauss (z.1 - c)) * (gauss z.2 * |Real.cos (d * z.2)|) := by
  simp only [interference, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.pi_pos,
    gauss, abs_of_pos (Real.exp_pos _)]

private theorem interference_mass (c d : ℝ) :
    (∫ z, ‖interference c d z‖) =
      (Real.sqrt Real.pi)⁻¹ * ∫ p, gauss p * |Real.cos (d * p)| := by
  simp_rw [interference_norm]
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [integral_prod_mul (fun x => Real.pi⁻¹ * gauss (x - c))
    (fun p => gauss p * |Real.cos (d * p)|), integral_const_mul]
  have h := integral_add_right_eq_self (μ := volume) gauss (-c)
  simp only [← sub_eq_add_neg] at h
  rw [h, gauss_integral]
  congr 1
  have hs := Real.sq_sqrt Real.pi_pos.le
  field_simp (disch := positivity)
  nlinarith

private theorem re_wigner_cross (a b : ℝ) (z : ℝ × ℝ) :
    (wigner (crossKernel a b) z).re = interference ((a + b) / 2) (a - b) z := by
  rw [wigner_crossKernel]
  have he : -Complex.I * (z.2 : ℂ) * ((a - b : ℝ) : ℂ) =
      ((-((a - b) * z.2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.cos_neg, interference, gauss]
  rw [sub_eq_add_neg, Real.exp_add]
  ring

private theorem ternary_sum_inj_of_ordered {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (h : 3 ^ i + 3 ^ j = 3 ^ k + 3 ^ l) : i = k ∧ j = l := by
  have hp : StrictMono (fun n : ℕ => (3 : ℕ) ^ n) := pow_right_strictMono₀ (by decide)
  have bound {s t u : ℕ} (hst : s ≤ t) (htu : t < u) : 3 ^ s + 3 ^ t < 3 ^ u := by
    have h₁ : 3 ^ s ≤ 3 ^ t := hp.monotone hst
    have h₂ : 3 ^ (t + 1) ≤ 3 ^ u := hp.monotone htu
    rw [pow_succ] at h₂
    have h₃ : 0 < (3 : ℕ) ^ t := by positivity
    omega
  have hjl : j = l := by
    rcases lt_trichotomy j l with hjl | hjl | hjl
    · have hh := bound hij hjl
      have hn : 0 ≤ (3 : ℕ) ^ k := Nat.zero_le _
      omega
    · exact hjl
    · have hh := bound hkl hjl
      have hn : 0 ≤ (3 : ℕ) ^ i := Nat.zero_le _
      omega
  refine ⟨hp.injective ?_, hjl⟩
  rw [hjl] at h
  exact Nat.add_right_cancel h

private def midpointCode {m : ℕ} : Sym2 (Fin m) → ℕ :=
  Sym2.lift ⟨fun i j => 3 ^ i.val + 3 ^ j.val, fun _ _ => add_comm _ _⟩

private theorem midpointCode_injective {m : ℕ} : Injective (midpointCode (m := m)) := by
  intro s t
  have ordered (i j : Fin m) (hij : i ≤ j) :
      ∀ k l : Fin m, k ≤ l →
        midpointCode s(i, j) = midpointCode s(k, l) → s(i, j) = s(k, l) := by
    intro k l hkl h
    obtain ⟨hik, hjl⟩ := ternary_sum_inj_of_ordered hij hkl h
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hik, Fin.ext hjl⟩)
  induction s using Sym2.ind with
  | h i j =>
    induction t using Sym2.ind with
    | h k l =>
      rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
      · exact ordered i j hij k l hkl
      · rw [Sym2.eq_swap (a := k) (b := l)]
        exact ordered i j hij l k hlk
      · rw [Sym2.eq_swap (a := i) (b := j)]
        exact ordered j i hji k l hkl
      · rw [Sym2.eq_swap (a := i) (b := j), Sym2.eq_swap (a := k) (b := l)]
        exact ordered j i hji l k hlk

private def positionStrip (c L : ℝ) : Set (ℝ × ℝ) := {z | |z.1 - c| ≤ L}

private theorem measurable_positionStrip (c L : ℝ) : MeasurableSet (positionStrip c L) :=
  measurableSet_le (continuous_fst.sub continuous_const).abs.measurable measurable_const

private theorem tails_tendsto :
    Tendsto (fun L : ℕ => ∫ z in (positionStrip 0 L)ᶜ, ‖interference 0 0 z‖)
      atTop (𝓝 0) := by
  let S (L : ℕ) := (positionStrip 0 L)ᶜ
  have hS : Antitone S := by
    intro j k hjk z hz hz'
    exact hz (show |z.1 - 0| ≤ (k : ℝ) from
      (show |z.1 - 0| ≤ (j : ℝ) from hz').trans (Nat.cast_le.mpr hjk))
  have hall : (⋂ L, S L) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨L, hL⟩ := exists_nat_gt |z.1 - 0|
    exact mem_iInter.mp hz L hL.le
  have ht := hS.tendsto_setIntegral (fun L => (measurable_positionStrip 0 L).compl)
    (interference_integrable 0 0).norm.integrableOn
  simpa [S, hall] using ht

private local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem interference_tail_le (c d L : ℝ) :
    (∫ z in (positionStrip c L)ᶜ, ‖interference c d z‖) ≤
      ∫ z in (positionStrip 0 L)ᶜ, ‖interference 0 0 z‖ := by
  let g (z : ℝ × ℝ) := ‖interference 0 0 z‖
  have he (z : ℝ × ℝ) : ‖interference c 0 z‖ = g (z + (-c, 0)) := by
    simp [g, interference, sub_eq_add_neg]
  have hi := integral_add_right_eq_self (μ := volume)
    ((positionStrip 0 L)ᶜ.indicator g) ((-c, 0) : ℝ × ℝ)
  rw [← integral_indicator (measurable_positionStrip 0 L).compl]
  calc
    _ ≤ ∫ z in (positionStrip c L)ᶜ, ‖interference c 0 z‖ := by
      apply setIntegral_mono_on (interference_integrable c d).norm.integrableOn
        (interference_integrable c 0).norm.integrableOn (measurable_positionStrip c L).compl
      intro z _
      rw [interference_norm, interference_norm]
      simp only [zero_mul, Real.cos_zero, abs_one, mul_one]
      have hg : 0 ≤ gauss z.2 := (Real.exp_pos _).le
      have hq : 0 ≤ gauss (z.1 - c) := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg (Real.abs_cos_le_one _))
        (mul_nonneg (by positivity) hq)
    _ = _ := by
      rw [← integral_indicator (measurable_positionStrip c L).compl, ← hi]
      apply integral_congr_ae
      filter_upwards with z
      have hz : z + ((-c, 0) : ℝ × ℝ) ∈ (positionStrip 0 L)ᶜ ↔
          z ∈ (positionStrip c L)ᶜ := by simp [positionStrip, sub_eq_add_neg]
      simp only [Set.indicator, he]
      by_cases hmem : z ∈ (positionStrip c L)ᶜ
      · rw [ite_eq_left hmem, ite_eq_left (hz.mpr hmem)]
      · rw [ite_eq_right hmem, ite_eq_right (fun h => hmem (hz.mp h))]

private def pairValue {ι : Type*} (a : ι → ℝ) (z : ℝ × ℝ) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j => interference ((a i + a j) / 2) (a i - a j) z, by
    intro i j
    dsimp
    unfold interference
    rw [add_comm (a i) (a j), show a j - a i = -(a i - a j) by ring, neg_mul, Real.cos_neg]⟩

private def multiplicity {ι : Type*} [DecidableEq ι] (s : Sym2 ι) : ℝ :=
  if s.IsDiag then 1 else 2

private theorem sum_pairs {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (z : ℝ × ℝ) :
    (∑ i, ∑ j, interference ((a i + a j) / 2) (a i - a j) z) =
      ∑ s : Sym2 ι, multiplicity s * pairValue a z s := by
  classical
  let f : ι × ι → Sym2 ι := Sym2.mk.uncurry
  rw [← Fintype.sum_prod_type (fun x : ι × ι =>
    interference ((a x.1 + a x.2) / 2) (a x.1 - a x.2) z)]
  change (∑ x : ι × ι, pairValue a z (f x)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := f)
    (t := Finset.univ) (fun x _ => Finset.mem_univ (f x))]
  apply Finset.sum_congr rfl
  intro s _
  have card : (Finset.univ.filter (fun x : ι × ι => f x = s)).card =
      if s.IsDiag then 1 else 2 := by
    change (Finset.univ.filter (fun x : ι × ι => Sym2.mk.uncurry x = s)).card = _
    rw [← Set.ncard_coe_finset]
    have hf : ((Finset.univ.filter (fun x : ι × ι => Sym2.mk.uncurry x = s) :
        Finset (ι × ι)) : Set (ι × ι)) = Sym2.mk.uncurry ⁻¹' {s} := by
      ext x
      simp
    rw [hf, Sym2.ncard_mk_fiber]
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : ι × ι => f x = s), pairValue a z s := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by simp [card, multiplicity]

private theorem disjoint_positionStrips {ι : Type*} {c : ι → ℝ} {L : ℝ}
    (h : ∀ ⦃i j⦄, i ≠ j → 2 * L < |c i - c j|) :
    Pairwise (Disjoint on fun i => positionStrip (c i) L) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  have hi' : |z.1 - c i| ≤ L := hi
  have hj' : |z.1 - c j| ≤ L := hj
  have htri := abs_sub_le (c i) z.1 (c j)
  have he : |c i - z.1| = |z.1 - c i| := abs_sub_comm _ _
  rw [he] at htri
  linarith [h hij]

private theorem profile_mass_lower {m : ℕ} (a : Fin m → ℝ) (c : Sym2 (Fin m) → ℝ)
    (hc : ∀ i j, c s(i, j) = (a i + a j) / 2) (L : ℝ)
    (hdisj : Pairwise (Disjoint on fun s => positionStrip (c s) L))
    (htail : (∫ z in (positionStrip 0 L)ᶜ, ‖interference 0 0 z‖) ≤ 1 / 8) :
    (Fintype.card (Sym2 (Fin m)) : ℝ) / 2 ≤
      ∫ z, ‖∑ i, ∑ j, interference ((a i + a j) / 2) (a i - a j) z‖ := by
  classical
  let F (s : Sym2 (Fin m)) (z : ℝ × ℝ) := pairValue a z s
  have hF (s : Sym2 (Fin m)) : Integrable (F s) := by
    induction s using Sym2.ind with
    | h i j => exact interference_integrable _ _
  have hnonneg (s : Sym2 (Fin m)) : 0 ≤ multiplicity s := by
    unfold multiplicity
    split <;> norm_num
  have hlower (s : Sym2 (Fin m)) : 1 ≤ multiplicity s * ∫ z, ‖F s z‖ := by
    induction s using Sym2.ind with
    | h i j =>
      change 1 ≤ multiplicity s(i, j) *
        ∫ z, ‖interference ((a i + a j) / 2) (a i - a j) z‖
      rw [interference_mass]
      by_cases hij : i = j
      · subst j
        simp [multiplicity, gauss_integral, Real.sqrt_ne_zero'.mpr Real.pi_pos]
      · simp only [multiplicity, Sym2.mk_isDiag_iff, ite_eq_right hij]
        have hp : 0 < Real.sqrt Real.pi := by positivity
        have h := sqrt_pi_le_twice_abs_cos_mass (a i - a j)
        calc
          1 = (Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi := (inv_mul_cancel₀ hp.ne').symm
          _ ≤ (Real.sqrt Real.pi)⁻¹ * (2 * ∫ p, gauss p * |Real.cos ((a i - a j) * p)|) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring
  have htail' (s : Sym2 (Fin m)) :
      multiplicity s * (∫ z in (positionStrip (c s) L)ᶜ, ‖F s z‖) ≤ 1 / 4 := by
    induction s using Sym2.ind with
    | h i j =>
      change multiplicity s(i, j) *
        (∫ z in (positionStrip (c s(i, j)) L)ᶜ,
          ‖interference ((a i + a j) / 2) (a i - a j) z‖) ≤ 1 / 4
      rw [hc]
      have h := (interference_tail_le ((a i + a j) / 2) (a i - a j) L).trans htail
      unfold multiplicity
      split
      · linarith
      · linarith
  have h := D5.S3.Analytic.Measure.SeparatedTranslateNorms.weighted_norm_defect
    F hF (fun s => positionStrip (c s) L) (fun _ => measurable_positionStrip _ _)
    hdisj multiplicity
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] at h
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hlower s)
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun s _ => htail' s)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hl hr
  simp_rw [sum_pairs a]
  change _ ≤ ∫ z, ‖∑ s, multiplicity s * F s z‖
  simp only [← Real.norm_eq_abs] at h
  linarith


/-- The position-space wavefunction of a scaled finite superposition of displaced vacua. -/
def packetSum {m : ℕ} (a : Fin m → ℝ) (r : ℝ) (x : ℝ) : ℂ :=
  (r * ∑ i, packet (a i) x : ℝ)

/-- The Lebesgue L² vector of the packet superposition. -/
def packetSumVector {m : ℕ} (a : Fin m → ℝ) (r : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (r : ℂ) • ∑ i, packetVector (a i)

theorem packetSumVector_ae {m : ℕ} (a : Fin m → ℝ) (r : ℝ) :
    (packetSumVector a r : ℝ → ℂ) =ᵐ[volume] packetSum a r := by
  have h (i : Fin m) : (packetVector (a i) : ℝ → ℂ) =ᵐ[volume]
      fun x => (packet (a i) x : ℂ) := (memLp_packet (a i)).coeFn_toLp
  filter_upwards [Lp.coeFn_smul (r : ℂ) (∑ i, packetVector (a i)),
    Lp.coeFn_finsetSum Finset.univ (fun i => packetVector (a i)), ae_all_iff.mpr h] with x hx hs ha
  change ((r : ℂ) • ∑ i, packetVector (a i) : Lp ℂ 2 volume) x = _
  rw [hx]
  change (r : ℂ) * (↑(∑ i, packetVector (a i)) : ℝ → ℂ) x = _
  rw [hs]
  simp [packetSum, ha]

private def overlapSum {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, Real.exp (-(a i - a j) ^ 2 / 4)

private theorem norm_sq_packetSumVector {m : ℕ} (a : Fin m → ℝ) (r : ℝ) :
    ‖packetSumVector a r‖ ^ 2 = r ^ 2 * overlapSum a := by
  rw [packetSumVector, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  unfold overlapSum
  simp_rw [inner_sum, inner_packetVector, ← Complex.ofReal_sum]
  rfl

private theorem abs_cast_sub_ge_one {n k : ℕ} (hnk : n ≠ k) : 1 ≤ |(n : ℝ) - k| := by
  rcases lt_or_gt_of_ne hnk with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h.le))]
    have he : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
    have he : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    linarith

private theorem overlapSum_bounds {m : ℕ} (hm : 0 < m) (R : ℝ) (hR : (m : ℝ) + 1 < R) :
    (m : ℝ) ≤ overlapSum (fun i : Fin m => 2 * R * ((3 ^ i.val : ℕ) : ℝ)) ∧
      overlapSum (fun i : Fin m => 2 * R * ((3 ^ i.val : ℕ) : ℝ)) ≤ 2 * m := by
  let a (i : Fin m) := 2 * R * ((3 ^ i.val : ℕ) : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hRp : 0 < R := by linarith
  have hp : StrictMono (fun n : ℕ => (3 : ℕ) ^ n) := pow_right_strictMono₀ (by decide)
  have hdecay : Real.exp (-R ^ 2) ≤ (m : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    apply inv_anti₀ hm'
    have h := Real.add_one_le_exp (R ^ 2)
    nlinarith [mul_nonneg (show 0 ≤ R by positivity) (show 0 ≤ R - 1 by linarith)]
  have hoff (i j : Fin m) (h : i ≠ j) :
      Real.exp (-(a i - a j) ^ 2 / 4) ≤ (m : ℝ)⁻¹ := by
    apply le_trans (Real.exp_le_exp.mpr ?_) hdecay
    have hsep := abs_cast_sub_ge_one (hp.injective.ne (Fin.val_injective.ne h))
    have hdiff : |a i - a j| = (2 * R) * |((3 ^ i.val : ℕ) : ℝ) - ((3 ^ j.val : ℕ) : ℝ)| := by
      dsimp only [a]
      rw [← mul_sub, abs_mul, abs_of_pos (show 0 < 2 * R by positivity)]
    have hd : 2 * R ≤ |a i - a j| := by
      rw [hdiff]
      exact le_mul_of_one_le_right (by positivity) hsep
    nlinarith [sq_abs (a i - a j), mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ |a i - a j| + 2 * R by positivity)]
  change _ ≤ overlapSum a ∧ overlapSum a ≤ _
  unfold overlapSum
  have hdiag (i : Fin m) : Real.exp (-(a i - a i) ^ 2 / 4) = 1 := by simp
  have hsplit (i : Fin m) :
      (∑ j, Real.exp (-(a i - a j) ^ 2 / 4)) =
        (∑ j ∈ Finset.univ.erase i, Real.exp (-(a i - a j) ^ 2 / 4)) + 1 := by
    rw [← hdiag i, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hlo (i : Fin m) : 1 ≤ ∑ j, Real.exp (-(a i - a j) ^ 2 / 4) := by
    rw [hsplit]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hhi (i : Fin m) : (∑ j, Real.exp (-(a i - a j) ^ 2 / 4)) ≤ 2 := by
    rw [hsplit]
    have h := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j hj =>
      hoff i j (Finset.mem_erase.mp hj).1.symm)
    have hcap : (∑ _j ∈ Finset.univ.erase i, (m : ℝ)⁻¹) ≤ 1 := by
      calc
        _ ≤ ∑ _j : Fin m, (m : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by positivity)
        _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hm'.ne']
    linarith [h.trans hcap]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlo i)
  · simpa [mul_comm, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hhi i)

private theorem sym2_card_ge {m : ℕ} :
    (m : ℝ) ^ 2 / 2 ≤ (Fintype.card (Sym2 (Fin m)) : ℝ) := by
  have h : 2 * Fintype.card (Sym2 (Fin m)) = m * (m + 1) := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (m+1) m]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have hle : m ^ 2 ≤ Fintype.card (Sym2 (Fin m)) * 2 := by
    rw [mul_comm, h, pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast hle)

private theorem packet_profile_formula {m : ℕ} (a : Fin m → ℝ) (r : ℝ) (z : ℝ × ℝ) :
    (wigner (pureKernel (packetSum a r)) z).re =
      r ^ 2 * ∑ i, ∑ j, interference ((a i + a j) / 2) (a i - a j) z := by
  unfold packetSum
  rw [wigner_packet_sum, ← Complex.ofReal_pow, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    re_wigner_cross]

private theorem interference_integral (c d : ℝ) :
    (∫ z, interference c d z) = Real.exp (-d ^ 2 / 4) := by
  unfold interference
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_mul (fun x => Real.pi⁻¹ * gauss (x - c))
    (fun p => gauss p * Real.cos (d * p)), integral_const_mul, integral_gauss_cos]
  have h := integral_add_right_eq_self (μ := volume) gauss (-c)
  simp only [← sub_eq_add_neg] at h
  rw [h, gauss_integral]
  have hg : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := by
    rw [← sq, Real.sq_sqrt Real.pi_pos.le]
  rw [mul_assoc, ← mul_assoc (Real.sqrt Real.pi), hg, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- The signed Wigner mass equals the square of the actual position-space vector norm. -/
theorem packet_wigner_integral {m : ℕ} (a : Fin m → ℝ) (r : ℝ) :
    (∫ z, (wigner (pureKernel (packetSum a r)) z).re) = ‖packetSumVector a r‖ ^ 2 := by
  simp_rw [packet_profile_formula]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => interference_integrable _ _), norm_sq_packetSumVector]
  simp_rw [integral_finsetSum Finset.univ fun j _ => interference_integrable _ _,
    interference_integral]
  rfl

private theorem crossWigner_product_integral (a b c d : ℝ) :
    Integrable (fun z => wigner (crossKernel a b) z * wigner (crossKernel c d) z) ∧
    (∫ z, wigner (crossKernel a b) z * wigner (crossKernel c d) z) =
      ((Real.exp (-(a - d) ^ 2 / 4) * Real.exp (-(b - c) ^ 2 / 4) /
        (2 * Real.pi) : ℝ) : ℂ) := by
  let center := (a + b + c + d) / 4
  let freq := b - a + (d - c)
  let h (q : ℝ) : ℂ := Real.exp (-2 * (q - center) ^ 2)
  let j (p : ℝ) : ℂ := Complex.exp (Complex.I * (freq : ℂ) * p) *
    (Real.exp (-2 * p ^ 2) : ℂ)
  let C : ℂ := (Real.pi⁻¹ ^ 2 * Real.exp (-(a + b - c - d) ^ 2 / 8) : ℝ)
  have hprod (z : ℝ × ℝ) :
      wigner (crossKernel a b) z * wigner (crossKernel c d) z = C * h z.1 * j z.2 := by
    rw [wigner_crossKernel, wigner_crossKernel]
    have hq : -(z.1 - (a + b) / 2) ^ 2 - z.2 ^ 2 +
        (-(z.1 - (c + d) / 2) ^ 2 - z.2 ^ 2) =
        -(a + b - c - d) ^ 2 / 8 + (-2 * (z.1 - center) ^ 2 + -2 * z.2 ^ 2) := by
      dsimp [center]
      ring
    have hp : -Complex.I * (z.2 : ℂ) * ((a - b : ℝ) : ℂ) +
        -Complex.I * (z.2 : ℂ) * ((c - d : ℝ) : ℂ) =
        Complex.I * (freq : ℂ) * z.2 := by
      dsimp [freq]
      push_cast
      ring
    simp only [C, h, j, Complex.ofReal_mul, Complex.ofReal_pow]
    calc
      _ = ((Real.pi⁻¹) ^ 2 * Real.exp (-(z.1 - (a + b) / 2) ^ 2 - z.2 ^ 2 +
          (-(z.1 - (c + d) / 2) ^ 2 - z.2 ^ 2)) : ℝ) *
          Complex.exp (-Complex.I * (z.2 : ℂ) * ((a - b : ℝ) : ℂ) +
            -Complex.I * (z.2 : ℂ) * ((c - d : ℝ) : ℂ)) := by
        simp only [Real.exp_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
      _ = _ := by
        simp only [hq, hp, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
  have HB : (0 : ℝ) < 2 := by norm_num
  have hh : Integrable h := by
    apply Integrable.ofReal
    simp only [sub_eq_add_neg]
    exact (integrable_exp_neg_mul_sq HB).comp_add_right (-center)
  have hj : Integrable j := by
    refine (integrable_exp_neg_mul_sq HB).mono' (by unfold j; fun_prop) ?_
    filter_upwards with p
    have he : Complex.I * (freq : ℂ) * (p : ℂ) = ((freq * p : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    unfold j
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  simp_rw [hprod]
  constructor
  · rw [Measure.volume_eq_prod ℝ ℝ]
    exact (hh.const_mul _).mul_prod hj
  · rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_mul (fun q => C * h q) j, integral_const_mul]
    have hei := integral_add_right_eq_self (μ := volume)
      (fun q : ℝ => (Real.exp (-2 * q ^ 2) : ℂ)) (-center)
    change (∫ q, (Real.exp (-2 * (q + -center) ^ 2) : ℂ)) = _ at hei
    simp only [← sub_eq_add_neg] at hei
    rw [show (∫ q, h q) = _ from hei, integral_complex_ofReal, integral_gaussian]
    rw [show (∫ p, j p) = _ from gaussian_fourier HB freq]
    have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2) = Real.pi / 2 := by
      rw [← sq, Real.sq_sqrt (by positivity)]
    have hex : -(a + b - c - d) ^ 2 / 8 + -freq ^ 2 / (4 * 2) =
        -(a - d) ^ 2 / 4 + -(b - c) ^ 2 / 4 := by
      dsimp [freq]
      ring
    unfold C
    norm_cast
    calc
      _ = Real.pi⁻¹ ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) *
          Real.exp (-(a + b - c - d) ^ 2 / 8 + -freq ^ 2 / (4 * 2)) := by
        rw [Real.exp_add]
        ring_nf
      _ = _ := by
        rw [hsq, hex, Real.exp_add]
        field_simp

/-- The packet Wigner square integral uses the purity constant of the source convention. -/
theorem packet_wigner_square_integral {m : ℕ} (a : Fin m → ℝ) (r : ℝ) :
    (∫ z, ((wigner (pureKernel (packetSum a r)) z).re) ^ 2) =
      ‖packetSumVector a r‖ ^ 4 / (2 * Real.pi) := by
  classical
  let W (i j : Fin m) (z : ℝ × ℝ) := wigner (crossKernel (a i) (a j)) z
  let G (i j : Fin m) : ℝ := Real.exp (-(a i - a j) ^ 2 / 4)
  have hW (z : ℝ × ℝ) :
      (((wigner (pureKernel (packetSum a r)) z).re ^ 2 : ℝ) : ℂ) =
        (r : ℂ) ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, W i j z * W k l z := by
    unfold packetSum
    rw [Complex.ofReal_pow, wigner_packet_sum_real a r z, wigner_packet_sum]
    rw [mul_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]
    congr 1
    rw [pow_two (∑ i, ∑ j, W i j z)]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hW]
  have hi (i j k l : Fin m) : Integrable (fun z => W i j z * W k l z) :=
    (crossWigner_product_integral (a i) (a j) (a k) (a l)).1
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hi i j k l)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi _ j k l),
    integral_finsetSum Finset.univ (fun k _ => integrable_finsetSum _ fun l _ => hi _ _ k l),
    integral_finsetSum Finset.univ (fun l _ => hi _ _ _ l)]
  have heft (i j k l : Fin m) :
      (∫ z, W i j z * W k l z) = ((G i l * G j k / (2 * Real.pi) : ℝ) : ℂ) :=
    (crossWigner_product_integral (a i) (a j) (a k) (a l)).2
  simp_rw [heft, ← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hsum : (∑ i, ∑ j, ∑ k, ∑ l, G i l * G j k / (2 * Real.pi)) =
      (∑ i, ∑ j, G i j) ^ 2 / (2 * Real.pi) := by
    simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, ← pow_two]
  rw [hsum, show ‖packetSumVector a r‖ ^ 4 = (‖packetSumVector a r‖ ^ 2) ^ 2 by ring,
    norm_sq_packetSumVector, mul_pow]
  change r ^ 4 * (overlapSum a ^ 2 / (2 * Real.pi)) =
    (r ^ 2) ^ 2 * overlapSum a ^ 2 / (2 * Real.pi)
  ring

private theorem interference_schwartz (c d : ℝ) :
    ∃ f : 𝓢(ℝ × ℝ, ℝ), ∀ z, f z = interference c d z := by
  let V := WithLp 2 (ℝ × ℝ)
  let e : (ℝ × ℝ) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let s : V ≃L[ℝ] V :=
    (LinearEquiv.smulOfNeZero ℝ V (Real.sqrt 2) (by positivity)).toContinuousLinearEquiv
  obtain ⟨g, hg⟩ := GaussianSchwartz.exists_gaussian_schwartz V
  let tr (z : ℝ × ℝ) := z - (c, 0)
  have htr : tr.HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasTemperateGrowth.sub
      (Function.HasTemperateGrowth.const _)
  have hanti : AntilipschitzWith 1 tr := by
    apply Isometry.antilipschitzWith
    intro x y
    simp only [edist_dist, dist_eq_norm, tr, sub_sub_sub_cancel_right]
  let b := SchwartzMap.compCLMOfAntilipschitz ℝ htr hanti
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (e.trans s) g)
  let p : (ℝ × ℝ) →L[ℝ] ℝ := d • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hp : (fun z => Real.cos (p z)).HasTemperateGrowth :=
    Real.hasTemperateGrowth_cos.comp p.hasTemperateGrowth
  refine ⟨Real.pi⁻¹ • SchwartzMap.smulLeftCLM ℝ (fun z => Real.cos (p z)) b, fun z => ?_⟩
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hp]
  have hb : b z = Real.exp (-(z.1 - c) ^ 2 - z.2 ^ 2) := by
    change g (s (e (tr z))) = _
    rw [hg, WithLp.prod_norm_sq_eq_of_L2]
    change Real.exp (-2⁻¹ * (‖Real.sqrt 2 * (z.1 - c)‖ ^ 2 +
      ‖Real.sqrt 2 * (z.2 - 0)‖ ^ 2)) = _
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      sub_zero]
    congr 1
    ring
  rw [hb, sub_eq_add_neg, Real.exp_add]
  have hcoord : p z = d * z.2 := rfl
  rw [hcoord]
  simp only [interference, gauss, smul_eq_mul]
  ring

/-- The real packet Wigner function is a Schwartz profile in the two phase-space coordinates. -/
theorem packet_wigner_schwartz {m : ℕ} (a : Fin m → ℝ) (r : ℝ) :
    ∃ f : 𝓢(ℝ × ℝ, ℝ), ∀ z, f z = (wigner (pureKernel (packetSum a r)) z).re := by
  choose f hf using fun i j : Fin m => interference_schwartz ((a i + a j) / 2) (a i - a j)
  refine ⟨r ^ 2 • ∑ i, ∑ j, f i j, fun z => ?_⟩
  simp [packet_profile_formula, hf, smul_eq_mul]

/-- Normalized Gaussian superpositions in one-mode position space have unbounded absolute
Wigner mass. Both the wavefunction and its Wigner transform are given by actual integrals. -/
theorem packet_wigner_mass_unbounded (M : ℝ) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (r : ℝ),
      ‖packetSumVector a r‖ = 1 ∧
      Integrable (fun z => (wigner (pureKernel (packetSum a r)) z).re) ∧
      M < ∫ z, |(wigner (pureKernel (packetSum a r)) z).re| := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * (|M| + 1))
  have hm' : (0 : ℝ) < m := lt_trans (by positivity) hm
  obtain ⟨L, hL⟩ :=
    (tails_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  let R := max (2 * (L : ℝ)) ((m : ℝ) + 1) + 1
  have hRL : 2 * (L : ℝ) < R := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hRm : (m : ℝ) + 1 < R := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  have hRp : 0 < R := by linarith
  let a (i : Fin m) := 2 * R * ((3 ^ i.val : ℕ) : ℝ)
  let c (s : Sym2 (Fin m)) := R * (midpointCode s : ℝ)
  have hc (i j : Fin m) : c s(i, j) = (a i + a j) / 2 := by
    change R * (((3 ^ i.val + 3 ^ j.val : ℕ)) : ℝ) = _
    push_cast
    dsimp [a]
    push_cast
    ring
  have hd : Pairwise (Disjoint on fun s => positionStrip (c s) L) := by
    apply disjoint_positionStrips
    intro i j hij
    change _ < |R * (midpointCode i : ℝ) - R * (midpointCode j : ℝ)|
    rw [← mul_sub, abs_mul, abs_of_pos hRp]
    exact hRL.trans_le (le_mul_of_one_le_right hRp.le
      (abs_cast_sub_ge_one (midpointCode_injective.ne hij)))
  have hmass := profile_mass_lower a c hc L hd hL.le
  have hD := overlapSum_bounds (by exact_mod_cast hm') R hRm
  change (m : ℝ) ≤ overlapSum a ∧ overlapSum a ≤ 2 * m at hD
  let D := overlapSum a
  have hDp : 0 < D := hm'.trans_le hD.1
  let r := (Real.sqrt D)⁻¹
  have hr : r ^ 2 = D⁻¹ := by
    rw [show r = (Real.sqrt D)⁻¹ from rfl, inv_pow, Real.sq_sqrt hDp.le]
  refine ⟨m, a, r, ?_, ?_, ?_⟩
  · have hn := norm_sq_packetSumVector a r
    rw [hr, inv_mul_cancel₀ hDp.ne'] at hn
    nlinarith [norm_nonneg (packetSumVector a r)]
  · simp_rw [packet_profile_formula]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      interference_integrable _ _).const_mul _
  · simp_rw [packet_profile_formula, abs_mul, abs_of_nonneg (sq_nonneg r)]
    rw [integral_const_mul, hr, inv_mul_eq_div, lt_div_iff₀ hDp]
    have hl := (div_le_div_of_nonneg_right (sym2_card_ge (m := m))
      (by norm_num : (0 : ℝ) ≤ 2)).trans hmass
    simp_rw [← Real.norm_eq_abs]
    have hlarge : M * D < (m : ℝ) ^ 2 / 2 / 2 := by
      calc
        _ ≤ |M| * (2 * m) :=
          mul_le_mul (le_abs_self M) hD.2 hDp.le (abs_nonneg _)
        _ < _ := by
          have hh := mul_lt_mul_of_pos_right hm hm'
          nlinarith [hh]
    exact hlarge.trans_le hl

end D5.S3.Quantum.Analysis.Wigner
