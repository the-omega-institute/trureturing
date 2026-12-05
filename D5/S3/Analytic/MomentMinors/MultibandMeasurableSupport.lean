/- GID: D5/S3/Analytic/MomentMinors/MultibandMeasurableSupport
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/MultibandMeasurableSupport
   mirror-E: none(waiver:multiband-measurable-support)
   anchors: []
   utility: none
   digest: Null period overlaps characterize uniform finite multiband probe reduction. -/
import Batteries.Tactic.OpenPrivate
import D5.S3.Analytic.MomentMinors.MultibandProbePositivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Measurable supports for finite multiband probe reduction -/

namespace D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport

open MeasureTheory Matrix Set
open scoped BigOperators ComplexConjugate ComplexOrder
open D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
open D5.S3.Analytic.MomentMinors.MultibandProbePositivity
open private fiber_pair_nonnegative gram_hermitian gram_quadratic_form from
  D5.S3.Analytic.MomentMinors.MultibandProbePositivity

noncomputable section

private theorem integral_period_eq (L : ℝ) (hL : 0 < L) (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ x, g x) = ∫ x in Ioc 0 L, ∑' j : ℤ, g (x + (j : ℝ) * L) := by
  let e : ℤ ≃ AddSubgroup.zmultiples L :=
    Equiv.ofBijective (Set.codRestrict (fun j : ℤ => j • L)
      (AddSubgroup.zmultiples L) (fun j => ⟨j, rfl⟩))
      (Equiv.ofInjective (fun j : ℤ => j • L) (zsmul_left_strictMono hL).injective).bijective
  have hdom := isAddFundamentalDomain_Ioc hL (0 : ℝ) volume
  have htotal := hdom.integral_eq_tsum'' g hg
  rw [← e.tsum_eq] at htotal
  have htotal' :
      (∫ x, g x) = ∑' j : ℤ, ∫ x in Ioc 0 L, g (x + (j : ℝ) * L) := by
    simp only [zero_add] at htotal
    change (∫ x, g x) = ∑' j : ℤ, ∫ x in Ioc 0 L, g (j • L + x) at htotal
    simpa only [zsmul_eq_mul, add_comm] using htotal
  have habs := hdom.lintegral_eq_tsum'' (fun x => ‖g x‖ₑ)
  rw [← e.tsum_eq] at habs
  have habs' :
      (∫⁻ x, ‖g x‖ₑ) = ∑' j : ℤ, ∫⁻ x in Ioc 0 L, ‖g (x + (j : ℝ) * L)‖ₑ := by
    simp only [zero_add] at habs
    change (∫⁻ x, ‖g x‖ₑ) = ∑' j : ℤ, ∫⁻ x in Ioc 0 L, ‖g (j • L + x)‖ₑ at habs
    simpa only [zsmul_eq_mul, add_comm] using habs
  rw [htotal']
  symm
  apply integral_tsum
  · intro j
    have hpres := measurePreserving_add_right volume ((j : ℝ) * L)
    exact (hpres.integrable_comp_of_integrable hg).integrableOn.1
  · rw [← habs']
    exact hg.2.ne

private theorem ae_probe_pair {L : ℝ} {S : Set ℝ} {u : ℝ → ℂ}
    (hsupp : ∀ᵐ x : ℝ, x ∉ S → u x = 0)
    (hSep : ∀ k : ℤ, k ≠ 0 → volume {x | x ∈ S ∧ x + (k : ℝ) * L ∈ S} = 0)
    {n : ℕ} (t : Fin n → ℝ) :
    ∀ᵐ x : ℝ, ∀ (i : Fin n) (j k : ℤ), j ≠ k →
      u (x + t i + (j : ℝ) * L) = 0 ∨ u (x + t i + (k : ℝ) * L) = 0 := by
  have hpair (d : ℤ) (hd : d ≠ 0) :
      ∀ᵐ x : ℝ, u x = 0 ∨ u (x + (d : ℝ) * L) = 0 := by
    have hexcl : ∀ᵐ x : ℝ, ¬ (x ∈ S ∧ x + (d : ℝ) * L ∈ S) := by
      rw [ae_iff]
      simpa only [not_not] using hSep d hd
    have hs' := (measurePreserving_add_right volume ((d : ℝ) * L)).quasiMeasurePreserving.ae hsupp
    filter_upwards [hsupp, hs', hexcl] with x h₁ h₂ h₃
    by_contra hx
    push Not at hx
    exact h₃ ⟨not_not.mp (mt h₁ hx.1), not_not.mp (mt h₂ hx.2)⟩
  simp only [ae_all_iff]
  intro i j k hjk
  have hdiff : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
  have hcomp :=
    (measurePreserving_add_right volume (t i + (j : ℝ) * L)).quasiMeasurePreserving.ae
      (hpair (k - j) hdiff)
  filter_upwards [hcomp] with x hx
  have hshift :
    x + (t i + (j : ℝ) * L) + ((k - j : ℤ) : ℝ) * L =
      x + t i + (k : ℝ) * L := by push_cast; ring
  rw [hshift, ← add_assoc] at hx
  exact hx

private theorem finite_probe_fiber {n : ℕ} {u : ℝ → ℂ} {L x : ℝ}
    (t : Fin n → ℝ) (c : Fin n → ℂ)
    (hpair : ∀ (i : Fin n) (j k : ℤ), j ≠ k →
      u (x + t i + (j : ℝ) * L) = 0 ∨ u (x + t i + (k : ℝ) * L) = 0) :
    ∃ s : Finset ℤ, s.card ≤ n ∧
      ∀ j ∉ s, probeSum u t c (x + (j : ℝ) * L) = 0 := by
  classical
  let active (i : Fin n) := ∃ j : ℤ, u (x + t i + (j : ℝ) * L) ≠ 0
  let site (i : Fin n) : ℤ := if h : active i then Classical.choose h else 0
  let s : Finset ℤ := Finset.univ.image site
  refine ⟨s, Finset.card_image_le.trans (by simp), ?_⟩
  intro j hj
  unfold probeSum
  apply Finset.sum_eq_zero
  intro i _
  rw [add_right_comm x]
  suffices u (x + t i + (j : ℝ) * L) = 0 by simp [this]
  by_contra h
  have hi : active i := ⟨j, h⟩
  have hsite : u (x + t i + (site i : ℝ) * L) ≠ 0 := by
    simpa only [site, dite_eq_left hi] using Classical.choose_spec hi
  have hsame : j = site i := by
    by_contra hne
    exact (hpair i j (site i) hne).elim h hsite
  exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hsame.symm⟩)

private theorem periodic_nonnegative_orbit {n : ℕ} (hn : 0 < n) (q : ℕ) (a : ℤ → ℂ)
    (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (h : ∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
      (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
      (sectionMatrix a p).PosSemidef)
    {L : ℝ} (hL : 0 < L) {S : Set ℝ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hsupp : ∀ᵐ x : ℝ, x ∉ S → u x = 0)
    (hSep : ∀ k : ℤ, k ≠ 0 → volume {x | x ∈ S ∧ x + (k : ℝ) * L ∈ S} = 0)
    (t : Fin n → ℝ) (c : Fin n → ℂ) :
    0 ≤ ∫ x : ℝ, ((conj (probeSum u t c x)) *
      ∑ l ∈ Finset.Icc (-(q : ℤ)) q, a l * probeSum u t c (x - (l : ℝ) * L)).re := by
  classical
  let F := probeSum u t c
  let Q := Finset.Icc (-(q : ℤ)) q
  let g : ℝ → ℝ := fun x => (conj (F x) * ∑ l ∈ Q, a l * F (x - (l : ℝ) * L)).re
  have hLp : MemLp F 2 volume := memLp_probeSum hu t c
  have hInt (l : ℤ) : Integrable (fun x : ℝ => a l * (conj (F x) * F (x - (l : ℝ) * L))) := by
    have hh := (integrable_probe_pair hLp (memLp_translate hLp (-(l : ℝ) * L))).const_mul (a l)
    simpa only [sub_eq_add_neg, neg_mul] using hh
  have hg : Integrable g := by
    have hh := (integrable_finsetSum Q (fun l _ => hInt l)).re
    convert hh using 1
    ext x
    simp only [g, Finset.mul_sum, RCLike.re_to_complex]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  change 0 ≤ ∫ x, g x
  rw [integral_period_eq L hL g hg]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (ae_probe_pair hsupp hSep t)] with x hx
  obtain ⟨s, hs, hsz⟩ := finite_probe_fiber t c hx
  let z : ℤ → ℂ := fun j => F (x + (j : ℝ) * L)
  have hz (j : ℤ) (hj : j ∉ s) : z j = 0 := hsz j hj
  have hgzero (j : ℤ) (hj : j ∉ s) : g (x + (j : ℝ) * L) = 0 := by
    simp [g, show F (x + (j : ℝ) * L) = 0 from hz j hj]
  rw [tsum_eq_sum (s := s) hgzero]
  have hlocal := fiber_pair_nonnegative q hn a ha h s hs z hz
  convert hlocal using 1
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hshift (l : ℤ) : x + (m : ℝ) * L - (l : ℝ) * L = x + ((m - l : ℤ) : ℝ) * L := by
    push_cast
    ring
  simp only [g, z, Q, hshift]

private theorem integer_lag_of_orbit_disjoint {u : ℝ → ℂ} (hU : 0 < normalization u)
    {L : ℝ} {S : Set ℝ}
    (hsupp : ∀ᵐ x : ℝ, x ∉ S → u x = 0)
    (hSep : ∀ k : ℤ, k ≠ 0 → volume {x | x ∈ S ∧ x + (k : ℝ) * L ∈ S} = 0)
    (q : ℕ) (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0) {n : ℕ}
    (m : Fin n → ℤ) : gram u L q a (fun i => (m i : ℝ) * L) = sectionMatrix a m := by
  have hcorr (k : ℤ) (hk : k ≠ 0) : correlation u ((k : ℝ) * L) = 0 := by
    unfold correlation
    calc
      (∫ x : ℝ, conj (u x) * u (x + (k : ℝ) * L)) = ∫ _ : ℝ, (0 : ℂ) := by
        apply integral_congr_ae
        filter_upwards [ae_probe_pair hsupp hSep (fun _ : Fin 1 => 0)] with x hx
        have h := hx 0 0 k (Ne.symm hk)
        simp only [add_zero, Int.cast_zero, zero_mul] at h
        rcases h with h | h <;> simp [h]
      _ = 0 := integral_zero _ _
  ext i j
  let d := m j - m i
  change kernel u L q a ((m j : ℝ) * L - (m i : ℝ) * L) = a d
  have hN : (normalization u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.ne'
  have hlag (l : ℤ) : (m j : ℝ) * L - (m i : ℝ) * L - (l : ℝ) * L =
      ((d - l : ℤ) : ℝ) * L := by
    dsimp [d]
    push_cast
    ring
  unfold kernel
  simp_rw [hlag]
  rw [Finset.sum_eq_single d]
  · simp [correlation_zero, hN]
  · intro l _ hl
    rw [hcorr (d - l) (sub_ne_zero.mpr hl.symm), mul_zero]
  · intro hd
    have hd' : (q : ℤ) < |d| := by
      by_contra! h
      exact hd (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ha d hd', zero_mul]

private theorem all_probes_posSemidef_iff_bounded_patterns_of_orbit_disjoint {n : ℕ} (hn : 0 < n)
    {u : ℝ → ℂ} (hu : MemLp u 2 volume) (hU : 0 < normalization u)
    {L : ℝ} (hL : 0 < L) {S : Set ℝ}
    (hsupp : ∀ᵐ x : ℝ, x ∉ S → u x = 0)
    (hSep : ∀ k : ℤ, k ≠ 0 → volume {x | x ∈ S ∧ x + (k : ℝ) * L ∈ S} = 0)
    (q : ℕ) (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (hconj : ∀ j, a (-j) = conj (a j)) :
    (∀ t : Fin n → ℝ, (gram u L q a t).PosSemidef) ↔
      (∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
        (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
        (sectionMatrix a p).PosSemidef) := by
  constructor
  · intro h p _ _ _
    rw [← integer_lag_of_orbit_disjoint hU hsupp hSep q a ha p]
    exact h _
  · intro h t
    let Q := Finset.Icc (-(q : ℤ)) q
    have hH := gram_hermitian u L q a hconj t
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun c => ?_
    change 0 ≤ readout (gram u L q a t) c
    refine Complex.nonneg_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self c).symm⟩
    rw [gram_quadratic_form hu, Complex.div_ofReal_re]
    apply div_nonneg _ hU.le
    let F := probeSum u t c
    have hFp := memLp_probeSum hu t c
    have hInt (l : ℤ) : Integrable (fun x : ℝ => a l * (conj (F x) * F (x - (l : ℝ) * L))) := by
      have hh := (integrable_probe_pair hFp (memLp_translate hFp (-(l : ℝ) * L))).const_mul (a l)
      simpa only [sub_eq_add_neg, neg_mul] using hh
    have hFn : Integrable (fun x : ℝ => conj (F x) * ∑ l ∈ Q, a l * F (x - (l : ℝ) * L)) := by
      simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (conj (F _)), mul_assoc]
      exact integrable_finsetSum Q fun l _ => hInt l
    have hRe := integral_re hFn
    simp only [RCLike.re_to_complex] at hRe
    rw [← hRe]
    exact periodic_nonnegative_orbit hn q a ha h hL hu hsupp hSep t c

private theorem localized_overlap {S : Set ℝ} (hS : NullMeasurableSet S volume) {h : ℝ} (hh : 0 < h)
    (hOverlap : volume {x | x ∈ S ∧ x + h ∈ S} ≠ 0) :
    ∃ (b : ℝ) (E : Set ℝ), MeasurableSet E ∧ E ⊆ Ioc b (b + h / 2) ∧
      volume E ≠ 0 ∧ volume E ≠ ⊤ ∧
      (∀ᵐ x : ℝ, x ∈ E → x ∈ S ∧ x + h ∈ S) := by
  classical
  let R : Set ℝ := {x | x ∈ S ∧ x + h ∈ S}
  let d : ℝ := h / 2
  have hd : 0 < d := half_pos hh
  let I : ℤ → Set ℝ := fun j => Ioc (j • d) ((j + 1) • d)
  have hcover : R = ⋃ j, R ∩ I j := by
    rw [← inter_iUnion]
    change R = R ∩ ⋃ j : ℤ, Ioc (j • d) ((j + 1) • d)
    rw [iUnion_Ioc_zsmul hd, inter_univ]
  obtain ⟨j, hj⟩ : ∃ j, volume (R ∩ I j) ≠ 0 := by
    by_contra! hx
    exact hOverlap (show volume R = 0 from hcover ▸ measure_iUnion_null hx)
  let b := j • d
  have hI : I j = Ioc b (b + d) := by simp [I, b, add_mul]
  have hR : NullMeasurableSet R volume :=
    hS.inter (hS.preimage (measurePreserving_add_right volume h).quasiMeasurePreserving)
  have hIj : MeasurableSet (I j) := measurableSet_Ioc
  let E := toMeasurable volume (R ∩ I j) ∩ I j
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).inter hIj
  have hEq : E =ᵐ[volume] R ∩ I j := by
    have hv := (hR.inter hIj.nullMeasurableSet).toMeasurable_ae_eq
    filter_upwards [hv] with x hx
    apply propext
    change (x ∈ toMeasurable volume (R ∩ I j) ∧ x ∈ I j) ↔ x ∈ R ∩ I j
    change (x ∈ toMeasurable volume (R ∩ I j)) = (x ∈ R ∩ I j) at hx
    rw [hx]
    exact ⟨And.left, fun h => ⟨h, h.2⟩⟩
  have hlt : volume (I j) ≠ ⊤ := by
    rw [hI, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  refine ⟨b, E, hE, hI ▸ inter_subset_right, ?_, ?_, ?_⟩
  · rwa [measure_congr hEq]
  · exact ne_top_of_le_ne_top hlt (measure_mono inter_subset_right)
  · filter_upwards [hEq] with x hx hmem
    exact (hx.mp hmem).1

private def signedIndicators (E : Set ℝ) (h : ℝ) (x : ℝ) : ℂ :=
  E.indicator (fun _ => 1) x - E.indicator (fun _ => 1) (x - h)

private theorem signed_indicator_correlations {E : Set ℝ} (hE : MeasurableSet E)
    (hEfin : volume E ≠ ⊤) {b h : ℝ} (hh : 0 < h) (hsub : E ⊆ Ioc b (b + h / 2)) :
    correlation (signedIndicators E h) 0 = ((2 * (volume E).toReal : ℝ) : ℂ) ∧
      correlation (signedIndicators E h) h = -((volume E).toReal : ℂ) ∧
      correlation (signedIndicators E h) (h + h) = 0 := by
  let v : ℝ → ℂ := E.indicator (fun _ => 1)
  have hInt : Integrable v := by
    apply (integrable_indicator_iff hE).2
    exact integrableOn_const hEfin
  have hV : (∫ x, v x) = ((volume E).toReal : ℂ) := by
    change (∫ x, E.indicator (fun _ : ℝ => (1 : ℂ)) x) = _
    rw [integral_indicator hE, setIntegral_const]
    simp [measureReal_def]
  have hIntTranslate : Integrable (fun x => v (x - h)) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right volume (-h)).integrable_comp_of_integrable hInt
  have hVTranslate : (∫ x, v (x - h)) = ∫ x, v x := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) v (-h)
  have h0 (x : ℝ) : conj (signedIndicators E h x) * signedIndicators E h (x + 0) =
      v x + v (x - h) := by
    by_cases h1 : x ∈ E
    · have h2 : x - h ∉ E := fun h' => by linarith [(hsub h1).2, (hsub h').1]
      simp [signedIndicators, v, h1, h2]
    · by_cases h2 : x - h ∈ E <;> simp [signedIndicators, v, h1, h2]
  have h1 (x : ℝ) : conj (signedIndicators E h x) * signedIndicators E h (x + h) =
      -v x := by
    have heq : x + h - h = x := by ring
    by_cases hx : x ∈ E
    · have hm : x - h ∉ E := fun h' => by linarith [(hsub hx).2, (hsub h').1]
      have hp : x + h ∉ E := fun h' => by linarith [(hsub hx).1, (hsub h').2]
      simp [signedIndicators, v, heq, hx, hm, hp]
    · by_cases hm : x - h ∈ E
      · have hp : x + h ∉ E := fun h' => by linarith [(hsub hm).1, (hsub h').2]
        simp [signedIndicators, v, heq, hx, hm, hp]
      · simp [signedIndicators, v, heq, hx, hm]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [correlation, h0]
    rw [integral_add hInt hIntTranslate, hVTranslate, hV]
    push_cast
    ring
  · simp_rw [correlation, h1, integral_neg, hV]
  · have hsupp : ∀ᵐ x : ℝ, x ∉ Icc b (b + (h + h / 2)) →
        signedIndicators E h x = 0 := by
      apply Filter.Eventually.of_forall
      intro x hx
      have h0' : x ∉ E := fun h' => hx ⟨(hsub h').1.le, by linarith [(hsub h').2]⟩
      have h1' : x - h ∉ E := fun h' => hx ⟨by linarith [(hsub h').1], by linarith [(hsub h').2]⟩
      simp [signedIndicators, h0', h1']
    apply correlation_eq_zero_of_width hsupp
    rw [abs_of_pos (by positivity)]
    linarith

open Finset

private def threeSeparatedBands (q : ℕ) (j : ℤ) : ℂ :=
  if j = 0 ∨ j = (q : ℤ) ∨ j = -(q : ℤ) then 1 else 0

private theorem section_two_separated (q : ℕ) (p : Fin 2 → ℤ) (hp : StrictMono p) :
    (sectionMatrix (threeSeparatedBands q) p).PosSemidef := by
  have hgap : 0 < p 1 - p 0 := sub_pos.mpr (hp (show (0 : Fin 2) < 1 by decide))
  by_cases h : p 1 - p 0 = (q : ℤ)
  · have h' : p 0 - p 1 = -(q : ℤ) := by omega
    have hEq : sectionMatrix (threeSeparatedBands q) p =
        Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℂ)) (star (fun _ : Fin 2 => (1 : ℂ))) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sectionMatrix, threeSeparatedBands, Matrix.vecMulVec, h, h']
    rw [hEq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · have hpp : 0 < (p 1 - p 0) := hgap
    have h1 : p 1 - p 0 ≠ 0 := hpp.ne'
    have h2 : p 1 - p 0 ≠ -(q : ℤ) := by omega
    have h3 : p 0 - p 1 ≠ 0 := by omega
    have h4 : p 0 - p 1 ≠ (q : ℤ) := by omega
    have h5 : p 0 - p 1 ≠ -(q : ℤ) := by omega
    have hEq : sectionMatrix (threeSeparatedBands q) p =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sectionMatrix, threeSeparatedBands, h, h1, h2, h3, h4, h5]
    rw [hEq]
    exact Matrix.PosSemidef.one

private theorem kernel_three_separated (u : ℝ → ℂ) (L : ℝ) {q : ℕ} (hq : 0 < q) (s : ℝ) :
    kernel u L q (threeSeparatedBands q) s =
      (correlation u (s + (q : ℝ) * L) + correlation u s + correlation u (s - (q : ℝ) * L)) /
        (normalization u : ℂ) := by
  classical
  let J : Finset ℤ := {(-(q : ℤ)), 0, (q : ℤ)}
  have hs : J ⊆ Finset.Icc (-(q : ℤ)) (q : ℤ) := by
    intro j hj
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp
  have hz (j : ℤ) (_ : j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ)) (hj : j ∉ J) :
      threeSeparatedBands q j * correlation u (s - (j : ℝ) * L) = 0 := by
    have h : ¬ (j = 0 ∨ j = (q : ℤ) ∨ j = -(q : ℤ)) := by
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
      tauto
    simp [threeSeparatedBands, h]
  unfold kernel
  rw [← Finset.sum_subset hs hz]
  have hQ : (0 : ℤ) < q := by exact_mod_cast hq
  have hLeft : -(q : ℤ) ∉ ({0, (q : ℤ)} : Finset ℤ) := by simp; omega
  have hRight : (0 : ℤ) ≠ q := hQ.ne
  simp [J, Finset.sum_insert hLeft, Finset.sum_pair hRight, threeSeparatedBands,
    Int.cast_neg, sub_neg_eq_add, add_assoc]

private theorem signed_indicator_obstruction {E : Set ℝ} (hE : MeasurableSet E)
    (hEpos : volume E ≠ 0) (hEfin : volume E ≠ ⊤)
    {L b : ℝ} (hL : 0 < L) {q : ℕ} (hq : 0 < q)
    (hsub : E ⊆ Ioc b (b + ((q : ℝ) * L) / 2)) :
    let h := (q : ℝ) * L
    ¬ (gram (signedIndicators E h) L q (threeSeparatedBands q) ![0, h]).PosSemidef := by
  let h := (q : ℝ) * L
  let u := signedIndicators E h
  let v := (volume E).toReal
  have hh : 0 < h := mul_pos (by exact_mod_cast hq) hL
  have hv : 0 < v := ENNReal.toReal_pos hEpos hEfin
  have hVN : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  obtain ⟨hZero, hPos, hTwo⟩ := signed_indicator_correlations hE hEfin hh hsub
  change correlation u 0 = ((2 * v : ℝ) : ℂ) at hZero
  change correlation u h = -(v : ℂ) at hPos
  change correlation u (h + h) = 0 at hTwo
  have hnorm : normalization u = 2 * v := by
    rw [correlation_zero] at hZero
    exact Complex.ofReal_inj.mp hZero
  have hNeg : correlation u (-h) = -(v : ℂ) := by
    rw [correlation_neg, hPos]
    simp
  have hTwoNeg : correlation u (-h - h) = 0 := by
    rw [show -h - h = -(h + h) by ring, correlation_neg, hTwo]
    simp
  have hFormula (s : ℝ) : kernel u L q (threeSeparatedBands q) s =
      (correlation u (s + h) + correlation u s + correlation u (s - h)) /
        (normalization u : ℂ) := kernel_three_separated u L hq s
  have hz : kernel u L q (threeSeparatedBands q) 0 = 0 := by
    rw [hFormula, zero_add, zero_sub, hPos, hNeg, hZero, hnorm]
    push_cast
    have hsum : -(v : ℂ) + 2 * (v : ℂ) + -(v : ℂ) = 0 := by ring
    rw [hsum, zero_div]
  have hp : kernel u L q (threeSeparatedBands q) h = ((1 / 2 : ℝ) : ℂ) := by
    rw [hFormula, sub_self, hTwo, hPos, hZero, hnorm]
    push_cast
    field_simp
    ring
  have hm : kernel u L q (threeSeparatedBands q) (-h) = ((1 / 2 : ℝ) : ℂ) := by
    rw [hFormula, neg_add_cancel, hZero, hNeg, hTwoNeg, hnorm]
    push_cast
    field_simp
    ring
  change ¬ (gram u L q (threeSeparatedBands q) ![0, h]).PosSemidef
  intro hex
  have hGram : gram u L q (threeSeparatedBands q) ![0, h] =
      Matrix.of (fun i j : Fin 2 => if i = j then 0 else ((1 / 2 : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [MultibandProbePositivity.gram, hz, hp, hm, Matrix.of_apply]
  rw [hGram] at hex
  let w : Fin 2 → ℂ := ![1, -1]
  have hw := (Complex.nonneg_iff.mp (hex.dotProduct_mulVec_nonneg w)).1
  norm_num [dotProduct, Matrix.mulVec, w, Fin.sum_univ_two, Matrix.of_apply,
    Pi.star_apply, Complex.star_def, Complex.mul_re] at hw

/-- Essential disjointness of period translates characterizes the uniform finite-section test. -/
theorem uniform_bounded_patterns_iff_null_period_overlaps {L : ℝ} (hL : 0 < L)
    {S : Set ℝ} (hS : NullMeasurableSet S volume) :
    (∀ k : ℤ, k ≠ 0 → volume {x | x ∈ S ∧ x + (k : ℝ) * L ∈ S} = 0) ↔
      ∀ {n : ℕ} (hn : 0 < n) {u : ℝ → ℂ}, MemLp u 2 volume → 0 < normalization u →
        (∀ᵐ x : ℝ, x ∉ S → u x = 0) →
        ∀ (q : ℕ) (a : ℤ → ℂ), (∀ j, (q : ℤ) < |j| → a j = 0) →
          (∀ j, a (-j) = conj (a j)) →
          ((∀ t : Fin n → ℝ, (gram u L q a t).PosSemidef) ↔
            ∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
              (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
                (sectionMatrix a p).PosSemidef) := by
  constructor
  · intro hSep n hn u hu hU hsupp q a ha hconj
    exact all_probes_posSemidef_iff_bounded_patterns_of_orbit_disjoint
      hn hu hU hL hsupp hSep q a ha hconj
  · intro h k hk
    by_contra hbad
    let q := k.natAbs
    have hq : 0 < q := Int.natAbs_pos.mpr hk
    let hstep : ℝ := (q : ℝ) * L
    have hpos : 0 < hstep := mul_pos (by exact_mod_cast hq) hL
    have hO : volume {x | x ∈ S ∧ x + hstep ∈ S} ≠ 0 := by
      by_cases hnonneg : 0 ≤ k
      · have hqk : (q : ℝ) = (k : ℝ) := by
          have hInt : (q : ℤ) = k := Int.natAbs_of_nonneg hnonneg
          simpa only [Int.cast_natCast] using congrArg (fun j : ℤ => (j : ℝ)) hInt
        simpa only [hstep, hqk] using hbad
      · have hnat : (q : ℤ) = -k := by
          have hn := Int.natAbs_of_nonneg (show 0 ≤ -k by omega)
          rwa [Int.natAbs_neg] at hn
        have hqk : (q : ℝ) = -(k : ℝ) := by exact_mod_cast hnat
        let R : Set ℝ := {x | x ∈ S ∧ x + (k : ℝ) * L ∈ S}
        have hpres := measurePreserving_add_right volume hstep
        have hpres' := measurePreserving_add_right volume ((k : ℝ) * L)
        have hR : NullMeasurableSet R volume :=
          hS.inter (hS.preimage hpres'.quasiMeasurePreserving)
        have heq : (fun x : ℝ => x + hstep) ⁻¹' R = {x | x ∈ S ∧ x + hstep ∈ S} := by
          ext x
          change (x + hstep ∈ S ∧ x + hstep + (k : ℝ) * L ∈ S) ↔
            (x ∈ S ∧ x + hstep ∈ S)
          have hx : x + hstep + (k : ℝ) * L = x := by simp [hstep, hqk]
          rw [hx, and_comm]
        rw [← heq, hpres.measure_preimage hR]
        exact hbad
    obtain ⟨b, E, hE, hsub, hEpos, hEfin, hs⟩ := localized_overlap hS hpos hO
    let u := signedIndicators E hstep
    let a := threeSeparatedBands q
    have hu : MemLp u 2 volume := by
      apply MemLp.sub
      · exact memLp_indicator_const 2 hE.nullMeasurableSet 1 (.inr hEfin)
      · have hbase : MemLp (E.indicator (fun _ : ℝ => (1 : ℂ))) 2 volume :=
          memLp_indicator_const 2 hE.nullMeasurableSet 1 (.inr hEfin)
        simpa only [sub_eq_add_neg] using memLp_translate hbase (-hstep)
    have hU : 0 < normalization u := by
      have hz := (signed_indicator_correlations hE hEfin hpos hsub).1
      rw [correlation_zero] at hz
      change (normalization u : ℂ) = _ at hz
      rw [Complex.ofReal_inj.mp hz]
      exact mul_pos (by norm_num) (ENNReal.toReal_pos hEpos hEfin)
    have huS : ∀ᵐ x : ℝ, x ∉ S → u x = 0 := by
      have hm := (measurePreserving_add_right volume (-hstep)).quasiMeasurePreserving.ae hs
      filter_upwards [hs, hm] with x hx hy hxs
      have hE₁ : x ∉ E := fun he => hxs (hx he).1
      have hshift : x + -hstep + hstep = x := by ring
      have hE₂ : x - hstep ∉ E := by
        intro he
        have hex : x + -hstep ∈ E := by simpa only [sub_eq_add_neg] using he
        have hout := (hy hex).2
        exact hxs (hshift ▸ hout)
      simp [u, signedIndicators, hE₁, hE₂]
    have ha (j : ℤ) (hj : (q : ℤ) < |j|) : a j = 0 := by
      unfold a threeSeparatedBands
      split_ifs with hcases
      · have hq0 : (0 : ℤ) ≤ q := by positivity
        rcases hcases with rfl | rfl | rfl <;>
          simp only [abs_zero, abs_neg, abs_of_nonneg hq0] at hj <;> omega
      · rfl
    have hac (j : ℤ) : a (-j) = conj (a j) := by
      have hneg : (-j = 0 ∨ -j = (q : ℤ) ∨ -j = -(q : ℤ)) ↔
          (j = 0 ∨ j = (q : ℤ) ∨ j = -(q : ℤ)) := by omega
      simp only [a, threeSeparatedBands, hneg]
      split_ifs <;> simp
    have hAll := (h (n := 2) (by decide) hu hU huS q a ha hac).2
      (fun p _ hp _ => section_two_separated q p hp)
    exact signed_indicator_obstruction hE hEpos hEfin hL hq hsub (hAll ![0, hstep])

end

end D5.S3.Analytic.MomentMinors.MultibandMeasurableSupport
