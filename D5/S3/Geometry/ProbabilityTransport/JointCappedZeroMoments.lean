/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: First-moment matching at cutoff zero for compact finite caps. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedPlateauMoments

open MeasureTheory Set
open scoped ENNReal NNReal
open CostTransport.JointCappedCompactDual CostTransport.JointCappedMeasureCutoff
open CostTransport.JointCappedPlateauMoments CostTransport.JointCappedTwoAtom

open CostTransport.JointCappedCutoffLoss

set_option autoImplicit false

namespace CostTransport.JointCappedZeroMoments

/-- The intersection criterion with a prescribed common mass and the original budget. -/
private theorem fixed_mass_moment_intersection {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m b top τ : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hm₀ : 0 ≤ m) (hmB : m ≤ B) (hτ : 0 ≤ τ) (hτm : τ = 0 ∨ m = B)
    (hstrict : (C : Measure ℝ).real {x | τ < (F top - b * top) - (F x - b * x)} ≤ m)
    (hclosed : m ≤ (C : Measure ℝ).real {x | τ ≤ (F top - b * top) - (F x - b * x)}) :
    let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
    let T := {x ∈ K | d x = 0}
    let Cs := (C : Measure ℝ).restrict {x | τ < d x}
    let Cp := (C : Measure ℝ).restrict {x | d x = τ}
    let r := m - Cs.real univ
    let s := ∫ x, x ∂Cs
    let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} v ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ (p.mass : ℝ) = m ∧ momentDefect p n = 0 ∧
        readoutDifference F p n = v) ↔ (Icc (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty) := by
  dsimp only
  let d := fun x : ℝ => (F top - b * top) - (F x - b * x)
  let T := {x ∈ K | d x = 0}
  let Cs := (C : Measure ℝ).restrict {x | τ < d x}
  let Cp := (C : Measure ℝ).restrict {x | d x = τ}
  let r := m - Cs.real univ
  let s := ∫ x, x ∂Cs
  let v := B * τ + ∫ x, max (d x - τ) 0 ∂(C : Measure ℝ)
  change ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
    AttainableIntegral Cp (fun x => x) r = Icc lo hi ∧ _ ∧
    ((∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧ (p.mass : ℝ) = m ∧ momentDefect p n = 0 ∧
      readoutDifference F p n = v) ↔ (Icc (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty)
  have hd : ContinuousOn d K := continuousOn_const.sub
    (hF.sub (continuousOn_const.mul continuous_id.continuousOn))
  have hclosedT : IsClosed T :=
    hd.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  have hT : IsCompact T := hK.of_isClosed_subset hclosedT (fun _ hx => hx.1)
  have hne : T.Nonempty := ⟨top, htopK, sub_self _⟩
  obtain ⟨l, u, hl, hu, hadd⟩ := exists_addition_Icc hT hne hm₀
  have iC : Integrable (fun x : ℝ => x) (C : Measure ℝ) :=
    supported_integrable hK continuous_id.continuousOn C suppC
  have hr : 0 ≤ r ∧ r ≤ Cp.real univ :=
    plateau_budget_bounds hK hd (C : Measure ℝ) suppC hstrict hclosed
  have iCp : Integrable (fun x : ℝ => x) Cp := iC.mono_measure Measure.restrict_le_self
  obtain ⟨lo, hi, hlohi, hremove⟩ := exists_attainable_integral_Icc Cp (f := fun x : ℝ => x) measurable_id iCp hr.1 hr.2
  have hhalf : (2 * B) / 2 = B := by ring
  have cert (p n : FiniteMeasure ℝ) (hpair : Feasible K C (2 * B) p n) :
      readoutDifference F p n - b * momentDefect p n = v ↔
        (∀ᵐ x ∂(p : Measure ℝ), d x = 0) ∧
        (τ = 0 ∨ (p.mass : ℝ) = B) ∧
        (n : Measure ℝ) {x | d x < τ} = 0 ∧
        ((C : Measure ℝ) - (n : Measure ℝ)) {x | τ < d x} = 0 := by
    simpa only [hhalf, d, v] using
      fixed_slope_eq_cutoff_cost_iff hK F hF C suppC (2 * B) b top τ htop hτ p n hpair
  have split (N : Measure ℝ) :
      (N ≤ (C : Measure ℝ) ∧ N {x | d x < τ} = 0 ∧
        ((C : Measure ℝ) - N) {x | τ < d x} = 0) ↔
        ∃ M : Measure ℝ, M ≤ Cp ∧ N = Cs + M :=
    cutoff_set_split_iff hK hd suppC τ
  have read_split (M : Measure ℝ) (hM : M ≤ Cp) :
      (Cs + M).real univ = Cs.real univ + M.real univ ∧
      (∫ x, x ∂(Cs + M)) = s + ∫ x, x ∂M :=
    mass_and_integral_split hM iC
  have make (p : FiniteMeasure ℝ) (hp : ∀ᵐ x ∂(p : Measure ℝ), x ∈ T)
      (hpm : (p.mass : ℝ) = m) (M : Measure ℝ) (hM : M ≤ Cp) (hm : M.real univ = r) :
      ∃ n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = v ∧
        (∫ x, x ∂(n : Measure ℝ)) = s + ∫ x, x ∂M := by
    obtain ⟨hn, hbelow, habove⟩ := (split (Cs + M)).mpr ⟨M, hM, rfl⟩
    let n : FiniteMeasure ℝ := ⟨Cs + M, isFiniteMeasure_of_le (C : Measure ℝ) hn⟩
    have hnm : (n.mass : ℝ) = m := by
      change (Cs + M).real univ = m
      rw [(read_split M hM).1, hm]
      dsimp [r]
      ring
    have same : p.mass = n.mass := by exact_mod_cast hpm.trans hnm.symm
    have hpair : Feasible K C (2 * B) p n :=
      ⟨hp.mono (fun _ hx => hx.1), hn, same, hpm.le.trans (hmB.trans_eq hhalf.symm)⟩
    exact ⟨n, hpair, (cert p n hpair).mpr
      ⟨hp.mono (fun _ hx => hx.2), hτm.imp_right (hpm.trans ·), hbelow, habove⟩, (read_split M hM).2⟩
  refine ⟨l, u, lo, hi, hl, hu, hlohi, hremove, ?_, ?_⟩
  · constructor
    · have hmem : m * l ∈ Icc (m * l) (m * u) :=
        ⟨le_rfl, mul_le_mul_of_nonneg_left (hu.2 hl.1) hm₀⟩
      rw [← hadd] at hmem
      obtain ⟨p, hp, hpm, _⟩ := hmem
      have hmem' : lo ∈ Icc lo hi := ⟨le_rfl, hlohi⟩
      rw [← hremove] at hmem'
      obtain ⟨M, hM, hm, _⟩ := hmem'
      obtain ⟨n, hf, hv, _⟩ := make p hp hpm M hM hm
      exact ⟨p, n, hf, hv⟩
    · rintro z ⟨p, n, hpair, rfl⟩
      have h := fixed_slope_le_certificate hK hF suppC htop hτ hpair
      simpa only [hhalf, v, d] using h
  · constructor
    · rintro ⟨p, n, hpair, hpm, hzero, hv⟩
      have hc := (cert p n hpair).mp (by rw [hzero, mul_zero, sub_zero, hv])
      have hnm : (n : Measure ℝ).real univ = m := by
        change (n.mass : ℝ) = m
        rw [← hpair.2.2.1, hpm]
      obtain ⟨M, hM, hn⟩ := (split (n : Measure ℝ)).mp ⟨hpair.2.1, hc.2.2⟩
      rw [hn, (read_split M hM).1] at hnm
      have hm : M.real univ = r := by dsimp [r]; linarith
      refine ⟨∫ x, x ∂(p : Measure ℝ), ?_, ?_⟩
      · rw [← hadd]
        exact ⟨p, hpair.1.and hc.1, hpm, rfl⟩
      · have hx : (∫ x, x ∂M) ∈ AttainableIntegral Cp (fun x => x) r := ⟨M, hM, hm, rfl⟩
        rw [hremove] at hx
        have heq : (∫ x, x ∂(p : Measure ℝ)) = s + ∫ x, x ∂M := by
          have heq' := sub_eq_zero.mp hzero
          rw [hn, (read_split M hM).2] at heq'
          exact heq'
        rw [heq]
        exact ⟨add_le_add_right hx.1 s, add_le_add_right hx.2 s⟩
    · rintro ⟨z, hzA, hzR⟩
      rw [← hadd] at hzA
      obtain ⟨p, hp, hpm, hpz⟩ := hzA
      have hx : z - s ∈ Icc lo hi := ⟨by linarith [hzR.1], by linarith [hzR.2]⟩
      rw [← hremove] at hx
      obtain ⟨M, hM, hm, hMz⟩ := hx
      obtain ⟨n, hpair, hv, hnz⟩ := make p hp hpm M hM hm
      have hzero : momentDefect p n = 0 := by
        unfold momentDefect
        rw [hpz, hnz, hMz]
        ring
      refine ⟨p, n, hpair, hpm, hzero, ?_⟩
      rwa [hzero, mul_zero, sub_zero] at hv

def gap (F : ℝ → ℝ) (b top x : ℝ) : ℝ :=
  (F top - b * top) - (F x - b * x)

def contactSet (K : Set ℝ) (F : ℝ → ℝ) (b top : ℝ) : Set ℝ :=
  {x ∈ K | gap F b top x = 0}

noncomputable def zeroCertificate (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (b top : ℝ) : ℝ :=
  ∫ x, max (gap F b top x) 0 ∂(C : Measure ℝ)

def ZeroAttains (K : Set ℝ) (F : ℝ → ℝ) (C : FiniteMeasure ℝ) (B b top : ℝ)
    (p n : FiniteMeasure ℝ) : Prop :=
  Feasible K C (2 * B) p n ∧ momentDefect p n = 0 ∧
    readoutDifference F p n = zeroCertificate F C b top

private theorem gap_nonneg {K : Set ℝ} {F : ℝ → ℝ} {b top : ℝ}
    (htop : IsMaxOn (fun x => F x - b * x) K top) {x : ℝ} (hx : x ∈ K) :
    0 ≤ gap F b top x :=
  sub_nonneg.mpr (htop hx)

/-- The addition and the unused cap are carried by the original maximizing set. -/
private theorem zero_cutoff_contacts {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C p n : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hpair : Feasible K C (2 * B) p n) :
    readoutDifference F p n - b * momentDefect p n = zeroCertificate F C b top ↔
      (∀ᵐ x ∂(p : Measure ℝ), x ∈ contactSet K F b top) ∧
      (∀ᵐ x ∂((C : Measure ℝ) - (n : Measure ℝ)), x ∈ contactSet K F b top) := by
  let S := (C : Measure ℝ) - (n : Measure ℝ)
  have hSle : S ≤ (C : Measure ℝ) := Measure.sub_le
  have hSkin : ∀ᵐ x ∂S, x ∈ K := ae_mono hSle suppC
  have hnK : ∀ᵐ x ∂(n : Measure ℝ), x ∈ K := ae_mono hpair.2.1 suppC
  have hn0 : (n : Measure ℝ) {x | gap F b top x < 0} = 0 := by
    have hn' : ∀ᵐ x ∂(n : Measure ℝ), ¬ gap F b top x < 0 :=
      hnK.mono fun x hx => not_lt_of_ge (gap_nonneg htop hx)
    simpa only [ae_iff, not_not] using hn'
  have hSnonneg : ∀ᵐ x ∂S, 0 ≤ gap F b top x :=
    hSkin.mono fun _ hx => gap_nonneg htop hx
  have hSiff : S {x | 0 < gap F b top x} = 0 ↔ ∀ᵐ x ∂S, gap F b top x = 0 := by
    have habs : (∀ᵐ x ∂S, ¬ 0 < gap F b top x) ↔ S {x | 0 < gap F b top x} = 0 := by
      simp only [ae_iff, not_not]
    rw [← habs]
    constructor
    · intro h
      filter_upwards [h, hSnonneg] with x hx hx'
      exact le_antisymm (le_of_not_gt hx) hx'
    · exact fun h => h.mono fun x hx => by simp [hx]
  have cert := fixed_slope_eq_cutoff_cost_iff hK F hF C suppC (2 * B) b top 0 htop le_rfl p n hpair
  simp only [sub_zero, mul_zero, zero_add, true_or, true_and] at cert
  change _ = zeroCertificate F C b top ↔
    (∀ᵐ x ∂(p : Measure ℝ), gap F b top x = 0) ∧
    (n : Measure ℝ) {x | gap F b top x < 0} = 0 ∧ S {x | 0 < gap F b top x} = 0 at cert
  simp only [hn0, hSiff, eq_self, true_and] at cert
  change _ ↔ (∀ᵐ x ∂(p : Measure ℝ), x ∈ contactSet K F b top) ∧
      (∀ᵐ x ∂S, x ∈ contactSet K F b top)
  constructor
  · intro h
    obtain ⟨hp, hs⟩ := cert.mp h
    exact ⟨hpair.1.and hp, hSkin.and hs⟩
  · rintro ⟨hp, hs⟩
    exact cert.mpr ⟨hp.mono (fun _ hx => hx.2), hs.mono (fun _ hx => hx.2)⟩

private theorem mass_le_budget_cap {K : Set ℝ} {C p n : FiniteMeasure ℝ} {B : ℝ}
    (hpair : Feasible K C (2 * B) p n) :
    (p.mass : ℝ) ≤ min B (C.mass : ℝ) := by
  have hcap : (n : Measure ℝ).real univ ≤ (C : Measure ℝ).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hpair.2.1 univ)
  rw [mass_real, mass_real, ← hpair.2.2.1] at hcap
  exact le_min (hpair.2.2.2.trans_eq (by ring)) hcap

/-- Saturation adds the same submeasure of the actual unused cap to each side. -/
theorem zero_cutoff_common_padding {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C p n : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (htop : IsMaxOn (fun x => F x - b * x) K top)
    (h : ZeroAttains K F C B b top p n) :
    let m := min B (C.mass : ℝ)
    let T := contactSet K F b top
    ∃ P : FiniteMeasure ℝ, (P : Measure ℝ) ≤ (C : Measure ℝ) - (n : Measure ℝ) ∧
      ZeroAttains K F C B b top (p + P) (n + P) ∧
      ((p + P).mass : ℝ) = m ∧ ((n + P).mass : ℝ) = m ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ T) ∧
      (∀ᵐ x ∂((p + P : FiniteMeasure ℝ) : Measure ℝ), x ∈ T) ∧
      (∀ᵐ x ∂((n + P : FiniteMeasure ℝ) : Measure ℝ), x ∈ K) ∧
      (∀ᵐ x ∂((C : Measure ℝ) - ((n + P : FiniteMeasure ℝ) : Measure ℝ)), x ∈ T) := by
  obtain ⟨hpair, hmoment, hvalue⟩ := h
  obtain ⟨P, hP, hpad, hpm, hnm, hmoment', hvalue'⟩ :=
    exists_common_padding hK hF suppC hpair (mass_le_budget_cap hpair)
      (min_le_left _ _) (min_le_right _ _)
  have hc := (zero_cutoff_contacts hK hF suppC htop hpair).mp (by rw [hmoment, mul_zero, sub_zero, hvalue])
  have hmoment'' := hmoment'.trans hmoment
  have hvalue'' := hvalue'.trans hvalue
  have hcp := (zero_cutoff_contacts hK hF suppC htop hpad).mp
    (by rw [hmoment'', mul_zero, sub_zero, hvalue''])
  exact ⟨P, hP, ⟨hpad, hmoment'', hvalue''⟩, hpm, hnm, ae_mono hP hc.2,
    hcp.1, ae_mono hpad.2.1 suppC, hcp.2⟩

private theorem saturated_mass_bounds {K : Set ℝ} {F : ℝ → ℝ} {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hstrict : (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ B) :
    let m := min B (C.mass : ℝ)
    0 ≤ m ∧ (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ m ∧
      m ≤ (C : Measure ℝ).real {x | 0 ≤ gap F b top x} := by
  have hall : (C : Measure ℝ).real {x | 0 ≤ gap F b top x} = (C.mass : ℝ) := by
    rw [← mass_real C]
    have h : {x | 0 ≤ gap F b top x} =ᵐ[(C : Measure ℝ)] univ := by
      filter_upwards [suppC] with x hx
      change (0 ≤ gap F b top x) = True
      exact eq_true (gap_nonneg htop hx)
    exact congrArg ENNReal.toReal (measure_congr h)
  have htail : (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ (C.mass : ℝ) := by
    rw [← mass_real C]
    exact measureReal_mono (subset_univ _)
  exact ⟨le_min (measureReal_nonneg.trans hstrict) (NNReal.coe_nonneg C.mass), le_min hstrict htail,
    (min_le_right _ _).trans_eq hall.symm⟩

/-- Qualifying zero cutoffs use the same interval criterion at the saturated mass
under the original budget. The certificate is the greatest corrected readout. -/
theorem zero_cutoff_moment_intersection {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (htopK : top ∈ K) (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hstrict : (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ B) :
    let m := min B (C.mass : ℝ)
    let T := contactSet K F b top
    let A := (C : Measure ℝ).restrict {x | 0 < gap F b top x}
    let D := (C : Measure ℝ).restrict {x | gap F b top x = 0}
    let r := m - A.real univ
    let s := ∫ x, x ∂A
    ∃ l u lo hi : ℝ, IsLeast T l ∧ IsGreatest T u ∧ lo ≤ hi ∧
      AttainableIntegral D (fun x => x) r = Icc lo hi ∧
      IsGreatest {z | ∃ p n : FiniteMeasure ℝ, Feasible K C (2 * B) p n ∧
        readoutDifference F p n - b * momentDefect p n = z} (zeroCertificate F C b top) ∧
      let overlap := (Icc (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty
      ((∃ p n : FiniteMeasure ℝ, ZeroAttains K F C B b top p n) ↔ overlap) ∧
      (overlap → ∃ p n : FiniteMeasure ℝ, ZeroAttains K F C B b top p n ∧
        (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m) := by
  obtain ⟨hm, hlo, hhi⟩ := saturated_mass_bounds suppC htop hstrict
  obtain ⟨l, u, lo, hi, hl, hu, hle, hD, hv, hbridge⟩ :=
    fixed_mass_moment_intersection hK hF suppC htopK htop hm (min_le_left B (C.mass : ℝ))
      (τ := 0) le_rfl (Or.inl rfl) hlo hhi
  simp only [mul_zero, sub_zero, zero_add] at hv hbridge
  let m := min B (C.mass : ℝ)
  let s := ∫ x, x ∂(C : Measure ℝ).restrict {x | 0 < gap F b top x}
  have fromOverlap (h : (Icc (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty) :
      ∃ p n : FiniteMeasure ℝ, ZeroAttains K F C B b top p n ∧
        (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m := by
    obtain ⟨p, n, hpair, hpm, hmoment, hvalue⟩ := hbridge.mpr h
    exact ⟨p, n, ⟨hpair, hmoment, hvalue⟩, hpm, by rwa [← hpair.2.2.1]⟩
  refine ⟨l, u, lo, hi, hl, hu, hle, hD, hv, ?_, fromOverlap⟩
  constructor
  · rintro ⟨p, n, h⟩
    obtain ⟨P, _, ⟨hpair, hmoment, hvalue⟩, hpm, _⟩ :=
      zero_cutoff_common_padding hK hF suppC htop h
    exact hbridge.mp ⟨p + P, n + P, hpair, hpm, hmoment, hvalue⟩
  · intro h
    obtain ⟨p, n, hAttains, _, _⟩ := fromOverlap h
    exact ⟨p, n, hAttains⟩

private theorem plateau_supported {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) (b top : ℝ) :
    ∀ᵐ x ∂((C : Measure ℝ).restrict {x | gap F b top x = 0}), x ∈ contactSet K F b top := by
  have hd : ContinuousOn (gap F b top) K := continuousOn_const.sub
    (hF.sub (continuousOn_const.mul continuousOn_id))
  have hclosed : IsClosed (contactSet K F b top) :=
    hd.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℝ)))
  have hAE : {x | gap F b top x = 0} =ᵐ[(C : Measure ℝ)] contactSet K F b top := by
    filter_upwards [suppC] with x hx
    change (gap F b top x = 0) = (x ∈ K ∧ gap F b top x = 0)
    simp only [hx, true_and]
  rw [Measure.restrict_congr_set hAE]
  exact ae_restrict_mem hclosed.measurableSet

/-- If there is a unique maximizer, the strict tail must have its first moment
equal to its mass times the maximizing coordinate. Zero mass is allowed. -/
theorem zero_cutoff_singleton_iff {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top : ℝ}
    (htop : IsMaxOn (fun x => F x - b * x) K top)
    (hstrict : (C : Measure ℝ).real {x | 0 < gap F b top x} ≤ B)
    (hT : contactSet K F b top = {top}) :
    let A := (C : Measure ℝ).restrict {x | 0 < gap F b top x}
    (∃ p n : FiniteMeasure ℝ, ZeroAttains K F C B b top p n) ↔
      (∫ x, x ∂A) = A.real univ * top := by
  let A := (C : Measure ℝ).restrict {x | 0 < gap F b top x}
  let D := (C : Measure ℝ).restrict {x | gap F b top x = 0}
  let m := min B (C.mass : ℝ)
  let r := m - A.real univ
  let s := ∫ x, x ∂A
  have htopT : top ∈ contactSet K F b top := by
    rw [hT]
    exact mem_singleton top
  have htopK : top ∈ K := htopT.1
  obtain ⟨l, u, lo, hi, hl, hu, hle, hD, _, hiff, _⟩ :=
    zero_cutoff_moment_intersection hK hF suppC htopK htop hstrict
  change AttainableIntegral D (fun x => x) r = Icc lo hi at hD
  change (∃ p n, ZeroAttains K F C B b top p n) ↔
    (Icc (m * l) (m * u) ∩ Icc (s + lo) (s + hi)).Nonempty at hiff
  have hl' : l = top := mem_singleton_iff.mp (hT ▸ hl.1)
  have hu' : u = top := mem_singleton_iff.mp (hT ▸ hu.1)
  have hpoint (y : ℝ) (hy : y ∈ Icc lo hi) : y = r * top := by
    rw [← hD] at hy
    obtain ⟨M, hM, hm, hy⟩ := hy
    have hsupp : ∀ᵐ x ∂M, x ∈ contactSet K F b top :=
      ae_mono hM (plateau_supported hK hF suppC b top)
    have hae : ∀ᵐ x ∂M, x = top := by simpa only [hT, mem_singleton_iff] using hsupp
    rw [← hy, integral_congr_ae hae, integral_const, smul_eq_mul, hm]
  have hlo : lo = r * top := hpoint lo ⟨le_rfl, hle⟩
  have hhi : hi = r * top := hpoint hi ⟨hle, le_rfl⟩
  change (∃ p n, ZeroAttains K F C B b top p n) ↔ s = A.real univ * top
  rw [hiff, hl', hu', hlo, hhi, Icc_self, Icc_self]
  have hmr : m * top = A.real univ * top + r * top := by dsimp [r]; ring
  constructor
  · rintro ⟨z, hz, hz'⟩
    have hz₁ := mem_singleton_iff.mp hz
    have hz₂ := mem_singleton_iff.mp hz'
    linarith only [hz₁, hz₂, hmr]
  · intro hs
    refine ⟨m * top, mem_singleton _, mem_singleton_iff.mpr ?_⟩
    rw [hmr, hs]


end CostTransport.JointCappedZeroMoments
