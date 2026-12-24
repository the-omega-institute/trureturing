/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedCompactDual
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedCompactDual
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Compact capped readout loss equals its affine-slope infimum. -/

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import D5.S3.Geometry.ProbabilityTransport.JointCappedAttainment

set_option autoImplicit false

open MeasureTheory Set
open scoped BoundedContinuousFunction NNReal ENNReal

namespace CostTransport.JointCappedCompactDual

private noncomputable def moment (f : ℝ →ᵇ ℝ) (p : FiniteMeasure ℝ) : ℝ :=
  ∫ t, f t ∂(p : Measure ℝ)

private theorem moment_mix (f : ℝ →ᵇ ℝ) (a b : ℝ≥0) (p q : FiniteMeasure ℝ) :
    moment f (a • p + b • q) = (a : ℝ) * moment f p + (b : ℝ) * moment f q := by
  unfold moment
  rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul]
  change (∫ t, f t ∂((a : ℝ≥0∞) • (p : Measure ℝ) + (b : ℝ≥0∞) • (q : Measure ℝ))) = _
  have hP : Integrable (⇑f) (p : Measure ℝ) := f.integrable (μ := (p : Measure ℝ))
  have hQ : Integrable (⇑f) (q : Measure ℝ) := f.integrable (μ := (q : Measure ℝ))
  have hp : Integrable (⇑f) ((a : ℝ≥0∞) • (p : Measure ℝ)) :=
    hP.smul_measure ENNReal.coe_ne_top
  have hq : Integrable (⇑f) ((b : ℝ≥0∞) • (q : Measure ℝ)) :=
    hQ.smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hp hq]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

private theorem mass_mix (a b : ℝ≥0) (p q : FiniteMeasure ℝ) :
    (a • p + b • q).mass = a * p.mass + b * q.mass := by
  simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply, smul_eq_mul]

private theorem support_mix {K : Set ℝ}
    (a b : ℝ≥0) {p q : FiniteMeasure ℝ} (hp : p Kᶜ = 0) (hq : q Kᶜ = 0) :
    (a • p + b • q) Kᶜ = 0 := by
  simp only [FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply, hp, hq, smul_zero, add_zero]

private theorem compact_image {K : Set ℝ} (hK : IsCompact K) (cap : FiniteMeasure ℝ) (budget : ℝ≥0)
    (time readout : ℝ →ᵇ ℝ) :
    let bounded (b : ℝ≥0) := {m : FiniteMeasure ℝ | m.mass ≤ b ∧ m Kᶜ = 0}
    let blocks := bounded budget ×ˢ (bounded budget ×ˢ bounded cap.mass)
    let allowed := blocks ∩ {z | z.1.mass = z.2.1.mass ∧ z.2.1 + z.2.2 = cap}
    let project := fun z : FiniteMeasure ℝ × FiniteMeasure ℝ × FiniteMeasure ℝ =>
      (moment time z.1 - moment time z.2.1, moment readout z.1 - moment readout z.2.1)
    IsCompact (project '' allowed) ∧ Convex ℝ (project '' allowed) := by
  intro bounded blocks allowed project
  have hBounds (b : ℝ≥0) : IsCompact (bounded b) :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact b hK
  have hAlloc : IsCompact blocks :=
    (hBounds budget).prod ((hBounds budget).prod (hBounds cap.mass))
  have hEq : IsClosed {z : FiniteMeasure ℝ × FiniteMeasure ℝ × FiniteMeasure ℝ |
      z.1.mass = z.2.1.mass ∧ z.2.1 + z.2.2 = cap} :=
    (isClosed_eq (FiniteMeasure.continuous_mass.comp continuous_fst)
      (FiniteMeasure.continuous_mass.comp continuous_snd.fst)).inter
      (isClosed_eq (continuous_snd.fst.add continuous_snd.snd) continuous_const)
  have hProject : Continuous project := by
    change Continuous (fun z : FiniteMeasure ℝ × FiniteMeasure ℝ × FiniteMeasure ℝ =>
      (moment time z.1 - moment time z.2.1, moment readout z.1 - moment readout z.2.1))
    exact (((FiniteMeasure.continuous_integral_boundedContinuousFunction time).comp continuous_fst).sub
      ((FiniteMeasure.continuous_integral_boundedContinuousFunction time).comp continuous_snd.fst)).prodMk
      (((FiniteMeasure.continuous_integral_boundedContinuousFunction readout).comp continuous_fst).sub
        ((FiniteMeasure.continuous_integral_boundedContinuousFunction readout).comp continuous_snd.fst))
  refine ⟨(hAlloc.inter_right hEq).image hProject, ?_⟩
  rintro _ ⟨⟨p,n,s⟩, ⟨⟨hp,hn,hs⟩, hpN, hNS⟩, rfl⟩
    _ ⟨⟨p',n',s'⟩, ⟨⟨hp',hn',hs'⟩, hpN', hNS'⟩, rfl⟩ a b ha hb hab
  let aPos : ℝ≥0 := ⟨a, ha⟩
  let bPos : ℝ≥0 := ⟨b, hb⟩
  have hOne : aPos + bPos = 1 := Subtype.ext (show a + b = 1 from hab)
  have mixBound (limit : ℝ≥0) (m m' : FiniteMeasure ℝ)
      (hm : m ∈ bounded limit) (hm' : m' ∈ bounded limit) :
      aPos • m + bPos • m' ∈ bounded limit := by
    refine ⟨?_, support_mix _ _ hm.2 hm'.2⟩
    rw [mass_mix]
    calc
      aPos * m.mass + bPos * m'.mass ≤ aPos * limit + bPos * limit :=
        add_le_add (mul_le_mul_of_nonneg_left hm.1 (show 0 ≤ aPos from zero_le))
          (mul_le_mul_of_nonneg_left hm'.1 (show 0 ≤ bPos from zero_le))
      _ = limit := by rw [← add_mul, hOne, one_mul]
  refine ⟨(aPos • p + bPos • p', aPos • n + bPos • n', aPos • s + bPos • s'), ?_, ?_⟩
  · refine ⟨⟨mixBound _ _ _ hp hp', mixBound _ _ _ hn hn', mixBound _ _ _ hs hs'⟩, ?_, ?_⟩
    · change (aPos • p + bPos • p').mass = (aPos • n + bPos • n').mass
      rw [mass_mix, mass_mix]
      exact congrArg₂ (fun u v => aPos * u + bPos * v) hpN hpN'
    · change (aPos • n + bPos • n') + (aPos • s + bPos • s') = cap
      calc
        _ = aPos • (n+s) + bPos • (n'+s') := by rw [smul_add, smul_add, add_add_add_comm]
        _ = cap := by rw [show n+s=cap from hNS, show n'+s'=cap from hNS', ← add_smul, hOne, one_smul]
  · apply Prod.ext
    · change moment time (aPos • p + bPos • p') - moment time (aPos • n + bPos • n') = _
      rw [moment_mix, moment_mix]
      change a * moment time p + b * moment time p' - (a * moment time n + b * moment time n') =
        a * (moment time p - moment time n) + b * (moment time p' - moment time n')
      ring
    · change moment readout (aPos • p + bPos • p') - moment readout (aPos • n + bPos • n') = _
      rw [moment_mix, moment_mix]
      change a * moment readout p + b * moment readout p' - (a * moment readout n + b * moment readout n') =
        a * (moment readout p - moment readout n) + b * (moment readout p' - moment readout n')
      ring

private theorem plane_bound
    {A : Set (ℝ × ℝ)} (hconv : Convex ℝ A) (hclosed : IsClosed A)
    {M : ℝ} (hMem : (0, M) ∈ A) (hMax : ∀ t : ℝ, (0, t) ∈ A → t ≤ M)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ b : ℝ, ∀ z ∈ A, z.2 - b * z.1 < M + eps := by
  have hOutside : (0, M + eps) ∉ A := fun hz =>
    (not_le_of_gt (lt_add_of_pos_right M heps)) (hMax _ hz)
  obtain ⟨f, c, hA, hTop⟩ := geometric_hahn_banach_closed_point hconv hclosed hOutside
  let a := f (1, 0)
  let d := f (0, 1)
  have hCoord (z : ℝ × ℝ) : f z = a * z.1 + d * z.2 := by
    have hSplit : z.1 • ((1, 0) : ℝ × ℝ) + z.2 • (0, 1) = z := by
      ext <;> simp
    calc
      f z = f (z.1 • ((1, 0) : ℝ × ℝ) + z.2 • (0, 1)) := congrArg f hSplit.symm
      _ = a * z.1 + d * z.2 := by
        simp only [map_add, map_smul, smul_eq_mul, a, d, mul_comm]
  have hVert : d * M < d * (M + eps) := by
    have hu := (hA _ hMem).trans hTop
    rw [hCoord, hCoord] at hu
    simpa using hu
  have hd : 0 < d := by
    by_contra! hd
    have hn := mul_nonpos_of_nonpos_of_nonneg hd heps.le
    linarith
  refine ⟨-a / d, fun z hz => ?_⟩
  have hu := (hA _ hz).trans hTop
  rw [hCoord, hCoord] at hu
  change a * z.1 + d * z.2 < a * 0 + d * (M + eps) at hu
  simp only [mul_zero, zero_add] at hu
  have hscale : (-a / d) * d = -a := div_mul_cancel₀ _ hd.ne'
  by_contra! hFail
  have hProduct := mul_le_mul_of_nonneg_right hFail hd.le
  apply (not_le_of_gt ?_) hProduct
  calc
    (z.2 - (-a / d) * z.1) * d = a * z.1 + d * z.2 := by
      linear_combination -z.1 * hscale
    _ < d * (M + eps) := hu
    _ = (M + eps) * d := mul_comm _ _

private theorem plane_exact_bound_of_both_signs
    {A : Set (ℝ × ℝ)} (hconv : Convex ℝ A)
    {M : ℝ} (hMax : ∀ t : ℝ, (0, t) ∈ A → t ≤ M)
    (hpos : ∃ z ∈ A, 0 < z.1) (hneg : ∃ z ∈ A, z.1 < 0) :
    ∃ b : ℝ, ∀ z ∈ A, z.2 - b * z.1 ≤ M := by
  have hCompare (p n : ℝ × ℝ) (hp : p ∈ A) (hn : n ∈ A)
      (hpx : 0 < p.1) (hnx : n.1 < 0) :
      (p.2 - M) / p.1 ≤ (n.2 - M) / n.1 := by
    let d := p.1 - n.1
    have hd : 0 < d := sub_pos.mpr (hnx.trans hpx)
    let a := -n.1 / d
    let b := p.1 / d
    have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hnx.le) hd.le
    have hb : 0 ≤ b := div_nonneg hpx.le hd.le
    have hsum : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, show -n.1 + p.1 = d by simp only [d, sub_eq_add_neg, add_comm], div_self hd.ne']
    have hpx0 : a * p.1 + b * n.1 = 0 := by
      dsimp only [a, b]
      field_simp [hd.ne']
      ring
    have hX : (0, a * p.2 + b * n.2) ∈ A := by
      have hMix := hconv hp hn ha hb hsum
      change (a * p.1 + b * n.1, a * p.2 + b * n.2) ∈ A at hMix
      simpa only [hpx0] using hMix
    have hY := hMax _ hX
    have hMult := mul_le_mul_of_nonneg_right hY hd.le
    have ha' : a * d = -n.1 := div_mul_cancel₀ _ hd.ne'
    have hb' : b * d = p.1 := div_mul_cancel₀ _ hd.ne'
    have hCross : (-n.1) * (p.2 - M) ≤ p.1 * (M - n.2) := by
      dsimp only [d] at hMult ha' hb'
      nlinarith only [hMult, congrArg (fun v => v * p.2) ha',
        congrArg (fun v => v * n.2) hb']
    apply (div_le_iff₀ hpx).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff_of_neg hnx).mpr
    nlinarith only [hCross]
  let L : Set ℝ := {v | ∃ z ∈ A, 0 < z.1 ∧ (z.2 - M) / z.1 = v}
  have hL : L.Nonempty := by
    obtain ⟨p, hp, hpx⟩ := hpos
    exact ⟨_, p, hp, hpx, rfl⟩
  have hUpper (n : ℝ × ℝ) (hn : n ∈ A) (hnx : n.1 < 0) :
      (n.2 - M) / n.1 ∈ upperBounds L := by
    rintro v ⟨p, hp, hpx, rfl⟩
    exact hCompare p n hp hn hpx hnx
  have hLBdd : BddAbove L := by
    obtain ⟨n, hn, hnx⟩ := hneg
    exact ⟨_, hUpper n hn hnx⟩
  refine ⟨sSup L, fun z hz => ?_⟩
  rcases lt_trichotomy z.1 0 with hN | hZ | hP
  · have hZb := (le_div_iff_of_neg hN).mp (csSup_le hL (hUpper z hz hN))
    linarith
  · have hZ' : (0, z.2) ∈ A := by simpa only [← hZ, Prod.eta] using hz
    rw [hZ, mul_zero, sub_zero]
    exact hMax _ hZ'
  · have hzL : (z.2 - M) / z.1 ∈ L := ⟨z, hz, hP, rfl⟩
    have hZb := (div_le_iff₀ hP).mp (le_csSup hLBdd hzL)
    linarith
private theorem extension {K : Set ℝ} (hK : IsCompact K)
    (f : ℝ → ℝ) (hf : ContinuousOn f K) :
    ∃ g : ℝ →ᵇ ℝ, EqOn f g K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : C(K, ℝ) := ⟨f ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g', -, heq⟩ :=
    BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
      (ContinuousMap.equivBoundedOfCompact K ℝ g) hK.isClosed.isClosedEmbedding_subtypeVal
  exact ⟨g', fun t ht => (congrFun heq ⟨t, ht⟩).symm⟩

/-- A pair satisfying the support, cap, and common mass constraints. -/
def Feasible (K : Set ℝ) (cap : FiniteMeasure ℝ) (rho : ℝ)
    (p n : FiniteMeasure ℝ) : Prop :=
  (∀ᵐ t ∂(p : Measure ℝ), t ∈ K) ∧ (n : Measure ℝ) ≤ (cap : Measure ℝ) ∧
    p.mass = n.mass ∧ (p.mass : ℝ) ≤ rho / 2

/-- The difference between the addition and removal first moments. -/
noncomputable def momentDefect (p n : FiniteMeasure ℝ) : ℝ :=
  (∫ t : ℝ, t ∂(p : Measure ℝ)) - ∫ t : ℝ, t ∂(n : Measure ℝ)

/-- The added readout minus the removed readout. -/
noncomputable def readoutDifference (F : ℝ → ℝ) (p n : FiniteMeasure ℝ) : ℝ :=
  (∫ t, F t ∂(p : Measure ℝ)) - ∫ t, F t ∂(n : Measure ℝ)

/-- The original feasible moment and readout pairs form a compact convex set. -/
theorem feasible_image_compact {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {cap : FiniteMeasure ℝ}
    (hCapK : ∀ᵐ t ∂(cap : Measure ℝ), t ∈ K) {rho : ℝ} :
    let A := {z : ℝ × ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K cap rho p n ∧
      z = (momentDefect p n, readoutDifference F p n)}
    IsCompact A ∧ Convex ℝ A := by
  dsimp only
  by_cases hNeg : rho < 0
  · have hEmpty : {z : ℝ × ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K cap rho p n ∧
        z = (momentDefect p n, readoutDifference F p n)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨p, n, hFeasible, _⟩
      have hMass : (0 : ℝ) ≤ (p.mass : ℝ) := p.mass.coe_nonneg
      linarith [hFeasible.2.2.2]
    rw [hEmpty]
    exact ⟨isCompact_empty, convex_empty⟩
  have hRho : 0 ≤ rho := le_of_not_gt hNeg
  let budget : ℝ≥0 := ⟨rho / 2, div_nonneg hRho (by norm_num)⟩
  obtain ⟨time, hTime⟩ := extension hK (fun t : ℝ => t) continuousOn_id
  obtain ⟨value, hValue⟩ := extension hK F hF
  let M := FiniteMeasure ℝ
  let bounded (b : ℝ≥0) := {m : M | m.mass ≤ b ∧ m Kᶜ = 0}
  let blocks := bounded budget ×ˢ (bounded budget ×ˢ bounded cap.mass)
  let allowed := blocks ∩ {z | z.1.mass = z.2.1.mass ∧ z.2.1 + z.2.2 = cap}
  let project := fun z : M × M × M =>
    (moment time z.1 - moment time z.2.1, moment value z.1 - moment value z.2.1)
  let A := project '' allowed
  have hShape : IsCompact A ∧ Convex ℝ A := compact_image hK cap budget time value
  have hSupp (m : M) : m Kᶜ = 0 ↔ ∀ᵐ t ∂(m : Measure ℝ), t ∈ K :=
    FiniteMeasure.null_iff_toMeasure_null m Kᶜ
  have hEq (f : ℝ → ℝ) (g : ℝ →ᵇ ℝ) (hf : EqOn f g K)
      (m : M) (hm : m Kᶜ = 0) : (∫ t, f t ∂(m : Measure ℝ)) = moment g m :=
    integral_congr_ae (((hSupp m).mp hm).mono hf)
  have hProjectPair (p n s : M) (hp : p Kᶜ = 0) (hn : n Kᶜ = 0) :
      project (p,n,s) = (momentDefect p n, readoutDifference F p n) := by
    unfold project momentDefect readoutDifference
    rw [hEq _ _ hTime p hp, hEq _ _ hTime n hn, hEq _ _ hValue p hp, hEq _ _ hValue n hn]
  have hIntro (p n : M) (hf : Feasible K cap rho p n) : (momentDefect p n, readoutDifference F p n) ∈ A := by
    rcases hf with ⟨hs, hc, he, hm⟩
    have hN : ∀ᵐ t ∂(n : Measure ℝ), t ∈ K := ae_mono hc hCapK
    have hp := (hSupp p).mpr hs
    have hn := (hSupp n).mpr hN
    have hSubLe : (cap : Measure ℝ) - (n : Measure ℝ) ≤ cap := Measure.sub_le
    let : IsFiniteMeasure ((cap : Measure ℝ) - (n : Measure ℝ)) :=
      isFiniteMeasure_of_le cap hSubLe
    let s : M := ⟨(cap : Measure ℝ) - (n : Measure ℝ), inferInstance⟩
    have hSMass : s.mass ≤ cap.mass := by
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
      exact hSubLe univ
    have hsEq : n + s = cap := by
      apply FiniteMeasure.toMeasure_injective
      rw [FiniteMeasure.toMeasure_add, add_comm]
      exact Measure.sub_add_cancel_of_le hc
    have hsK := (hSupp s).mpr (ae_mono hSubLe hCapK)
    have hpM : p.mass ≤ budget := hm
    have hnM : n.mass ≤ budget := he ▸ hpM
    exact ⟨(p,n,s), ⟨⟨⟨hpM,hp⟩, ⟨hnM,hn⟩, hSMass,hsK⟩, he,hsEq⟩,
      hProjectPair p n s hp hn⟩
  have hElim (z : ℝ × ℝ) (hz : z ∈ A) :
      ∃ p n : M, Feasible K cap rho p n ∧ z = (momentDefect p n, readoutDifference F p n) := by
    rcases hz with ⟨⟨p,n,s⟩, ⟨⟨⟨hm,hp⟩, ⟨_,hn⟩,_⟩, he, hsEq⟩, rfl⟩
    have hAdd : (n : Measure ℝ) + (s : Measure ℝ) = cap :=
      congrArg FiniteMeasure.toMeasure hsEq
    exact ⟨p,n,⟨(hSupp p).mp hp, hAdd ▸ Measure.le_add_right le_rfl, he, hm⟩,
      hProjectPair p n s hp hn⟩
  have hEqA : {z : ℝ × ℝ | ∃ p n : M, Feasible K cap rho p n ∧
      z = (momentDefect p n, readoutDifference F p n)} = A := by
    ext z
    constructor
    · rintro ⟨p, n, hf, rfl⟩
      exact hIntro p n hf
    · exact hElim z
  rw [hEqA]
  exact hShape

/-- The zero-defect maximum is the affine-slope infimum. Defects of both signs give an optimal slope. -/
theorem exists_primal_compact_affine_dual {K : Set ℝ} (hK : IsCompact K) (F : ℝ → ℝ) (hF : ContinuousOn F K)
    (cap : FiniteMeasure ℝ) (hCapK : ∀ᵐ t ∂(cap : Measure ℝ), t ∈ K)
    (rho : ℝ) (hRho : 0 ≤ rho) :
    ∃ v : ℝ, IsGreatest {y | ∃ p n : FiniteMeasure ℝ,
        Feasible K cap rho p n ∧ momentDefect p n = 0 ∧ readoutDifference F p n = y} v ∧
      IsGLB {u | ∃ b : ℝ, ∀ p n : FiniteMeasure ℝ,
        Feasible K cap rho p n → readoutDifference F p n - b * momentDefect p n ≤ u} v ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K cap rho p n ∧ 0 < momentDefect p n) →
        (∃ p n : FiniteMeasure ℝ, Feasible K cap rho p n ∧ momentDefect p n < 0) →
        ∃ b : ℝ, ∀ p n : FiniteMeasure ℝ,
          Feasible K cap rho p n → readoutDifference F p n - b * momentDefect p n ≤ v) := by
  let M := FiniteMeasure ℝ
  let A := {z : ℝ × ℝ | ∃ p n : M, Feasible K cap rho p n ∧
    z = (momentDefect p n, readoutDifference F p n)}
  have hShape : IsCompact A ∧ Convex ℝ A := feasible_image_compact hK hF hCapK (rho := rho)
  have hIntro (p n : M) (hf : Feasible K cap rho p n) :
      (momentDefect p n, readoutDifference F p n) ∈ A := ⟨p, n, hf, rfl⟩
  obtain ⟨p,n,hp,hc,he,hm,hFirst,hMax⟩ :=
    CostTransport.JointCappedAttainment.exists_maximizing_capped_pair hK F hF cap hCapK rho hRho
  have hpN : Feasible K cap rho p n := ⟨hp,hc,he,hm⟩
  have hZero : momentDefect p n = 0 := sub_eq_zero.mpr hFirst
  let v := readoutDifference F p n
  have hAt : (0,v) ∈ A := by simpa only [hZero] using hIntro p n hpN
  have hv : ∀ y : ℝ, (0,y) ∈ A → y ≤ v := by
    intro y hy
    obtain ⟨p',n',⟨hp',hc',he',hm'⟩, eq⟩ := hy
    have hFirst' : momentDefect p' n' = 0 := (congrArg Prod.fst eq).symm
    have hy' : y = readoutDifference F p' n' := congrArg Prod.snd eq
    rw [hy']
    exact hMax p' n' hp' hc' he' hm' (sub_eq_zero.mp hFirst')
  refine ⟨v, ?_, ?_, ?_⟩
  · refine ⟨⟨p,n,hpN,hZero,rfl⟩, ?_⟩
    rintro y ⟨p',n',hf,hDef,hVal⟩
    apply hv
    simpa only [hDef,hVal] using hIntro p' n' hf
  · refine ⟨?_, ?_⟩
    · rintro u ⟨b, hb⟩
      simpa only [hZero, mul_zero, sub_zero] using hb p n hpN
    · intro m hm'
      by_contra! hh
      obtain ⟨b, hb⟩ := plane_bound hShape.2 hShape.1.isClosed hAt hv ((m-v)/2) (by linarith)
      have hUpper : v+(m-v)/2 ∈ {u | ∃ b : ℝ, ∀ p n : M,
          Feasible K cap rho p n → readoutDifference F p n - b * momentDefect p n ≤ u} :=
        ⟨b, fun p' n' hf => (hb _ (hIntro p' n' hf)).le⟩
      have hbad := hm' hUpper
      linarith
  · rintro ⟨p',n',hf,hPos⟩ ⟨p'',n'',hf',hNeg⟩
    obtain ⟨b, hb⟩ := plane_exact_bound_of_both_signs hShape.2 hv
      ⟨_, hIntro p' n' hf, hPos⟩ ⟨_, hIntro p'' n'' hf', hNeg⟩
    exact ⟨b, fun p' n' hf => hb _ (hIntro p' n' hf)⟩

end CostTransport.JointCappedCompactDual
