/- GID: D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing
   generality: G
   mirror-B: D5/B/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attained affine envelopes, unique crossing and a Bayes logarithmic limit. -/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
Affine envelopes on the compact tilt interval have attained optimizers.
Supporting tangents and derivatives give a unique positive crossing and
strict exponent bounds. Separate group rates and the multiplier dual
then imply the logarithmic Bayes limit without assuming cancellation at
the crossing. The motivating scalar target is Yang §16.1.
-/

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace YangCalibratedScalar

abbrev Tilt := Set.Icc (0 : ℝ) 1

def tiltZero : Tilt := ⟨0, by norm_num⟩

instance : Nonempty Tilt := ⟨tiltZero⟩

/-- The optimization domain is the literal closed interval [0,1]. -/
def score (F : ℝ → ℝ) (x : ℝ) (t : Tilt) : ℝ :=
  1 - F t + (t : ℝ) * x

def rate (F : ℝ → ℝ) (x : ℝ) : ℝ := sSup (Set.range (score F x))

private theorem continuous_score {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (x : ℝ) : Continuous (score F x) := by
  have hc : Continuous (fun t : Tilt => F t) :=
    continuousOn_iff_continuous_restrict.mp hF
  exact (continuous_const.sub hc).add (continuous_subtype_val.mul continuous_const)

private theorem rate_bdd {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (x : ℝ) :
    BddAbove (Set.range (score F x)) :=
  (isCompact_range (continuous_score hF x)).bddAbove

theorem score_le_rate {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (x : ℝ) (t : Tilt) : score F x t ≤ rate F x :=
  le_csSup (rate_bdd hF x) (Set.mem_range_self t)

theorem rate_le {F : ℝ → ℝ} {x z : ℝ}
    (hz : ∀ t : Tilt, score F x t ≤ z) : rate F x ≤ z :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hz t)

/-- Compactness is essential also to the later strict upper bound. -/
theorem exists_optimizer {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) (x : ℝ) :
    ∃ t : Tilt, rate F x = score F x t := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set Tilt).Nonempty)
    (continuous_score hF x).continuousOn
  refine ⟨t, le_antisymm (rate_le ?_) (score_le_rate hF x t)⟩
  intro u
  exact ht (Set.mem_univ u)

theorem continuous_rate {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) :
    Continuous (rate F) := by
  have hc : Continuous (fun t : Tilt => F t) :=
    continuousOn_iff_continuous_restrict.mp hF
  have hj : Continuous (fun p : ℝ × Tilt => score F p.1 p.2) :=
    (continuous_const.sub (hc.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
  have hsup : Continuous (fun x : ℝ => sSup (Set.range (score F x))) := by
    simpa only [Set.image_univ] using
      (isCompact_univ : IsCompact (Set.univ : Set Tilt)).continuous_sSup
        (f := fun x t => score F x t) hj
  have heq : (fun x : ℝ => sSup (Set.range (score F x))) = rate F := rfl
  exact heq ▸ hsup

theorem rate_nonneg {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (h0 : F 0 = 1) (x : ℝ) : 0 ≤ rate F x := by
  simpa [score, tiltZero, h0] using score_le_rate hF x tiltZero

theorem rate_eq_zero {F : ℝ → ℝ} {d x : ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 1)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 + d * t ≤ F t) (hx : x ≤ d) :
    rate F x = 0 := by
  apply le_antisymm (rate_le ?_) (rate_nonneg hF h0 x)
  intro t
  have ht := hs t t.property
  have hp : (t : ℝ) * (x - d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos t.property.1 (sub_nonpos.mpr hx)
  dsimp [score]
  nlinarith

/-- The derivative at zero supplies a strictly positive *actual* score.
This is not an assumed positivity or strict-monotonicity oracle. -/
theorem rate_pos {F : ℝ → ℝ} {d x : ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 1)
    (hd : HasDerivAt F d 0) (hx : d < x) : 0 < rate F x := by
  have hs : Tendsto (fun t : ℝ => (F t - 1) / t) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add, h0, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hd.tendsto_slope_zero_right
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (F t - 1) / t < x :=
    hs.eventually (eventually_lt_nhds hx)
  have hunit : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
  obtain ⟨t, htx, ht⟩ := (hsmall.and hunit).exists
  have hm := (div_lt_iff₀ ht.1).mp htx
  have hp : 0 < score F x ⟨t, ht.1.le, ht.2.le⟩ := by
    dsimp [score]
    nlinarith
  exact hp.trans_le (score_le_rate hF x _)

/-- Positive maxima cannot be attained at t = 0. Evaluating an optimizer
at a larger x makes the envelope strictly larger. -/
theorem rate_strict_of_pos {F : ℝ → ℝ} {x y : ℝ}
    (hF : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 1)
    (hp : 0 < rate F x) (hxy : x < y) : rate F x < rate F y := by
  obtain ⟨t, ht⟩ := exists_optimizer hF x
  have htpos : 0 < (t : ℝ) := by
    by_contra hn
    have he : (t : ℝ) = 0 := le_antisymm (not_lt.mp hn) t.property.1
    rw [ht] at hp
    simp [score, he, h0] at hp
  have hgain := mul_pos htpos (sub_pos.mpr hxy)
  have hscore : score F x t < score F y t := by dsimp [score]; nlinarith
  rw [ht]
  exact hscore.trans_le (score_le_rate hF y t)

structure TraceRegularity (C Q : ℝ → ℝ) (D : ℝ) : Prop where
  D_pos : 0 < D
  C_cont : ContinuousOn C (Icc 0 1)
  Q_cont : ContinuousOn Q (Icc 0 1)
  C_zero : C 0 = 1
  C_one : C 1 = 1
  Q_zero : Q 0 = 1
  C_deriv : HasDerivAt C (-D) 0
  Q_deriv : HasDerivAt Q D 0
  C_support : ∀ t ∈ Icc (0 : ℝ) 1, 1 - D * t ≤ C t
  Q_support : ∀ t ∈ Icc (0 : ℝ) 1, 1 + D * t ≤ Q t

def H (C : ℝ → ℝ) (a1 r : ℝ) : ℝ := rate C (a1 - r)
def G (Q : ℝ → ℝ) (a0 r : ℝ) : ℝ := rate Q (r - a0)

theorem continuous_H {C Q : ℝ → ℝ} {D : ℝ}
    (R : TraceRegularity C Q D) (a1 : ℝ) : Continuous (H C a1) :=
  (continuous_rate R.C_cont).comp (continuous_const.sub continuous_id)

theorem continuous_G {C Q : ℝ → ℝ} {D : ℝ}
    (R : TraceRegularity C Q D) (a0 : ℝ) : Continuous (G Q a0) :=
  (continuous_rate R.Q_cont).comp (continuous_id.sub continuous_const)

theorem H_pos {C Q : ℝ → ℝ} {D a1 r : ℝ}
    (R : TraceRegularity C Q D) (hr : r < D + a1) : 0 < H C a1 r :=
  rate_pos R.C_cont R.C_zero R.C_deriv (by linarith)

theorem G_pos {C Q : ℝ → ℝ} {D a0 r : ℝ}
    (R : TraceRegularity C Q D) (hr : D + a0 < r) : 0 < G Q a0 r :=
  rate_pos R.Q_cont R.Q_zero R.Q_deriv (by linarith)

theorem H_endpoint {C Q : ℝ → ℝ} {D : ℝ}
    (R : TraceRegularity C Q D) (a1 : ℝ) : H C a1 (D + a1) = 0 := by
  apply rate_eq_zero (d := -D) R.C_cont R.C_zero
  · intro t ht
    have hs := R.C_support t ht
    linarith
  · linarith

theorem G_endpoint {C Q : ℝ → ℝ} {D : ℝ}
    (R : TraceRegularity C Q D) (a0 : ℝ) : G Q a0 (D + a0) = 0 :=
  rate_eq_zero R.Q_cont R.Q_zero R.Q_support (by linarith)

theorem H_strict {C Q : ℝ → ℝ} {D a1 r s : ℝ}
    (R : TraceRegularity C Q D) (hrs : r < s) (hs : s < D + a1) :
    H C a1 s < H C a1 r :=
  rate_strict_of_pos R.C_cont R.C_zero (H_pos R hs) (by linarith)

theorem G_strict {C Q : ℝ → ℝ} {D a0 r s : ℝ}
    (R : TraceRegularity C Q D) (hr : D + a0 < r) (hrs : r < s) :
    G Q a0 r < G Q a0 s :=
  rate_strict_of_pos R.Q_cont R.Q_zero (G_pos R hr) (by linarith)

/-- The crossing, its positivity and uniqueness are conclusions.
Only analytic facts about the input transforms are assumed. -/
theorem unique_crossing {C Q : ℝ → ℝ} {D a0 a1 : ℝ}
    (R : TraceRegularity C Q D) (ha : a0 < a1) :
    ∃! r : ℝ, r ∈ Ioo (D + a0) (D + a1) ∧ H C a1 r = G Q a0 r := by
  let f : ℝ → ℝ := fun r => G Q a0 r - H C a1 r
  have hf : Continuous f := (continuous_G R a0).sub (continuous_H R a1)
  have hleft : f (D + a0) < 0 := by
    dsimp [f]
    rw [G_endpoint R]
    have hp := H_pos R (a1 := a1) (r := D + a0) (by linarith)
    linarith
  have hright : 0 < f (D + a1) := by
    dsimp [f]
    rw [H_endpoint R]
    simpa using G_pos R (a0 := a0) (r := D + a1) (by linarith)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by linarith : D + a0 ≤ D + a1)
    hf.continuousOn ⟨hleft.le, hright.le⟩
  have hri : r ∈ Ioo (D + a0) (D + a1) := by
    constructor
    · by_contra hn
      have heq : r = D + a0 := le_antisymm (not_lt.mp hn) hr.1
      have hfeq := congrArg f heq
      linarith
    · by_contra hn
      have heq : r = D + a1 := le_antisymm hr.2 (not_lt.mp hn)
      have hfeq := congrArg f heq
      linarith
  have hcross : H C a1 r = G Q a0 r := by dsimp [f] at he; linarith
  refine ⟨r, ⟨hri, hcross⟩, ?_⟩
  intro s hs
  rcases lt_trichotomy s r with hsr | hsr | hrs
  · have hh := H_strict R hsr hri.2
    have hg := G_strict R hs.1.1 hsr
    linarith [hs.2]
  · exact hsr
  · have hh := H_strict R hrs hs.1.2
    have hg := G_strict R hri.1 hrs
    linarith [hs.2]

/-- The t = 1 case uses C(1) = 1 and D > 0. A non-strict
supporting-line estimate alone does not prove this theorem. -/
theorem H_strict_upper {C Q : ℝ → ℝ} {D a1 r : ℝ}
    (R : TraceRegularity C Q D) (hr : r < D + a1) :
    H C a1 r < D + a1 - r := by
  obtain ⟨t, ht⟩ := exists_optimizer R.C_cont (a1 - r)
  change rate C (a1 - r) < _
  rw [ht]
  by_cases hone : (t : ℝ) = 1
  · simp only [score, hone, R.C_one]
    linarith [R.D_pos]
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 hone
    have hs := R.C_support t t.property
    have hg : 0 < (1 - (t : ℝ)) * (D + a1 - r) :=
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hr)
    dsimp [score]
    nlinarith

theorem exponent_strict_interval {C Q : ℝ → ℝ} {D a0 a1 r : ℝ}
    (R : TraceRegularity C Q D) (hr : r ∈ Ioo (D + a0) (D + a1)) :
    r + H C a1 r ∈ Ioo (D + a0) (D + a1) := by
  have hp := H_pos R hr.2
  have hu := H_strict_upper R hr.2
  constructor <;> linarith [hr.1]

/-! Bayes scalar bridge. This section proves the logarithmic conclusion
from separate group rates plus the structural dual and two monotonicities.
It does not postulate a rate for A-B at the crossing. -/

/-- Exponential estimates with arbitrary fixed slack. This input has the
same content as the usual negative-log rate when M tends to infinity. -/
def ExpRate (M X : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ k in atTop,
    Real.exp (-(q + η) * M k) ≤ X k ∧ X k ≤ Real.exp (-(q - η) * M k)

/-- A strictly faster rate is eventually at most half of a slower term. -/
theorem eventual_halving {M A B : ℕ → ℝ} {h g : ℝ}
    (hM : Tendsto M atTop atTop) (hA : ExpRate M A h)
    (hB : ExpRate M B g) (hgap : h < g) :
    ∀ᶠ k in atTop, 0 < A k ∧ B k ≤ A k / 2 := by
  let η : ℝ := (g - h) / 4
  let gap : ℝ := (g - h) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hgp : 0 < gap := by dsimp [gap]; linarith
  filter_upwards [hA η hη, hB η hη,
    hM.eventually (eventually_ge_atTop (Real.log 2 / gap))] with k ha hb hm
  have hm' : Real.log 2 ≤ gap * M k := by
    have hh := (div_le_iff₀ hgp).mp hm
    nlinarith
  have hexp : Real.exp (-(g - η) * M k) ≤
      Real.exp (-(h + η) * M k) / 2 := by
    calc
      _ ≤ Real.exp (-(h + η) * M k - Real.log 2) := by
        apply Real.exp_le_exp.mpr
        dsimp [gap, η] at *
        nlinarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact ⟨(Real.exp_pos _).trans_le ha.1,
    hb.2.trans (hexp.trans (by linarith [ha.1]))⟩

/-- A faithful interface to proof.txt (8)-(9). The rate assumptions are
only on the open interval. The dual is over ALL real multipliers. -/
structure BayesInput (M : ℕ → ℝ) (HH GG : ℝ → ℝ)
    (E0 E1 : ℝ) (β : ℕ → ℝ) where
  A : ℝ → ℕ → ℝ
  B : ℝ → ℕ → ℝ
  scale_pos : ∀ k, 0 < M k
  scale_top : Tendsto M atTop atTop
  beta_pos : ∀ k, 0 < β k
  B_nonneg : ∀ r k, 0 ≤ B r k
  group_A_rate : ∀ r ∈ Ioo E0 E1, ExpRate M (A r) (HH r)
  group_B_rate : ∀ r ∈ Ioo E0 E1, ExpRate M (B r) (GG r)
  bracket_mono : ∀ k, Monotone (fun r => A r k - B r k)
  weighted_A_anti : ∀ k, Antitone (fun r => Real.exp (-r * M k) * A r k)
  dual : ∀ k, IsLUB
    (Set.range (fun r => Real.exp (-r * M k) * (A r k - B r k))) (β k)

/-- Finite-threshold bounds are derived from the dual, cancellation,
and monotonicity, rather than supplied as assumed exponent brackets. -/
theorem eventual_bayes_log_brackets {M β : ℕ → ℝ} {HH GG : ℝ → ℝ}
    {E0 E1 l u η : ℝ} (P : BayesInput M HH GG E0 E1 β)
    (hl : l ∈ Ioo E0 E1) (hu : u ∈ Ioo E0 E1)
    (hleft : GG l < HH l) (hright : HH u < GG u) (hη : 0 < η) :
    ∀ᶠ k in atTop,
      l + HH l - η ≤ -Real.log (β k) / M k ∧
      -Real.log (β k) / M k ≤ u + HH u + 2 * η := by
  have hdleft := eventual_halving P.scale_top
    (P.group_B_rate l hl) (P.group_A_rate l hl) hleft
  have hdright := eventual_halving P.scale_top
    (P.group_A_rate u hu) (P.group_B_rate u hu) hright
  filter_upwards [hdleft, hdright, P.group_A_rate l hl η hη,
    P.group_A_rate u hu η hη,
    P.scale_top.eventually (eventually_ge_atTop (Real.log 2 / η))]
    with k hdl hdr hal hau hm
  have hAl : 0 < P.A l k := (Real.exp_pos _).trans_le hal.1
  have hleftneg : P.A l k - P.B l k < 0 := by linarith [hdl.1, hdl.2]
  have hβupper : β k ≤ Real.exp (-l * M k) * P.A l k := by
    apply (P.dual k).2
    rintro _ ⟨r, rfl⟩
    by_cases hrl : r ≤ l
    · have hD := P.bracket_mono k hrl
      have hneg : P.A r k - P.B r k ≤ 0 := by linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans
        (mul_nonneg (Real.exp_pos _).le hAl.le)
    · have hterm : Real.exp (-r * M k) * (P.A r k - P.B r k) ≤
          Real.exp (-r * M k) * P.A r k :=
        mul_le_mul_of_nonneg_left (by linarith [P.B_nonneg r k]) (Real.exp_pos _).le
      exact hterm.trans (P.weighted_A_anti k (not_le.mp hrl).le)
  have hβlower : Real.exp (-u * M k) * (P.A u k / 2) ≤ β k := by
    have hdiff : P.A u k / 2 ≤ P.A u k - P.B u k := by linarith [hdr.2]
    exact (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le).trans
      ((P.dual k).1 (Set.mem_range_self u))
  have hupper : β k ≤ Real.exp (-(l + HH l - η) * M k) := by
    calc
      _ ≤ Real.exp (-l * M k) * Real.exp (-(HH l - η) * M k) :=
        hβupper.trans (mul_le_mul_of_nonneg_left hal.2 (Real.exp_pos _).le)
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  have hlower : Real.exp (-(u + HH u + η) * M k) / 2 ≤ β k := by
    calc
      _ = Real.exp (-u * M k) * (Real.exp (-(HH u + η) * M k) / 2) := by
        rw [← mul_div_assoc, ← Real.exp_add]
        congr 2 <;> ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith [hau.1])
        (Real.exp_pos _).le).trans hβlower
  have hlogupper := (Real.log_le_log_iff (P.beta_pos k) (Real.exp_pos _)).mpr hupper
  rw [Real.log_exp] at hlogupper
  have hloglower := (Real.log_le_log_iff
    (by positivity : 0 < Real.exp (-(u + HH u + η) * M k) / 2)
    (P.beta_pos k)).mpr hlower
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_exp] at hloglower
  have hm' : Real.log 2 ≤ η * M k := by
    have hh := (div_le_iff₀ hη).mp hm
    nlinarith
  constructor
  · apply (le_div_iff₀ (P.scale_pos k)).mpr
    nlinarith
  · apply (div_le_iff₀ (P.scale_pos k)).mpr
    nlinarith

/-- The scalar part of proof.txt section 4, including the additional r
in the exponent. No assertion about H-G at its zero is used. -/
theorem bayes_exponent_limit {C Q : ℝ → ℝ} {D a0 a1 rstar : ℝ}
    {M β : ℕ → ℝ} (R : TraceRegularity C Q D)
    (hrstar : rstar ∈ Ioo (D + a0) (D + a1))
    (hcross : H C a1 rstar = G Q a0 rstar)
    (P : BayesInput M (H C a1) (G Q a0) (D + a0) (D + a1) β) :
    Tendsto (fun k => -Real.log (β k) / M k) atTop
      (𝓝 (rstar + H C a1 rstar)) := by
  let f : ℝ → ℝ := fun r => r + H C a1 r
  have hf : Continuous f := continuous_id.add (continuous_H R a1)
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have hnear : ∀ᶠ r in 𝓝[<] rstar, z < f r :=
      (hf.continuousAt.eventually (eventually_gt_nhds hz)).filter_mono nhdsWithin_le_nhds
    have hin : ∀ᶠ r in 𝓝[<] rstar, D + a0 < r :=
      (eventually_gt_nhds hrstar.1).filter_mono nhdsWithin_le_nhds
    obtain ⟨l, hzl, hl0, hlstar⟩ := (hnear.and (hin.and self_mem_nhdsWithin)).exists
    have hl : l ∈ Ioo (D + a0) (D + a1) := ⟨hl0, hlstar.trans hrstar.2⟩
    obtain ⟨u, hsu, hu1⟩ := exists_between hrstar.2
    have hu : u ∈ Ioo (D + a0) (D + a1) := ⟨hrstar.1.trans hsu, hu1⟩
    have hleft : G Q a0 l < H C a1 l := by
      have hh := H_strict R hlstar hrstar.2
      have hg := G_strict R hl0 hlstar
      linarith
    have hright : H C a1 u < G Q a0 u := by
      have hh := H_strict R hsu hu1
      have hg := G_strict R hrstar.1 hsu
      linarith
    have hη : 0 < (f l - z) / 2 := by linarith
    filter_upwards [eventual_bayes_log_brackets P hl hu hleft hright hη] with k hk
    dsimp [f] at hzl
    dsimp [f] at hk
    linarith [hk.1]
  · intro z hz
    have hnear : ∀ᶠ r in 𝓝[>] rstar, f r < z :=
      (hf.continuousAt.eventually (eventually_lt_nhds hz)).filter_mono nhdsWithin_le_nhds
    have hin : ∀ᶠ r in 𝓝[>] rstar, r < D + a1 :=
      (eventually_lt_nhds hrstar.2).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, huz, hu1, hsu⟩ := (hnear.and (hin.and self_mem_nhdsWithin)).exists
    have hu : u ∈ Ioo (D + a0) (D + a1) := ⟨hrstar.1.trans hsu, hu1⟩
    obtain ⟨l, hl0, hls⟩ := exists_between hrstar.1
    have hl : l ∈ Ioo (D + a0) (D + a1) := ⟨hl0, hls.trans hrstar.2⟩
    have hleft : G Q a0 l < H C a1 l := by
      have hh := H_strict R hls hrstar.2
      have hg := G_strict R hl0 hls
      linarith
    have hright : H C a1 u < G Q a0 u := by
      have hh := H_strict R hsu hu1
      have hg := G_strict R hrstar.1 hsu
      linarith
    have hη : 0 < (z - f u) / 3 := by linarith
    filter_upwards [eventual_bayes_log_brackets P hl hu hleft hright hη] with k hk
    dsimp [f] at huz
    dsimp [f] at hk
    linarith [hk.2]

end YangCalibratedScalar
