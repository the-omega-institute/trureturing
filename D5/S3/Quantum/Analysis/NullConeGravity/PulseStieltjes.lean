/- GID: D5/S3/Quantum/Analysis/NullConeGravity/PulseStieltjes
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/PulseStieltjes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual pulse Stieltjes integrals, strict positivity and power moments. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

Integration of the compact pulse potential against inverse powers gives
a positive adjoint kernel. Integration against powers gives the moments
of the same potential.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory

namespace D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes

/-- Pulse profile and its first two real derivative candidates. -/
structure Pulse where
  profile : ℝ → ℝ
  velocity : ℝ → ℝ
  acceleration : ℝ → ℝ

/-- The conformal pulse potential in the radiation background. -/
noncomputable def potential (p : Pulse) (s : ℝ) : ℝ :=
  p.acceleration s + 2 * p.velocity s / s

/-- The adjoint of the pulse operator applied to the inverse-power kernel. -/
noncomputable def stieltjesKernel (η : ℝ) (m : ℤ) (s : ℝ) : ℝ :=
  (η - s) ^ (-m - 2) *
    ((m : ℝ) * (m + 1) - 2 * m * ((η - s) / s) + 2 * ((η - s) / s) ^ 2)

private theorem affine_power_integral (p : Pulse) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hu : ∀ s ∈ Icc a b, HasDerivAt p.profile (p.velocity s) s)
    (hv : ∀ s ∈ Icc a b, HasDerivAt p.velocity (p.acceleration s) s)
    (hw : ContinuousOn p.acceleration (Icc a b))
    (hua : p.profile a = 0) (hub : p.profile b = 0)
    (hva : p.velocity a = 0) (hvb : p.velocity b = 0)
    (c d : ℝ) (n : ℤ) (hbase : ∀ s ∈ Icc a b, 0 < c * s + d) :
    (∫ s in a..b, potential p s * (c * s + d) ^ n) =
      ∫ s in a..b, p.profile s * (c * s + d) ^ (n - 2) *
        ((n : ℝ) * ((n : ℝ) - 1) * c ^ 2 -
          2 * (n : ℝ) * c * ((c * s + d) / s) + 2 * ((c * s + d) / s) ^ 2) := by
  let K (s : ℝ) := (c * s + d) ^ n
  let K₁ (s : ℝ) := (n : ℝ) * c * (c * s + d) ^ (n - 1)
  let K₂ (s : ℝ) := (n : ℝ) * ((n : ℝ) - 1) * c ^ 2 * (c * s + d) ^ (n - 2)
  let adj (s : ℝ) := K₂ s - 2 * K₁ s / s + 2 * K s / s ^ 2
  have hspos (s : ℝ) (hs : s ∈ Icc a b) : 0 < s := ha.trans_le hs.1
  have hK (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt K (K₁ s) s := by
    have h := (hasDerivAt_zpow n (c * s + d) (Or.inl (hbase s hs).ne')).comp s
      (((hasDerivAt_id s).const_mul c).add_const d)
    convert h using 1 <;> simp [K, K₁, Function.comp_def]
    ring
  have hK₁ (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt K₁ (K₂ s) s := by
    have h := ((hasDerivAt_zpow (n - 1) (c * s + d) (Or.inl (hbase s hs).ne')).comp s
      (((hasDerivAt_id s).const_mul c).add_const d)).const_mul ((n : ℝ) * c)
    have hexp : n - 1 - 1 = n - 2 := by ring
    convert h using 1 <;> simp [K₁, K₂, hexp]
    ring
  have hcK : ContinuousOn K (Icc a b) := fun s hs => (hK s hs).continuousAt.continuousWithinAt
  have hcK₁ : ContinuousOn K₁ (Icc a b) := fun s hs =>
    (hK₁ s hs).continuousAt.continuousWithinAt
  have hcK₂ : ContinuousOn K₂ (Icc a b) :=
    continuousOn_const.mul (((continuous_const.mul continuous_id).add
      continuous_const).continuousOn.zpow₀ (n - 2) (fun s hs => Or.inl (hbase s hs).ne'))
  have hcu : ContinuousOn p.profile (Icc a b) := fun s hs =>
    (hu s hs).continuousAt.continuousWithinAt
  have hcv : ContinuousOn p.velocity (Icc a b) := fun s hs =>
    (hv s hs).continuousAt.continuousWithinAt
  have hpot : ContinuousOn (potential p) (Icc a b) :=
    hw.add ((continuousOn_const.mul hcv).div continuousOn_id (fun s hs => (hspos s hs).ne'))
  have hadj : ContinuousOn adj (Icc a b) :=
    (hcK₂.sub ((continuousOn_const.mul hcK₁).div continuousOn_id
      (fun s hs => (hspos s hs).ne'))).add
      ((continuousOn_const.mul hcK).div (continuousOn_id.pow 2)
        (fun s hs => pow_ne_zero _ (hspos s hs).ne'))
  let flux (s : ℝ) := p.velocity s * K s - p.profile s * K₁ s + 2 * p.profile s * K s / s
  have hflux (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt flux (potential p s * K s - p.profile s * adj s) s := by
    have h := ((hv s hs).mul (hK s hs)).sub ((hu s hs).mul (hK₁ s hs))
    have hm := (((hu s hs).const_mul 2).mul (hK s hs)).div
      (hasDerivAt_id s) (hspos s hs).ne'
    convert h.add hm using 1
    · rfl
    · simp only [potential, adj, id_eq, Pi.mul_apply]
      field_simp [(hspos s hs).ne']
      ring
  rw [← uIcc_of_le hab.le] at hpot hcK hcu hadj
  have hft : (∫ s in a..b, potential p s * K s - p.profile s * adj s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hflux s (by simpa [uIcc_of_le hab.le] using hs))
      (((hpot.mul hcK).sub (hcu.mul hadj)).intervalIntegrable)]
    simp [flux, hua, hub, hva, hvb]
  have hf₁ : IntervalIntegrable (fun s => potential p s * K s) volume a b :=
    (hpot.mul hcK).intervalIntegrable
  have hf₂ : IntervalIntegrable (fun s => p.profile s * adj s) volume a b :=
    (hcu.mul hadj).intervalIntegrable
  rw [intervalIntegral.integral_sub hf₁ hf₂] at hft
  calc
    _ = ∫ s in a..b, p.profile s * adj s := sub_eq_zero.mp hft
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab.le] at hs
      have hn : c * s + d ≠ 0 := (hbase s hs).ne'
      have hfirst : (c * s + d) ^ (n - 1) = (c * s + d) ^ (n - 2) * (c * s + d) := by
        calc
          _ = (c * s + d) ^ ((n - 2) + (1 : ℤ)) := by congr 1; ring
          _ = _ := by rw [zpow_add₀ hn, zpow_one]
      have hsecond : (c * s + d) ^ n = (c * s + d) ^ (n - 2) * (c * s + d) ^ (2 : ℕ) := by
        rw [← zpow_natCast, ← zpow_add₀ hn]
        congr 1
        ring
      dsimp only [adj, K, K₁, K₂]
      rw [hfirst, hsecond]
      ring

/-- Actual Stieltjes kernel positivity and exact moments for the compact pulse. -/
theorem pulse_stieltjes (p : Pulse) :
    let observe := potential p
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ s ∈ Icc a b, HasDerivAt p.profile (p.velocity s) s) →
      (∀ s ∈ Icc a b, HasDerivAt p.velocity (p.acceleration s) s) →
      ContinuousOn p.acceleration (Icc a b) →
      p.profile a = 0 → p.profile b = 0 → p.velocity a = 0 → p.velocity b = 0 →
      (∀ η : ℝ, b < η → ∀ m : ℤ, 1 ≤ m →
        (∫ s in a..b, observe s * (η - s) ^ (-m)) =
          (∫ s in a..b, p.profile s * stieltjesKernel η m s) ∧
        ((∀ s ∈ Icc a b, 0 ≤ p.profile s) →
          (∃ s ∈ Icc a b, 0 < p.profile s) →
          0 < ∫ s in a..b, observe s * (η - s) ^ (-m))) ∧
      (∀ n : ℤ, (∫ s in a..b, observe s * s ^ n) =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * ∫ s in a..b, p.profile s * s ^ (n - 2)) := by
  dsimp only
  intro a b ha hab hu hv hw hua hub hva hvb
  constructor
  · intro η hη m hm
    have hid := affine_power_integral p ha hab hu hv hw hua hub hva hvb (-1) η (-m)
      (fun s hs => by linarith [hs.2])
    have hkey : (∫ s in a..b, potential p s * (η - s) ^ (-m)) =
        ∫ s in a..b, p.profile s * stieltjesKernel η m s := by
      simp only [neg_one_mul, neg_add_eq_sub] at hid
      rw [hid]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [stieltjesKernel, Int.cast_neg]
      ring
    refine ⟨hkey, ?_⟩
    intro hnonneg hpos
    rw [hkey]
    have hker (s : ℝ) (hs : s ∈ Icc a b) : 0 < stieltjesKernel η m s := by
      have hm' : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hm)
      have hm₂ : 0 < (m : ℝ) * ((m : ℝ) + 2) / 2 := by positivity
      unfold stieltjesKernel
      apply mul_pos (zpow_pos (sub_pos.mpr (hs.2.trans_lt hη)) _)
      nlinarith only [hm₂, sq_nonneg ((η - s) / s - (m : ℝ) / 2)]
    have hz : ContinuousOn (fun s : ℝ => η - s) (Icc a b) :=
      continuous_const.sub continuous_id |>.continuousOn
    have hzpow := hz.zpow₀ (-m - 2) (fun s hs => Or.inl (sub_pos.mpr (hs.2.trans_lt hη)).ne')
    have hquot := hz.div continuousOn_id (fun s hs => (ha.trans_le hs.1).ne')
    have hck : ContinuousOn (stieltjesKernel η m) (Icc a b) :=
      hzpow.mul ((continuousOn_const.sub (continuousOn_const.mul hquot)).add
        (continuousOn_const.mul (hquot.pow 2)))
    have hcu : ContinuousOn p.profile (Icc a b) := fun s hs =>
      (hu s hs).continuousAt.continuousWithinAt
    apply intervalIntegral.integral_pos hab (hcu.mul hck)
    · intro s hs
      have hss : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
      exact mul_nonneg (hnonneg s hss) (hker s hss).le
    · obtain ⟨s, hs, hh⟩ := hpos
      exact ⟨s, hs, mul_pos hh (hker s hs)⟩
  · intro n
    have hid := affine_power_integral p ha hab hu hv hw hua hub hva hvb 1 0 n
      (fun s hs => by simpa using ha.trans_le hs.1)
    simp only [one_mul, add_zero, one_pow, mul_one] at hid
    rw [hid, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab.le] at hs
    dsimp only
    rw [div_self (ha.trans_le hs.1).ne']
    ring

end D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes
