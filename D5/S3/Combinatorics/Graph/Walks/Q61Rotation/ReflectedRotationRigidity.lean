/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Rotation/ReflectedRotationRigidity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Rotation/ReflectedRotationRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Dynamics.Ergodic.AddCircleAdd]
   utility: none
   digest: A half-Lipschitz Bellman potential has a common slope in irrational rotation charts. -/
import OmegaBuild.Commands
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-! The derivative argument in section 2 of the reflected-rotation proof for
Meyerovitch–Young Q6.1. The Bellman input is the centered equality on regular
uncut steps. For a return label `s`, the branch sends `x` to `wordPhase A x [s]` and
the centered gain is `tau (A s) - c * ell s`.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Q61ReflectedRotationRigidity

/-- A real lift of an open rotation arc, with the inverse of the physical chart.
An isometric equivalence of `ℝ` allows both translations and reflections. -/
structure Chart where
  lo : ℝ
  hi : ℝ
  nonempty : lo < hi
  toPhysical : ℝ ≃ᵢ ℝ

/-- `X` extends the inverse of `J` to the circle. On each regular pair of
charts, `T i` is the physical branch and `gain i` is its centered gain.
The infinite-order hypothesis expresses irrationality of the phase rotation. -/
theorem reflected_rotation_rigidity {W a : ℝ} [Fact (0 < W)] {ι : Type*} [Nonempty ι]
    (charts : ι → Chart) (X : AddCircle W → ℝ) (cuts : Set (AddCircle W))
    (hcuts : cuts.Finite) (T : ι → ℝ → ℝ) (gain : ι → ℝ) {h : ℝ → ℝ}
    (hlip : LipschitzWith (1 / 2) h) (ha : addOrderOf (a : AddCircle W) = 0)
    (hchart : ∀ i t, t ∈ Ioo (charts i).lo (charts i).hi →
      X (t : AddCircle W) = (charts i).toPhysical t)
    (hcover : ∀ z ∉ cuts, ∃ i t, t ∈ Ioo (charts i).lo (charts i).hi ∧
      (t : AddCircle W) = z)
    (hconj : ∀ i j t v, t ∈ Ioo (charts i).lo (charts i).hi →
      v ∈ Ioo (charts j).lo (charts j).hi →
      (v : AddCircle W) = (t : AddCircle W) + (a : AddCircle W) →
      T i (X (t : AddCircle W)) = X (v : AddCircle W))
    (hbellman : ∀ i j t v, t ∈ Ioo (charts i).lo (charts i).hi →
      v ∈ Ioo (charts j).lo (charts j).hi →
      (v : AddCircle W) = (t : AddCircle W) + (a : AddCircle W) →
      h (X (t : AddCircle W)) - h (T i (X (t : AddCircle W))) = gain i) :
    ∃ k : ℝ, |k| ≤ 1 / 2 ∧ ∃ b : ι → ℝ, ∀ i x,
      (charts i).toPhysical.symm x ∈ Ioo (charts i).lo (charts i).hi →
      h x = k * (charts i).toPhysical.symm x + b i := by
  classical
  let F : ℝ → ℝ := fun t => h (X (t : AddCircle W))
  let D : AddCircle W → ℝ := fun z => deriv F (AddCircle.equivIoc W 0 z : ℝ)
  -- The ordinary derivative is independent of the choice of real representative.
  have hD (t : ℝ) : D (t : AddCircle W) = deriv F t := by
    let v : ℝ := AddCircle.equivIoc W 0 (t : AddCircle W)
    have hv : (v : AddCircle W) = (t : AddCircle W) := AddCircle.coe_equivIoc
    have hshift : (fun r : ℝ => F (r + (v - t))) = F := by
      funext r
      change h (X ((r + (v - t) : ℝ) : AddCircle W)) = h (X (r : AddCircle W))
      rw [AddCircle.coe_add, AddCircle.coe_sub, hv, sub_self, add_zero]
    have hd := deriv_comp_add_const F (v - t) t
    rw [hshift, show t + (v - t) = v by ring] at hd
    exact hd.symm
  have hDmeas : Measurable D := (measurable_deriv F).comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc W 0).measurable)
  have hrot : Ergodic (fun z : AddCircle W => z + (a : AddCircle W)) :=
    AddCircle.ergodic_add_right.mpr ha
  letI : Nontrivial (AddCircle W) := ⟨⟨(a : AddCircle W), 0, by
    intro hz
    simpa [hz] using ha⟩⟩
  have hregular : ∀ᵐ z ∂(volume : Measure (AddCircle W)),
      ∃ i t, t ∈ Ioo (charts i).lo (charts i).hi ∧ (t : AddCircle W) = z :=
    (hcuts.countable.ae_notMem volume).mono fun z hz => hcover z hz
  have hinvariant : D ∘ (fun z : AddCircle W => z + (a : AddCircle W)) =ᵐ[volume] D := by
    filter_upwards [hregular, hrot.toMeasurePreserving.quasiMeasurePreserving.ae hregular]
      with z hz hza
    obtain ⟨i, t, ht, htz⟩ := hz
    obtain ⟨j, v, hv, hvz⟩ := hza
    have htv : (v : AddCircle W) = (t : AddCircle W) + (a : AddCircle W) := by
      simpa only [htz] using hvz
    have hphase (r : ℝ) : ((r + (v - t) : ℝ) : AddCircle W) =
        (r : AddCircle W) + (a : AddCircle W) := by
      rw [AddCircle.coe_add, AddCircle.coe_sub, htv]
      abel
    have hnear : ∀ᶠ r in 𝓝 t, r + (v - t) ∈ Ioo (charts j).lo (charts j).hi := by
      have hc : Continuous (fun r : ℝ => r + (v - t)) := continuous_id.add continuous_const
      have hv' : t + (v - t) ∈ Ioo (charts j).lo (charts j).hi := by
        rwa [show t + (v - t) = v by ring]
      exact hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hv')
    -- On a neighborhood of this source phase, the target stays in chart `j`.
    have hlocal : F =ᶠ[𝓝 t] fun r => F (r + a) + gain i := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, hnear] with r hr hv'
      have hs := hbellman i j r (r + (v - t)) hr hv' (hphase r)
      have hc := hconj i j r (r + (v - t)) hr hv' (hphase r)
      change h (X (r : AddCircle W)) = h (X ((r + a : ℝ) : AddCircle W)) + gain i
      rw [AddCircle.coe_add, ← hphase r, ← hc]
      linarith only [hs]
    have hd := hlocal.deriv_eq
    rw [deriv_add_const, deriv_comp_add_const] at hd
    have htza : ((t + a : ℝ) : AddCircle W) = z + (a : AddCircle W) := by
      rw [AddCircle.coe_add, htz]
    change D (z + (a : AddCircle W)) = D z
    rw [← htza, ← htz]
    simpa only [hD] using hd.symm
  obtain ⟨k, hk⟩ := hrot.ae_eq_const_of_ae_eq_comp₀ hDmeas.nullMeasurable hinvariant
  -- A countable cover by translated fundamental intervals pulls the a.e. equality back.
  have hreal : ∀ᵐ t : ℝ, deriv F t = k := by
    have hinterval (q : ℚ) : ∀ᵐ t : ℝ, t ∈ Ioc (q : ℝ) ((q : ℝ) + W) → deriv F t = k := by
      apply ae_imp_of_ae_restrict
      have hq := (AddCircle.measurePreserving_mk W (q : ℝ)).quasiMeasurePreserving.ae hk
      exact hq.mono fun t ht => (hD t).symm.trans ht
    filter_upwards [ae_all_iff.mpr hinterval] with t ht
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self t (Fact.out : 0 < W))
    exact ht q ⟨hq₂, by linarith only [hq₁]⟩
  have hchartLip (i : ι) : LipschitzOnWith (1 / 2) F (Ioo (charts i).lo (charts i).hi) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (h (X (s : AddCircle W))) (h (X (t : AddCircle W))) ≤ _
    rw [hchart i s hs, hchart i t ht]
    simpa only [(charts i).toPhysical.dist_eq s t] using
      hlip.dist_le_mul ((charts i).toPhysical s) ((charts i).toPhysical t)
  have hincrement (i : ι) {s t : ℝ} (hs : s ∈ Ioo (charts i).lo (charts i).hi)
      (ht : t ∈ Ioo (charts i).lo (charts i).hi) : F t - F s = k * (t - s) := by
    have hsub : uIcc s t ⊆ Ioo (charts i).lo (charts i).hi :=
      (inferInstance : OrdConnected (Ioo (charts i).lo (charts i).hi)).uIcc_subset hs ht
    have hac := ((hchartLip i).mono hsub).absolutelyContinuousOnInterval
    calc
      F t - F s = ∫ r in s..t, deriv F r := hac.integral_deriv_eq_sub.symm
      _ = ∫ _ in s..t, k := intervalIntegral.integral_congr_ae (hreal.mono fun _ hr _ => hr)
      _ = k * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  let m (i : ι) := ((charts i).lo + (charts i).hi) / 2
  have hm (i : ι) : m i ∈ Ioo (charts i).lo (charts i).hi := by
    change (charts i).lo < m i ∧ m i < (charts i).hi
    dsimp only [m]
    constructor <;> linarith only [(charts i).nonempty]
  refine ⟨k, ?_, fun i => F (m i) - k * m i, ?_⟩
  · let i := Classical.choice (inferInstance : Nonempty ι)
    obtain ⟨s, hls, hsm⟩ := exists_between (hm i).1
    have hs : s ∈ Ioo (charts i).lo (charts i).hi := ⟨hls, hsm.trans (hm i).2⟩
    have hb := (hchartLip i).dist_le_mul (m i) (hm i) s hs
    simp only [Real.dist_eq, hincrement i hs (hm i), abs_mul, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat] at hb
    exact le_of_mul_le_mul_right hb (abs_pos.mpr (sub_ne_zero.mpr hsm.ne'))
  · intro i x hx
    let t := (charts i).toPhysical.symm x
    have ht : F t = h x := by
      change h (X (t : AddCircle W)) = h x
      rw [hchart i t hx, (charts i).toPhysical.apply_symm_apply x]
    change h x = k * t + (F (m i) - k * m i)
    calc
      h x = F t := ht.symm
      _ = F (m i) + k * (t - m i) := by linarith only [hincrement i (hm i) hx]
      _ = _ := by ring

end Q61ReflectedRotationRigidity
