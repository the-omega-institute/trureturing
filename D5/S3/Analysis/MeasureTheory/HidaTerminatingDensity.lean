/- GID: D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity
   generality: I
   mirror-B: D5/B/S3/Analysis/MeasureTheory/HidaTerminatingDensity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Hida's irrational terminating positions are Euclidean dense in the initial domain. -/

import D5.S3.Analysis.MeasureTheory.HidaTerminatingMeasure
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational

/-! # Density of the irrational terminating positions in Hida's additive Euclid game -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity

open HidaTerminatingMeasure
  (positionDomain digit branch groupedStep rationalPlane irrationalTerminatingPositions)

private theorem strict_rational_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {p : ℝ × ℝ} (hp : p ∈ positionDomain) (hpU : p ∈ U) :
    ∃ r : ℚ × ℚ, ((r.1 : ℝ), (r.2 : ℝ)) ∈ U ∧
      0 < (r.2 : ℝ) ∧ (r.2 : ℝ) < (r.1 : ℝ) ∧ (r.1 : ℝ) < 1 := by
  let g (s : ℝ) : ℝ × ℝ :=
    ((1 - s) * p.1 + s / 2, (1 - s) * p.2 + s / 4)
  have hscale : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
  have hg : Continuous g :=
    ((hscale.mul continuous_const).add (continuous_id.div_const 2)).prodMk
      ((hscale.mul continuous_const).add (continuous_id.div_const 4))
  have hg₀ : g 0 = p := by simp [g]
  have hgU : g 0 ∈ U := by rw [hg₀]; exact hpU
  have hnear : g ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds (hU.mem_nhds hgU)
  have hright : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ U :=
    mem_nhdsWithin_of_mem_nhds hnear
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨s, hsU, hs₀, hs₁⟩ := (hright.and hsmall).exists
  rcases hp with ⟨hp₀, hp₁, hp₂⟩
  have hscale₀ : 0 ≤ 1 - s := sub_nonneg.mpr hs₁.le
  have hmargin₀ := mul_nonneg hscale₀ hp₀
  have hmargin₁ := mul_nonneg hscale₀ (sub_nonneg.mpr hp₁)
  have hmargin₂ := mul_nonneg hscale₀ (sub_nonneg.mpr hp₂.le)
  have hgs₀ : 0 < (g s).2 := by
    change 0 < (1 - s) * p.2 + s / 4
    linarith only [hmargin₀, hs₀]
  have hgs₁ : (g s).2 < (g s).1 := by
    change (1 - s) * p.2 + s / 4 < (1 - s) * p.1 + s / 2
    linarith only [hmargin₁, hs₀]
  have hgs₂ : (g s).1 < 1 := by
    change (1 - s) * p.1 + s / 2 < 1
    linarith only [hmargin₂, hs₀]
  let V : Set (ℝ × ℝ) := {z | z ∈ U ∧ 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1}
  have hV : IsOpen V :=
    hU.inter ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const)))
  have hgV : g s ∈ V := ⟨hsU, hgs₀, hgs₁, hgs₂⟩
  have hRat : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hPlane : Dense rationalPlane := by
    simpa only [DenseRange, rationalPlane, Prod.map_def] using hRat.prodMap hRat
  obtain ⟨z, hzRat, hzV⟩ := hPlane.inter_nhds_nonempty (hV.mem_nhds hgV)
  obtain ⟨r, rfl⟩ := hzRat
  exact ⟨r, hzV⟩

private theorem digit_eq_iff {p : ℝ × ℝ} (hy : 0 < p.2) (k : ℤ) :
    digit p = k ↔ 0 ≤ (branch k p).2 ∧ (branch k p).2 < p.2 := by
  change ⌈(1 - p.1) / p.2⌉ = k ↔
    0 ≤ p.1 + (k : ℝ) * p.2 - 1 ∧ p.1 + (k : ℝ) * p.2 - 1 < p.2
  rw [Int.ceil_eq_iff, lt_div_iff₀ hy, div_le_iff₀ hy, sub_mul, one_mul]
  constructor
  · rintro ⟨hhi, hlo⟩
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

/-- On a fixed positive grid, strictly decreasing second numerators build a
local curve on which the same branches reach the terminal edge. -/
private theorem grid_curve (D : ℕ) (hD : 0 < (D : ℝ)) (m : ℕ) :
    ∀ (p : ℝ × ℝ) (a b : ℤ), b.toNat = m →
      0 ≤ p.2 → p.2 < p.1 → p.1 < 1 →
      (D : ℝ) * p.1 = (a : ℝ) → (D : ℝ) * p.2 = (b : ℝ) →
      ∃ (n : ℕ) (t₀ : ℝ) (F : ℝ → ℝ × ℝ), Continuous F ∧ F t₀ = p ∧
        ∀ᶠ t in 𝓝 t₀, F t ∈ positionDomain ∧ groupedStep^[n] (F t) = (t, 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p a b hm hy hyx hx hax hby
    by_cases hz : p.2 = 0
    · refine ⟨0, p.1, fun t => (t, 0), continuous_id.prodMk continuous_const, ?_, ?_⟩
      · exact Prod.ext rfl hz.symm
      · have hx₀ : 0 < p.1 := by simpa only [hz] using hyx
        filter_upwards [Ioo_mem_nhds hx₀ hx] with t ht
        exact ⟨⟨le_rfl, ht.1.le, ht.2⟩, rfl⟩
    · have hy₀ : 0 < p.2 := lt_of_le_of_ne hy (fun h => hz h.symm)
      let k := digit p
      let c : ℤ := a + k * b - (D : ℤ)
      have hrem := (digit_eq_iff hy₀ k).mp (show digit p = k from rfl)
      have hc : (D : ℝ) * (branch k p).2 = (c : ℝ) := by
        change (D : ℝ) * (p.1 + (k : ℝ) * p.2 - 1) =
          ((a + k * b - (D : ℤ) : ℤ) : ℝ)
        simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        rw [← hax, ← hby]
        ring
      have hb₀ : 0 < b := by
        apply (Int.cast_pos (R := ℝ)).mp
        rw [← hby]
        exact mul_pos hD hy₀
      have hcb : c < b := by
        apply (Int.cast_lt (R := ℝ)).mp
        rw [← hc, ← hby]
        exact mul_lt_mul_of_pos_left hrem.2 hD
      have hdrop : c.toNat < m := by
        rw [← hm]
        exact (Int.toNat_lt_toNat hb₀).2 hcb
      obtain ⟨n, t₀, G, hG, hcenter, hlocal⟩ :=
        ih c.toNat hdrop (branch k p) b c rfl hrem.1 hrem.2 (hyx.trans hx) hby hc
      let F (t : ℝ) : ℝ × ℝ :=
        (1 + (G t).2 - (k : ℝ) * (G t).1, (G t).1)
      have hF : Continuous F :=
        ((continuous_const.add hG.snd).sub (continuous_const.mul hG.fst)).prodMk hG.fst
      have hFcenter : F t₀ = p := by
        change (1 + (G t₀).2 - (k : ℝ) * (G t₀).1, (G t₀).1) = p
        rw [hcenter]
        apply Prod.ext
        · change 1 + (p.1 + (k : ℝ) * p.2 - 1) - (k : ℝ) * p.2 = p.1
          ring
        · rfl
      have hFy₀ : ∀ᶠ t in 𝓝 t₀, 0 < (F t).2 :=
        continuous_const.continuousAt.eventually_lt hF.snd.continuousAt (by rw [hFcenter]; exact hy₀)
      have hFyx : ∀ᶠ t in 𝓝 t₀, (F t).2 < (F t).1 :=
        hF.snd.continuousAt.eventually_lt hF.fst.continuousAt (by rw [hFcenter]; exact hyx)
      have hFx : ∀ᶠ t in 𝓝 t₀, (F t).1 < 1 :=
        hF.fst.continuousAt.eventually_lt continuous_const.continuousAt (by rw [hFcenter]; exact hx)
      have hGyx : ∀ᶠ t in 𝓝 t₀, (G t).2 < (G t).1 :=
        hG.snd.continuousAt.eventually_lt hG.fst.continuousAt (by rw [hcenter]; exact hrem.2)
      refine ⟨n + 1, t₀, F, hF, hFcenter, ?_⟩
      filter_upwards [hlocal, hFy₀, hFyx, hFx, hGyx] with t ht ht₀ htyx htx hGstrict
      have hbranch : branch k (F t) = G t := by
        apply Prod.ext
        · rfl
        · change 1 + (G t).2 - (k : ℝ) * (G t).1 + (k : ℝ) * (G t).1 - 1 = (G t).2
          ring
      have hdigit : digit (F t) = k := (digit_eq_iff ht₀ k).mpr (by
        rw [hbranch]
        exact ⟨ht.1.1, hGstrict⟩)
      have hstep : groupedStep (F t) = G t := by
        rw [groupedStep, ite_eq_right ht₀.ne', hdigit, hbranch]
      refine ⟨⟨ht₀.le, htyx.le, htx⟩, ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      exact ht.2

private theorem den_mul_cast (r : ℚ) : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
    congrArg (fun x : ℚ => (x : ℝ)) (Rat.den_mul_eq_num r)

private theorem groupedStep_mapsTo_rationalPlane :
    MapsTo groupedStep rationalPlane rationalPlane := by
  intro p hp
  obtain ⟨r, rfl⟩ := hp
  let z : ℝ × ℝ := ((r.1 : ℝ), (r.2 : ℝ))
  change groupedStep z ∈ rationalPlane
  by_cases hz : z.2 = 0
  · rw [groupedStep, ite_eq_left hz]
    exact ⟨r, rfl⟩
  · let k := digit z
    rw [groupedStep, ite_eq_right hz]
    refine ⟨(r.2, r.1 + (k : ℚ) * r.2 - 1), ?_⟩
    change ((r.2 : ℝ), ((r.1 + (k : ℚ) * r.2 - 1 : ℚ) : ℝ)) =
      ((r.2 : ℝ), (r.1 : ℝ) + (k : ℝ) * (r.2 : ℝ) - 1)
    simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_one]

/-- Every Euclidean neighborhood of an allowed start contains an all-play
terminating position outside the image of the rational plane. -/
theorem result :
    ∀ p : ℝ × ℝ, p ∈ positionDomain →
      ∀ ε : ℝ, 0 < ε →
        ∃ q : ℝ × ℝ, q ∈ irrationalTerminatingPositions ∧
          dist (WithLp.toLp 2 p) (WithLp.toLp 2 q) < ε := by
  intro p hp ε hε
  let E : ℝ × ℝ → WithLp 2 (ℝ × ℝ) := WithLp.toLp 2
  let B : Set (ℝ × ℝ) := {z | dist (E p) (E z) < ε}
  have hE : Continuous E := WithLp.prod_continuous_toLp 2 ℝ ℝ
  have hB : IsOpen B := isOpen_lt (continuous_const.dist hE) continuous_const
  have hpB : p ∈ B := by
    change dist (E p) (E p) < ε
    rwa [dist_self]
  obtain ⟨r, hrB, hry₀, hryx, hrx⟩ := strict_rational_mem hB hp hpB
  let z : ℝ × ℝ := ((r.1 : ℝ), (r.2 : ℝ))
  let D : ℕ := r.1.den * r.2.den
  let a : ℤ := r.1.num * (r.2.den : ℤ)
  let b : ℤ := r.2.num * (r.1.den : ℤ)
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos r.1.den_pos r.2.den_pos)
  have hax : (D : ℝ) * z.1 = (a : ℝ) := by
    change ((r.1.den * r.2.den : ℕ) : ℝ) * (r.1 : ℝ) =
      ((r.1.num * (r.2.den : ℤ) : ℤ) : ℝ)
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    rw [← den_mul_cast r.1]
    ring
  have hby : (D : ℝ) * z.2 = (b : ℝ) := by
    change ((r.1.den * r.2.den : ℕ) : ℝ) * (r.2 : ℝ) =
      ((r.2.num * (r.1.den : ℤ) : ℤ) : ℝ)
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    rw [← den_mul_cast r.2]
    ring
  obtain ⟨n, t₀, F, hF, hcenter, horbit⟩ :=
    grid_curve D hD b.toNat z a b rfl hry₀.le hryx hrx hax hby
  have hFcenter : F t₀ ∈ B := by
    rw [hcenter]
    exact hrB
  have hFball : F ⁻¹' B ∈ 𝓝 t₀ := hF.continuousAt.preimage_mem_nhds (hB.mem_nhds hFcenter)
  have hnear : {t | F t ∈ positionDomain ∧ groupedStep^[n] (F t) = (t, 0) ∧ F t ∈ B} ∈ 𝓝 t₀ := by
    filter_upwards [horbit, hFball] with t ht hball
    exact ⟨ht.1, ht.2, hball⟩
  obtain ⟨t, htIrr, htDomain, htOrbit, htBall⟩ := dense_irrational.inter_nhds_nonempty hnear
  have htZero : (groupedStep^[n] (F t)).2 = 0 := congrArg Prod.snd htOrbit
  have htNotRat : F t ∉ rationalPlane := by
    intro hrat
    have hterminal := groupedStep_mapsTo_rationalPlane.iterate n hrat
    rw [htOrbit] at hterminal
    obtain ⟨r', hr'⟩ := hterminal
    exact htIrr ⟨r'.1, congrArg Prod.fst hr'⟩
  exact ⟨F t, ⟨⟨htDomain, ⟨n, htZero⟩⟩, htNotRat⟩, htBall⟩

end D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity
