/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedCutoff
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedCutoff
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: A weighted cutoff gives the attained capped two-moment certificate at each slope. -/

import D5.S3.Geometry.ProbabilityTransport.JointCappedDual
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace CostTransport.JointCappedCutoff

noncomputable section

variable {I : Type*} [Fintype I]

def cost (h d : I → ℝ) (m τ : ℝ) : ℝ :=
  m * τ + ∑ i, h i * max 0 (d i - τ)

def above (h d : I → ℝ) (τ : ℝ) : ℝ :=
  ∑ i, if τ < d i then h i else 0

def atLeast (h d : I → ℝ) (τ : ℝ) : ℝ :=
  ∑ i, if τ ≤ d i then h i else 0

private theorem positive_step (gap : I → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < gap i → ε ≤ gap i := by
  classical
  let sites := insert (1 : ℝ) ((univ.image gap).filter (fun x => 0 < x))
  have hs : sites.Nonempty := ⟨1, mem_insert_self _ _⟩
  refine ⟨sites.min' hs, ?_, ?_⟩
  · have hm := min'_mem sites hs
    rcases mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · exact (mem_filter.mp h).2
  · intro i hi
    exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), hi⟩))

private theorem right_bound (h d : I → ℝ) (hh : ∀ i, 0 ≤ h i) (m τ x : ℝ)
    (hτ : τ ≤ x) :
    (m - above h d τ) * (x - τ) ≤ cost h d m x - cost h d m τ := by
  classical
  have hpoint (i : I) :
      (if τ < d i then h i else 0) * (-(x - τ)) ≤
        h i * max 0 (d i - x) - h i * max 0 (d i - τ) := by
    by_cases hlt : τ < d i
    · rw [ite_eq_left hlt, max_eq_right (sub_nonneg.mpr hlt.le)]
      have hb := mul_le_mul_of_nonneg_left (le_max_right 0 (d i - x)) (hh i)
      linarith only [hb, show h i * (-(x - τ)) = h i * (d i - x) - h i * (d i - τ) by ring]
    · have hd := le_of_not_gt hlt
      rw [ite_eq_right hlt, zero_mul, max_eq_left (sub_nonpos.mpr hd),
        max_eq_left (sub_nonpos.mpr (hd.trans hτ)), mul_zero, sub_self]
  have hsum := sum_le_sum (fun i (_ : i ∈ univ) => hpoint i)
  rw [← sum_mul, sum_sub_distrib] at hsum
  unfold above cost
  linarith only [hsum, show (m - ∑ i, if τ < d i then h i else 0) * (x - τ) =
    m * x - m * τ + (∑ i, if τ < d i then h i else 0) * (-(x - τ)) by ring]

private theorem left_bound (h d : I → ℝ) (hh : ∀ i, 0 ≤ h i) (m τ x : ℝ)
    (hx : x ≤ τ) :
    (atLeast h d τ - m) * (τ - x) ≤ cost h d m x - cost h d m τ := by
  classical
  have hpoint (i : I) :
      (if τ ≤ d i then h i else 0) * (τ - x) ≤
        h i * max 0 (d i - x) - h i * max 0 (d i - τ) := by
    by_cases hle : τ ≤ d i
    · rw [ite_eq_left hle, max_eq_right (sub_nonneg.mpr hle),
        max_eq_right (sub_nonneg.mpr (hx.trans hle))]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hle, zero_mul, max_eq_left (sub_nonpos.mpr (le_of_not_ge hle)), mul_zero, sub_zero]
      exact mul_nonneg (hh i) (le_max_left _ _)
  have hsum := sum_le_sum (fun i (_ : i ∈ univ) => hpoint i)
  rw [← sum_mul, sum_sub_distrib] at hsum
  unfold atLeast cost
  rw [sub_mul]
  linarith only [hsum, show -(m * (τ - x)) = m * x - m * τ by ring]


private theorem right_step (h d : I → ℝ) (m τ ε : ℝ) (hε : 0 ≤ ε)
    (hstep : ∀ i, τ < d i → ε ≤ d i - τ) :
    cost h d m (τ + ε) - cost h d m τ = (m - above h d τ) * ε := by
  classical
  have hpoint (i : I) :
      h i * max 0 (d i - (τ + ε)) - h i * max 0 (d i - τ) =
        (if τ < d i then h i else 0) * (-ε) := by
    by_cases hlt : τ < d i
    · have hright : 0 ≤ d i - (τ + ε) := by linarith [hstep i hlt]
      rw [ite_eq_left hlt, max_eq_right hright, max_eq_right (sub_nonneg.mpr hlt.le)]
      ring
    · have hleft : d i ≤ τ := le_of_not_gt hlt
      have hright : d i - (τ + ε) ≤ 0 := by linarith
      simp [hlt, max_eq_left hright, max_eq_left (sub_nonpos.mpr hleft)]
  have hsum := sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => hpoint i)
  rw [← sum_mul, sum_sub_distrib] at hsum
  unfold cost above
  linarith only [hsum, show m * (τ + ε) = m * τ + m * ε by ring,
    show (m - ∑ i, if τ < d i then h i else 0) * ε =
      m * ε + (∑ i, if τ < d i then h i else 0) * (-ε) by ring]

private theorem left_step (h d : I → ℝ) (m τ ε : ℝ) (hε : 0 ≤ ε)
    (hstep : ∀ i, d i < τ → ε ≤ τ - d i) :
    cost h d m (τ - ε) - cost h d m τ = (atLeast h d τ - m) * ε := by
  classical
  have hpoint (i : I) :
      h i * max 0 (d i - (τ - ε)) - h i * max 0 (d i - τ) =
        (if τ ≤ d i then h i else 0) * ε := by
    by_cases hle : τ ≤ d i
    · have hleft : 0 ≤ d i - (τ - ε) := by linarith
      rw [ite_eq_left hle, max_eq_right hleft, max_eq_right (sub_nonneg.mpr hle)]
      ring
    · have hlt := lt_of_not_ge hle
      have hleft : d i - (τ - ε) ≤ 0 := by linarith [hstep i hlt]
      simp [hle, max_eq_left hleft, max_eq_left (sub_nonpos.mpr hlt.le)]
  have hsum := sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => hpoint i)
  rw [← sum_mul, sum_sub_distrib] at hsum
  unfold cost atLeast
  rw [sub_mul]
  linarith only [hsum, show m * (τ - ε) = m * τ - m * ε by ring]

private theorem cutoff_optimal_iff (h d : I → ℝ) (hh : ∀ i, 0 ≤ h i) (m τ : ℝ)
    (hτ : 0 ≤ τ) :
    IsMinOn (cost h d m) (Set.Ici 0) τ ↔
      above h d τ ≤ m ∧ (τ = 0 ∨ m ≤ atLeast h d τ) := by
  constructor
  · intro hmin
    obtain ⟨ε, hε, hstep⟩ := positive_step (fun i => d i - τ)
    have hdiff : 0 ≤ cost h d m (τ + ε) - cost h d m τ :=
      sub_nonneg.mpr (hmin (Set.mem_Ici.mpr (add_nonneg hτ hε.le)))
    rw [right_step h d m τ ε hε.le (fun i hi => hstep i (sub_pos.mpr hi))] at hdiff
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiff hε), ?_⟩
    by_cases hz : τ = 0
    · exact Or.inl hz
    · have hpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hz)
      obtain ⟨δ, hδ, hleft⟩ := positive_step (fun i => τ - d i)
      let step := min δ τ
      have hstep_pos : 0 < step := lt_min hδ hpos
      have hmem : τ - step ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (sub_nonneg.mpr (min_le_right δ τ))
      have hdiff : 0 ≤ cost h d m (τ - step) - cost h d m τ :=
        sub_nonneg.mpr (hmin hmem)
      rw [left_step h d m τ step hstep_pos.le (fun i hi =>
        (min_le_left δ τ).trans (hleft i (sub_pos.mpr hi)))] at hdiff
      exact Or.inr (sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiff hstep_pos))
  · rintro ⟨hr, hl⟩ x hx
    rcases le_total τ x with htx | hxt
    · exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr htx)).trans
        (right_bound h d hh m τ x htx))
    · rcases hl with rfl | hml
      · have heq := le_antisymm hxt (Set.mem_Ici.mp hx)
        subst x
        change cost h d m 0 ≤ cost h d m 0
        rfl
      · exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hml) (sub_nonneg.mpr hxt)).trans
          (left_bound h d hh m τ x hxt))


def topResidual {I : Type*} [Fintype I] [Nonempty I] (t F : I → ℝ) (b : ℝ) : ℝ := by
  classical
  exact (univ.image (fun i => F i - b * t i)).max' (univ_nonempty.image _)

def deficit {I : Type*} [Fintype I] [Nonempty I] (t F : I → ℝ) (b : ℝ) (i : I) : ℝ :=
  topResidual t F b - (F i - b * t i)

private theorem residual_le_top [Nonempty I] (t F : I → ℝ) (b : ℝ) (i : I) :
    F i - b * t i ≤ topResidual t F b := by
  classical
  unfold topResidual
  exact le_max' (univ.image (fun j => F j - b * t j)) _ (mem_image_of_mem _ (mem_univ i))

private theorem top_le [Nonempty I] (t F : I → ℝ) (b p : ℝ)
    (hp : ∀ i, F i - b * t i ≤ p) : topResidual t F b ≤ p := by
  classical
  unfold topResidual
  apply max'_le
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  exact hp i

private theorem affine_from_cutoff [Nonempty I] (t F h : I → ℝ) (rho b τ : ℝ) :
    let a := topResidual t F b - τ / 2
    let lambda := τ / 2
    (∀ i, F i - a - b * t i ≤ lambda) ∧
    cost h (deficit t F b) (rho / 2) τ =
      lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda) := by
  dsimp only
  refine ⟨fun i => by linarith [residual_le_top t F b i], ?_⟩
  unfold cost
  rw [show rho / 2 * τ = τ / 2 * rho by ring]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 2
  unfold deficit
  ring

private theorem cutoff_from_affine [Nonempty I] (t F h : I → ℝ)
    (hh : ∀ i, 0 ≤ h i) (rho a b lambda : ℝ) (hρ : 0 ≤ rho) (hlambda : 0 ≤ lambda)
    (hg : ∀ i, F i - a - b * t i ≤ lambda) :
    ∃ τ : ℝ, 0 ≤ τ ∧ cost h (deficit t F b) (rho / 2) τ ≤
      lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda) := by
  let τ := max 0 (topResidual t F b - a + lambda)
  have htop : topResidual t F b ≤ a + lambda := top_le t F b _ (fun i => by linarith [hg i])
  have hτ : τ ≤ 2 * lambda := max_le (by linarith) (by linarith)
  refine ⟨τ, le_max_left _ _, ?_⟩
  unfold cost
  apply add_le_add
  · calc
      rho / 2 * τ ≤ rho / 2 * (2 * lambda) := mul_le_mul_of_nonneg_left hτ (by linarith)
      _ = lambda * rho := by ring
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hh i)
    apply max_le_max le_rfl
    unfold deficit
    have h := le_max_right 0 (topResidual t F b - a + lambda)
    change topResidual t F b - a + lambda ≤ τ at h
    linarith


private theorem exists_best_cutoff [Nonempty I] (h d : I → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    ∃ τ : ℝ, 0 ≤ τ ∧ IsMinOn (cost h d m) (Set.Ici 0) τ := by
  classical
  let s := univ.image d
  have hs : s.Nonempty := univ_nonempty.image d
  let limit := max 0 (s.max' hs)
  have hlim : 0 ≤ limit := le_max_left _ _
  have hdi (i : I) : d i ≤ limit :=
    (le_max' s _ (mem_image_of_mem _ (mem_univ i))).trans (le_max_right _ _)
  have hcont : Continuous (cost h d m) := by
    unfold cost
    fun_prop
  obtain ⟨τ, hτ, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlim) hcont.continuousOn
  refine ⟨τ, hτ.1, ?_⟩
  intro x hx
  change cost h d m τ ≤ cost h d m x
  by_cases hxlim : x ≤ limit
  · exact hmin ⟨Set.mem_Ici.mp hx, hxlim⟩
  · have hxge := le_of_not_ge hxlim
    have heq (y : ℝ) (hy : limit ≤ y) : cost h d m y = m * y := by
      unfold cost
      simp [fun i => max_eq_left (sub_nonpos.mpr ((hdi i).trans hy))]
    have hbound : cost h d m limit ≤ cost h d m x := by
      rw [heq limit le_rfl, heq x hxge]
      exact mul_le_mul_of_nonneg_left hxge hm
    exact (hmin ⟨hlim, le_rfl⟩).trans hbound


private theorem fixed_slope_cutoff_iff [Nonempty I] (t F h : I → ℝ) (rho b τ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hρ : 0 ≤ rho) (hτ : 0 ≤ τ) :
    IsLeast {x : ℝ | ∃ a lambda : ℝ, 0 ≤ lambda ∧
          (∀ i, F i - a - b * t i ≤ lambda) ∧
          x = lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda)}
        (cost h (deficit t F b) (rho / 2) τ) ↔
      above h (deficit t F b) τ ≤ rho / 2 ∧ (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ) := by
  rw [← cutoff_optimal_iff h (deficit t F b) hh (rho / 2) τ hτ]
  constructor
  · intro hleast q hq
    change cost h (deficit t F b) (rho / 2) τ ≤ cost h (deficit t F b) (rho / 2) q
    obtain ⟨hg, hobj⟩ := affine_from_cutoff t F h rho b q
    apply hleast.2
    exact ⟨topResidual t F b - q / 2, q / 2, by linarith [Set.mem_Ici.mp hq], hg, hobj⟩
  · intro hmin
    obtain ⟨hg, hobj⟩ := affine_from_cutoff t F h rho b τ
    refine ⟨⟨topResidual t F b - τ / 2, τ / 2, by linarith, hg, hobj⟩, ?_⟩
    rintro x ⟨a, lambda, hlambda, hg, rfl⟩
    obtain ⟨q, hq, hcu⟩ := cutoff_from_affine t F h hh rho a b lambda hρ hlambda hg
    exact (show cost h (deficit t F b) (rho / 2) τ ≤ cost h (deficit t F b) (rho / 2) q
      from hmin (Set.mem_Ici.mpr hq)).trans hcu

private theorem exists_fixed_slope_cutoff [Nonempty I] (t F h : I → ℝ) (rho b : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hρ : 0 ≤ rho) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      above h (deficit t F b) τ ≤ rho / 2 ∧
      (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ) ∧
      IsLeast {x : ℝ | ∃ a lambda : ℝ, 0 ≤ lambda ∧
        (∀ i, F i - a - b * t i ≤ lambda) ∧
        x = lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda)}
          (cost h (deficit t F b) (rho / 2) τ) := by
  obtain ⟨τ, hτ, hmin⟩ := exists_best_cutoff h (deficit t F b) (rho / 2) (by linarith)
  obtain ⟨hr, hl⟩ := (cutoff_optimal_iff h (deficit t F b) hh (rho / 2) τ hτ).mp hmin
  exact ⟨τ, hτ, hr, hl, (fixed_slope_cutoff_iff t F h rho b τ hh hρ hτ).mpr ⟨hr, hl⟩⟩

/-- The attained affine dual can use a canonical weighted deficit cutoff at its slope. -/
theorem exists_primal_cutoff_dual {n : ℕ} (t F h : Fin (n + 1) → ℝ) (rho : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hρ : 0 ≤ rho) :
    (∀ b τ : ℝ, 0 ≤ τ →
      (IsLeast {x : ℝ | ∃ a lambda : ℝ, 0 ≤ lambda ∧
        (∀ i, F i - a - b * t i ≤ lambda) ∧
        x = lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda)}
          (cost h (deficit t F b) (rho / 2) τ) ↔
        above h (deficit t F b) τ ≤ rho / 2 ∧
          (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ))) ∧
    (∀ b : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧
      above h (deficit t F b) τ ≤ rho / 2 ∧
      (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ) ∧
      IsLeast {x : ℝ | ∃ a lambda : ℝ, 0 ≤ lambda ∧
        (∀ i, F i - a - b * t i ≤ lambda) ∧
        x = lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda)}
          (cost h (deficit t F b) (rho / 2) τ)) ∧
    ∃ value : ℝ,
      IsGreatest {p : ℝ | ∃ u : Fin (n + 1) → ℝ, (∑ i, u i) = 0 ∧
        (∑ i, t i * u i) = 0 ∧ (∀ i, 0 ≤ h i + u i) ∧
        (∑ i, |u i|) ≤ rho ∧ (∑ i, F i * u i) = p} value ∧
      IsLeast {x : ℝ | ∃ b τ : ℝ, 0 ≤ τ ∧
        above h (deficit t F b) τ ≤ rho / 2 ∧
        (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ) ∧
        x = cost h (deficit t F b) (rho / 2) τ} value := by
  refine ⟨fun b τ hτ => fixed_slope_cutoff_iff t F h rho b τ hh hρ hτ,
    fun b => exists_fixed_slope_cutoff t F h rho b hh hρ, ?_⟩
  obtain ⟨value, hp, hd⟩ := CostTransport.JointCappedDual.exists_primal_affine_dual t F h rho hh hρ
  obtain ⟨a, b, lambda, hlambda, hg, hv⟩ := hd.1
  obtain ⟨τ, hτ, hcu⟩ := cutoff_from_affine t F h hh rho a b lambda hρ hlambda hg
  have lower (b' τ' : ℝ) (hτ' : 0 ≤ τ') : value ≤ cost h (deficit t F b') (rho / 2) τ' := by
    obtain ⟨hg', hobj⟩ := affine_from_cutoff t F h rho b' τ'
    apply hd.2
    exact ⟨topResidual t F b' - τ' / 2, b', τ' / 2, by linarith, hg', hobj⟩
  have hcost : value = cost h (deficit t F b) (rho / 2) τ :=
    le_antisymm (lower b τ hτ) (hcu.trans_eq hv.symm)
  have hmin : IsMinOn (cost h (deficit t F b) (rho / 2)) (Set.Ici 0) τ := by
    intro q hq
    change cost h (deficit t F b) (rho / 2) τ ≤ cost h (deficit t F b) (rho / 2) q
    rw [← hcost]
    exact lower b q (Set.mem_Ici.mp hq)
  obtain ⟨hr, hl⟩ := (cutoff_optimal_iff h (deficit t F b) hh (rho / 2) τ hτ).mp hmin
  refine ⟨value, hp, ⟨⟨b, τ, hτ, hr, hl, hcost⟩, ?_⟩⟩
  rintro x ⟨b', τ', hτ', _, _, rfl⟩
  exact lower b' τ' hτ'




end
end CostTransport.JointCappedCutoff
