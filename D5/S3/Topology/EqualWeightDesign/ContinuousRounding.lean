/- GID: D5/S3/Topology/EqualWeightDesign/ContinuousRounding
   generality: G
   mirror-B: D5/B/S3/Topology/EqualWeightDesign/ContinuousRounding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Continuous rounding along paths with a fixed tuple size and uniform error. -/

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open Set
open scoped BigOperators unitInterval

namespace D5.S3.Topology.EqualWeightDesign

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def step {b y : E} (p : Path b y) (t : ℝ) (j : ℕ) : E :=
  p (projIcc 0 1 zero_le_one (t - j))

private theorem step_before {b y : E} (p : Path b y) {t : ℝ} {j : ℕ}
    (hj : (j : ℝ) + 1 ≤ t) : step p t j = y := by
  rw [step, projIcc_eq_one.mpr (by linarith), p.target]

private theorem step_after {b y : E} (p : Path b y) {t : ℝ} {j : ℕ}
    (hj : t ≤ (j : ℝ)) : step p t j = b := by
  rw [step, projIcc_eq_zero.mpr (by linarith), p.source]

variable [NormedSpace ℝ E]

private theorem row_eq {b y : E} (p : Path b y) {R : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hR : ⌊t⌋₊ + 1 ≤ R) :
    ∑ j ∈ Finset.range R, (step p t j - b) =
      (⌊t⌋₊ : ℝ) • (y - b) + (step p t ⌊t⌋₊ - b) := by
  rw [← Finset.sum_subset (Finset.range_mono hR) (fun j _ hj => ?_)]
  · rw [Finset.sum_range_succ]
    congr 1
    calc
      _ = ∑ _j ∈ Finset.range ⌊t⌋₊, (y - b) := by
        apply Finset.sum_congr rfl
        intro j hj
        have h : (j : ℝ) + 1 ≤ (⌊t⌋₊ : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hj : j + 1 ≤ ⌊t⌋₊)
        rw [step_before p (h.trans (Nat.floor_le ht))]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  · have h : ⌊t⌋₊ + 1 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    have hc : (⌊t⌋₊ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    rw [step_after p ((Nat.lt_floor_add_one t).le.trans hc), sub_self]

/-- A fixed number of clamped path evaluations yields continuous sums. At parameters of
total mass R - m, each sum has exactly R points after padding with the base point.
The error from the affine sum is bounded independently of R. -/
theorem continuous_rounding {X : Type*} [TopologicalSpace X] {m R : ℕ}
    {Y : Set E} {b : E} (hb : b ∈ Y) (y : Fin m → E) (p : ∀ i, Path b (y i))
    (hp : ∀ i s, p i s ∈ Y) {B : ℝ} (hB : ∀ z ∈ Y, ‖z‖ ≤ B)
    (t : X → Fin m → ℝ) (hct : ∀ i, Continuous fun x => t x i)
    (ht : ∀ x i, 0 ≤ t x i) (hs : ∀ x, ∑ i, t x i = (R : ℝ) - m) :
    ∃ F : C(X, E), ∀ x,
      (∃ z : Fin R → Y, ∑ j, (z j : E) = F x) ∧
      ‖F x - ((R : ℝ) • b + ∑ i, t x i • (y i - b))‖ ≤ (m : ℝ) * (4 * B) := by
  classical
  let F : C(X, E) :=
    ⟨fun x => (R : ℝ) • b + ∑ i, ∑ j ∈ Finset.range R, (step (p i) (t x i) j - b), by
      apply continuous_const.add
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact ((p i).continuous.comp (continuous_projIcc.comp ((hct i).sub
        continuous_const))).sub continuous_const⟩
  refine ⟨F, fun x => ?_⟩
  let k (i : Fin m) := ⌊t x i⌋₊
  have hk (i : Fin m) : (k i : ℝ) ≤ t x i := Nat.floor_le (ht x i)
  have hbudget : ∑ i, (k i + 1) ≤ R := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hk i)
    rw [hs] at hsum
    have hc : ((∑ i, (k i + 1) : ℕ) : ℝ) = (∑ i, (k i : ℝ)) + m := by
      simp [Nat.cast_sum, Finset.sum_add_distrib]
    exact_mod_cast (show ((∑ i, (k i + 1) : ℕ) : ℝ) ≤ (R : ℝ) by linarith)
  have hrow (i : Fin m) : k i + 1 ≤ R :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (k j + 1))
      (Finset.mem_univ i)).trans hbudget
  have htrunc (i : Fin m) :
      ∑ j ∈ Finset.range R, (step (p i) (t x i) j - b) =
        ∑ j : Fin (k i + 1), (step (p i) (t x i) j - b) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => step (p i) (t x i) j - b) (k i + 1)]
    exact (row_eq (p i) (ht x i) (hrow i)).trans (row_eq (p i) (ht x i) le_rfl).symm
  constructor
  · let J := (Σ i, Fin (k i + 1)) ⊕ Fin (R - ∑ i, (k i + 1))
    let a : J → Y := Sum.elim
      (fun j => ⟨step (p j.1) (t x j.1) j.2, hp _ _⟩) (fun _ => ⟨b, hb⟩)
    have hc : Fintype.card J = R := by
      simp [J, Fintype.card_sigma, Nat.add_sub_of_le hbudget]
    let e : Fin R ≃ J := Fintype.equivOfCardEq (by simpa using hc.symm)
    refine ⟨a ∘ e, ?_⟩
    have hdisp : ∑ j : J, ((a j : E) - b) = ∑ i, ∑ j ∈ Finset.range R,
        (step (p i) (t x i) j - b) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [a, Sum.elim_inl, Sum.elim_inr, sub_self, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ => (htrunc i).symm
    have htotal : ∑ j : J, (a j : E) = (R : ℝ) • b + ∑ j : J, ((a j : E) - b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hc, Nat.cast_smul_eq_nsmul]
      abel
    calc
      ∑ j : Fin R, (a (e j) : E) = ∑ j : J, (a j : E) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = F x := by rw [htotal, hdisp]; rfl
  · change ‖((R : ℝ) • b + ∑ i, ∑ j ∈ Finset.range R, (step (p i) (t x i) j - b)) -
      ((R : ℝ) • b + ∑ i, t x i • (y i - b))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin m, (4 * B) := by
        apply Finset.sum_le_sum
        intro i _
        rw [row_eq (p i) (ht x i) (hrow i)]
        have he : (k i : ℝ) • (y i - b) + (step (p i) (t x i) (k i) - b) -
            t x i • (y i - b) =
            (step (p i) (t x i) (k i) - b) + ((k i : ℝ) - t x i) • (y i - b) := by
          rw [sub_smul]
          abel
        change ‖(k i : ℝ) • (y i - b) + (step (p i) (t x i) (k i) - b) -
          t x i • (y i - b)‖ ≤ _
        rw [he]
        have hb' := hB b hb
        have hy' : ‖y i‖ ≤ B := hB _ (by simpa only [Path.target] using hp i 1)
        have hz' : ‖step (p i) (t x i) (k i)‖ ≤ B := hB _ (hp _ _)
        have hcoeff : ‖(k i : ℝ) - t x i‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hk i))]
          have h := Nat.lt_floor_add_one (t x i)
          change t x i < (k i : ℝ) + 1 at h
          linarith
        calc
          _ ≤ ‖step (p i) (t x i) (k i) - b‖ +
              ‖((k i : ℝ) - t x i) • (y i - b)‖ := norm_add_le _ _
          _ ≤ 4 * B := by
            rw [norm_smul]
            have h := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (y i - b))
            have h₁ := norm_sub_le (step (p i) (t x i) (k i)) b
            have h₂ := norm_sub_le (y i) b
            linarith
      _ = _ := by simp [nsmul_eq_mul]

end D5.S3.Topology.EqualWeightDesign
