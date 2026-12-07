/- GID: D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/LaviConvexEntrywise
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Uniform blocks maximize convex entrywise objectives under a rank cap. -/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex entrywise objectives at bounded rank

Yair Lavi, *Vector Packing and Sharp Bounds for Matrices of Bounded Rank*,
[arXiv:2612.02539v1, §6.4](https://arxiv.org/html/2612.02539v1#S6.SS4)
asks about general convex entrywise objectives and powers above two.
Row elimination, a convex perspective and column rounding give a dominating block matrix.
For real powers at least two, singletons and one large block attain the bound.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

/-! ## Uniform blocks from labelings -/

namespace LaviBlocks

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- The number of indices with label `b`. -/
def fiberSize (c : ι → κ) (b : κ) : ℕ :=
  (Finset.univ.filter (fun i => c i = b)).card

/-- Each occupied fiber gives a constant square block with unit row and column sums. -/
noncomputable def blockMatrix (c : ι → κ) : Matrix ι ι ℝ :=
  fun i j => if c j = c i then (fiberSize c (c i) : ℝ)⁻¹ else 0

private theorem sum_fiber_const (c : ι → κ) (b : κ) (a : ℝ) :
    (∑ i, if c i = b then a else 0) = (fiberSize c b : ℝ) * a := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, fiberSize]

private theorem blockMatrix_mem_doublyStochastic [DecidableEq ι] (c : ι → κ) :
    blockMatrix c ∈ doublyStochastic ℝ ι := by
  have hrow (i : ι) : (∑ j, blockMatrix c i j) = 1 := by
    have hsize : 0 < (fiberSize c (c i) : ℝ) := by
      apply Nat.cast_pos.mpr
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    calc
      _ = (fiberSize c (c i) : ℝ) * (fiberSize c (c i) : ℝ)⁻¹ := sum_fiber_const c (c i) _
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hsize)
  refine mem_doublyStochastic_iff_sum.mpr ⟨?_, hrow, ?_⟩
  · intro i j
    unfold blockMatrix
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  · intro j
    calc
      (∑ i, blockMatrix c i j) = ∑ i, blockMatrix c j i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : c j = c i
        · simp only [blockMatrix, ite_eq_left h, ite_eq_left h.symm]
          rw [h]
        · simp only [blockMatrix, ite_eq_right h, ite_eq_right (Ne.symm h)]
      _ = 1 := hrow j

/-- The block matrix factors through the label type. -/
private theorem rank_blockMatrix_le [Fintype κ] (c : ι → κ) :
    (blockMatrix c).rank ≤ Fintype.card κ := by
  let U : Matrix ι κ ℝ := fun i b => if b = c i then 1 else 0
  let V : Matrix κ ι ℝ := fun b j => if c j = b then (fiberSize c b : ℝ)⁻¹ else 0
  have hfactor : blockMatrix c = U * V := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (c i) (Finset.mem_univ _)]
    · simp [U, V, blockMatrix]
    · intro b _ hb
      simp [U, hb]
  rw [hfactor]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

private theorem sum_centered_row (c : ι → κ) (f : ℝ → ℝ) (i : ι) :
    (∑ j, (f (blockMatrix c i j) - f 0)) =
      (fiberSize c (c i) : ℝ) * (f ((fiberSize c (c i) : ℝ)⁻¹) - f 0) := by
  calc
    _ = ∑ j, if c j = c i then f ((fiberSize c (c i) : ℝ)⁻¹) - f 0 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : c j = c i <;> simp [blockMatrix, h]
    _ = _ := sum_fiber_const c (c i) _

/-- Centering at `f 0` gives a sum over labels. Empty fibers have zero weight. -/
private theorem sum_blockMatrix_centered [Fintype κ] (c : ι → κ) (f : ℝ → ℝ) :
    (∑ i, ∑ j, (f (blockMatrix c i j) - f 0)) =
      ∑ b, (fiberSize c b : ℝ) ^ (2 : ℕ) * (f ((fiberSize c b : ℝ)⁻¹) - f 0) := by
  let contribution (b : κ) : ℝ := (fiberSize c b : ℝ) * (f ((fiberSize c b : ℝ)⁻¹) - f 0)
  calc
    _ = ∑ i, contribution (c i) := Finset.sum_congr rfl (fun i _ => sum_centered_row c f i)
    _ = ∑ b, ∑ _i ∈ Finset.univ.filter (fun i => c i = b), contribution b :=
      (Finset.sum_fiberwise' Finset.univ c contribution).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [Finset.sum_const, nsmul_eq_mul, fiberSize, contribution, pow_two, mul_assoc]

/-- The entrywise objective is the centered fiber sum plus `f 0` for every entry. -/
private theorem sum_blockMatrix [Fintype κ] (c : ι → κ) (f : ℝ → ℝ) :
    (∑ i, ∑ j, f (blockMatrix c i j)) =
      (Fintype.card ι : ℝ) ^ (2 : ℕ) * f 0 +
        ∑ b, (fiberSize c b : ℝ) ^ (2 : ℕ) * (f ((fiberSize c b : ℝ)⁻¹) - f 0) := by
  have h := sum_blockMatrix_centered c f
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  simpa only [pow_two, mul_assoc, add_comm] using (sub_eq_iff_eq_add.mp h)

end LaviBlocks

/-! ## Reducing row support by linear dependence -/

namespace Lavi64.RowWeights

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The rows with strictly positive weight. -/
private noncomputable def positiveRows (t : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0 < t i)

private theorem mem_positiveRows {t : ι → ℝ} {i : ι} :
    i ∈ positiveRows t ↔ 0 < t i := by simp [positiveRows]

/-- Use a dependence on the positive rows to move one weight to zero. -/
private theorem pivot (A : Matrix ι κ ℝ) (c t : ι → ℝ)
    (hrow : ∀ i, (∑ j, A i j) = 1)
    (ht : ∀ i, 0 ≤ t i)
    (hrank : A.rank < (positiveRows t).card) :
    ∃ u : ι → ℝ,
      (∀ i, 0 ≤ u i) ∧ positiveRows u ⊂ positiveRows t ∧
      (∀ j, (∑ i, u i * A i j) = ∑ i, t i * A i j) ∧
      (∑ i, t i * c i) ≤ ∑ i, u i * c i := by
  classical
  let s := positiveRows t
  let B : Matrix ↥s κ ℝ := A.submatrix Subtype.val id
  have hdep : ¬ LinearIndepOn ℝ A.row (s : Set ι) := by
    intro hind
    change LinearIndependent ℝ B.row at hind
    apply (not_le_of_gt hrank)
    calc
      s.card = Fintype.card ↥s := (Fintype.card_coe s).symm
      _ = B.rank := (LinearIndependent.rank_matrix hind).symm
      _ ≤ A.rank := Matrix.rank_submatrix_le A (Subtype.val : ↥s → ι) (id : κ → κ)
  obtain ⟨z, hz, i₀, hi₀, hzi₀⟩ := (not_linearIndepOn_finset_iff (s := s)).mp hdep
  have hzcol (j : κ) : (∑ i ∈ s, z i * A i j) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
      Pi.zero_apply] using congrFun hz j
  let rawScore : ℝ := ∑ i ∈ s, z i * c i
  let sign : ℝ := if 0 ≤ rawScore then 1 else -1
  let d (i : ι) : ℝ := if i ∈ s then sign * z i else 0
  have d_zero (i : ι) (hi : i ∉ s) : d i = 0 := ite_eq_right hi
  have hsign : sign ≠ 0 := by
    by_cases h : 0 ≤ rawScore <;> simp [sign, h]
  have extend_sum (a : ι → ℝ) :
      (∑ i, d i * a i) = sign * (∑ i ∈ s, z i * a i) := by
    calc
      (∑ i, d i * a i) = ∑ i ∈ s, d i * a i := (Finset.sum_subset (Finset.subset_univ s)
          (fun i _ hi => by rw [d_zero i hi, zero_mul])).symm
      _ = ∑ i ∈ s, sign * (z i * a i) :=
        Finset.sum_congr rfl (fun i hi => by simp [d, hi, mul_assoc])
      _ = _ := (Finset.mul_sum s (fun i => z i * a i) sign).symm
  have hker (j : κ) : (∑ i, d i * A i j) = 0 := by
    rw [extend_sum (fun i => A i j), hzcol j, mul_zero]
  have hscore : 0 ≤ ∑ i, d i * c i := by
    rw [extend_sum c]
    change 0 ≤ sign * rawScore
    by_cases h : 0 ≤ rawScore
    · rw [show sign = 1 by simp [sign, h], one_mul]
      exact h
    · rw [show sign = -1 by simp [sign, h], neg_one_mul]
      exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))
  have hmass : (∑ i, d i) = 0 := by
    calc
      (∑ i, d i) = ∑ i, d i * (∑ j, A i j) :=
        Finset.sum_congr rfl (fun i _ => by rw [hrow i, mul_one])
      _ = ∑ i, ∑ j, d i * A i j := Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
      _ = ∑ j, ∑ i, d i * A i j := Finset.sum_comm
      _ = 0 := by simp [hker]
  have hdne : ∃ i ∈ (Finset.univ : Finset ι), d i ≠ 0 :=
    ⟨i₀, Finset.mem_univ _, by
      simpa [d, hi₀] using mul_ne_zero hsign hzi₀⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero d hmass hdne
  let negative := Finset.univ.filter (fun i => d i < 0)
  let ratio (i : ι) : ℝ := t i / (-d i)
  have hnegative : negative.Nonempty := ⟨i, by simp [negative, hi]⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image negative ratio hnegative
  have hpneg : d p < 0 := by simpa [negative] using hp
  have hps : p ∈ s := by
    by_contra h
    exact (ne_of_lt hpneg) (d_zero p h)
  let ε := ratio p
  have hε : 0 < ε := div_pos (mem_positiveRows.mp hps) (neg_pos.mpr hpneg)
  let u (i : ι) : ℝ := t i + ε * d i
  have hu (i : ι) : 0 ≤ u i := by
    by_cases hi : d i < 0
    · have hbound : ε * (-d i) ≤ t i := (le_div_iff₀ (neg_pos.mpr hi)).mp
          (hmin i (by simp [negative, hi]))
      calc
        0 ≤ t i - ε * (-d i) := sub_nonneg.mpr hbound
        _ = u i := by simp [u, sub_eq_add_neg]
    · exact add_nonneg (ht i) (mul_nonneg hε.le (le_of_not_gt hi))
  have hup : u p = 0 := by
    have hcancel : ε * (-d p) = t p := div_mul_cancel₀ (t p) (ne_of_gt (neg_pos.mpr hpneg))
    calc
      u p = t p - ε * (-d p) := by simp [u, sub_eq_add_neg]
      _ = 0 := sub_eq_zero.mpr hcancel.symm
  have hsub : positiveRows u ⊆ positiveRows t := by
    intro i hi
    by_contra h
    apply h
    apply mem_positiveRows.mpr
    simpa [u, d_zero i h] using (mem_positiveRows.mp hi)
  have hstrict : positiveRows u ⊂ positiveRows t := (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨p, hps, by simp [mem_positiveRows, hup]⟩
  have update_sum (a : ι → ℝ) :
      (∑ i, u i * a i) = (∑ i, t i * a i) + ε * (∑ i, d i * a i) := by
    calc
      (∑ i, u i * a i) = ∑ i, (t i * a i + ε * (d i * a i)) :=
        Finset.sum_congr rfl (fun i _ => by simp only [u, add_mul, mul_assoc])
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨u, hu, hstrict, ?_, ?_⟩
  · intro j
    rw [update_sum (fun i => A i j), hker j, mul_zero, add_zero]
  · rw [update_sum c]
    exact le_add_of_nonneg_right (mul_nonneg hε.le hscore)

/-- For a matrix with unit row sums, reduce the positive support of nonnegative
row weights to at most the matrix rank while preserving each weighted column sum
and weakly increasing the weighted score. -/
private theorem exists_weights (A : Matrix ι κ ℝ) (c t : ι → ℝ)
    (hrow : ∀ i, (∑ j, A i j) = 1)
    (ht : ∀ i, 0 ≤ t i) :
    ∃ u : ι → ℝ,
      (∀ i, 0 ≤ u i) ∧ positiveRows u ⊆ positiveRows t ∧
      (positiveRows u).card ≤ A.rank ∧
      (∀ j, (∑ i, u i * A i j) = ∑ i, t i * A i j) ∧
      (∑ i, t i * c i) ≤ ∑ i, u i * c i := by
  classical
  have reduce : ∀ s : Finset ι, ∀ w : ι → ℝ, positiveRows w = s → (∀ i, 0 ≤ w i) →
      ∃ u : ι → ℝ,
        (∀ i, 0 ≤ u i) ∧ positiveRows u ⊆ positiveRows w ∧
        (positiveRows u).card ≤ A.rank ∧
        (∀ j, (∑ i, u i * A i j) = ∑ i, w i * A i j) ∧
        (∑ i, w i * c i) ≤ ∑ i, u i * c i := by
    refine Finset.strongInduction ?_
    intro s ih w hs hw
    by_cases h : s.card ≤ A.rank
    · exact ⟨w, hw, fun _ hi => hi, by simpa only [hs] using h, fun _ => rfl, le_rfl⟩
    · have hlarge : A.rank < (positiveRows w).card := by simpa only [hs] using lt_of_not_ge h
      obtain ⟨v, hv, hvsmall, hvcol, hvscore⟩ := pivot A c w hrow hw hlarge
      have hvsmall' : positiveRows v ⊂ s := by simpa only [hs] using hvsmall
      obtain ⟨u, hu, husub, hurank, hucol, huscore⟩ := ih (positiveRows v) hvsmall' v rfl hv
      exact ⟨u, hu, husub.trans (Finset.ssubset_iff_subset_ne.mp hvsmall).1,
        hurank, fun j => (hucol j).trans (hvcol j), hvscore.trans huscore⟩
  exact reduce (positiveRows t) t rfl ht

end Lavi64.RowWeights

/-! ## Convex perspective and column rounding -/

namespace LaviPerspective

variable {I J : Type*}

/-- The perspective of the entrywise objective on a row. At zero mass the outer factor is zero. -/
private noncomputable def rowPerspective [Fintype J] (f : ℝ → ℝ) (x : J → ℝ) : ℝ :=
  (∑ j, x j) * (∑ j, f (x j / (∑ k, x k)))

private theorem le_row_mass [Fintype J] {x : J → ℝ} (hx : 0 ≤ x) (j : J) :
    x j ≤ ∑ k, x k := Finset.single_le_sum (f := x) (fun k _ => hx k) (Finset.mem_univ j)

private theorem normalized_mem_Icc [Fintype J] {x : J → ℝ} (hx : 0 ≤ x) (j : J) :
    x j / (∑ k, x k) ∈ Set.Icc (0 : ℝ) 1 := by
  have hmass : 0 ≤ ∑ k, x k := Finset.sum_nonneg (fun k _ => hx k)
  refine ⟨div_nonneg (hx j) hmass, ?_⟩
  rcases hmass.eq_or_lt with hzero | hpos
  · simp only [← hzero, div_zero, zero_le_one]
  · exact (div_le_one hpos).2 (le_row_mass hx j)

private theorem mass_mul_normalized [Fintype J] {x : J → ℝ} (hx : 0 ≤ x) (j : J) :
    (∑ k, x k) * (x j / (∑ k, x k)) = x j :=
  mul_div_cancel_of_imp' fun h => le_antisymm (by simpa only [h] using le_row_mass hx j) (hx j)

/-- The mixing weights for the normalized coordinates account for each row's mass. -/
private theorem convexOn_rowPerspective [Fintype J] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    ConvexOn ℝ (Set.Ici (0 : J → ℝ)) (rowPerspective f) := by
  refine ⟨convex_Ici (𝕜 := ℝ) (0 : J → ℝ), ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  let s : ℝ := ∑ j, x j
  let t : ℝ := ∑ j, y j
  let m : ℝ := a * s + b * t
  have hs : 0 ≤ s := Finset.sum_nonneg (fun j _ => hx j)
  have ht : 0 ≤ t := Finset.sum_nonneg (fun j _ => hy j)
  have has : 0 ≤ a * s := mul_nonneg ha hs
  have hbt : 0 ≤ b * t := mul_nonneg hb ht
  have hmass : (∑ j, (a * x j + b * y j)) = m := by
    simp only [m, s, t, Finset.sum_add_distrib, Finset.mul_sum]
  change
    (∑ j, (a * x j + b * y j)) *
        (∑ j, f ((a * x j + b * y j) / (∑ k, (a * x k + b * y k)))) ≤
      a * (s * (∑ j, f (x j / s))) + b * (t * (∑ j, f (y j / t)))
  rw [hmass, ← mul_assoc a s, ← mul_assoc b t]
  by_cases hm : m = 0
  · have hzero : a * s + b * t = 0 := hm
    have hax : a * s = 0 := le_antisymm (by
      simpa only [add_zero, hzero] using add_le_add (le_refl (a * s)) hbt) has
    have hby : b * t = 0 := le_antisymm (by
      simpa only [zero_add, hzero] using add_le_add has (le_refl (b * t))) hbt
    simp [hm, hax, hby]
  have hmpos : 0 < m := lt_of_le_of_ne (add_nonneg has hbt) (Ne.symm hm)
  have hweights : a * s / m + b * t / m = 1 := by
    rw [← add_div]
    exact div_self hm
  have hcancel (u : ℝ) : m * (u / m) = u := mul_div_cancel_of_imp' (fun h => (hm h).elim)
  have hcoord (j : J) :
      (a * x j + b * y j) / m = (a * s / m) * (x j / s) + (b * t / m) * (y j / t) := by
    have hxj : s * (x j / s) = x j := mass_mul_normalized hx j
    have hyj : t * (y j / t) = y j := mass_mul_normalized hy j
    calc
      _ = (a * (s * (x j / s)) + b * (t * (y j / t))) / m := by rw [hxj, hyj]
      _ = _ := by
        simp only [div_eq_mul_inv]
        ring
  calc
    m * (∑ j, f ((a * x j + b * y j) / m)) =
        ∑ j, m * f ((a * x j + b * y j) / m) := Finset.mul_sum _ _ _
    _ ≤ ∑ j, (a * s * f (x j / s) + b * t * f (y j / t)) := by
      apply Finset.sum_le_sum
      intro j _
      have hj :
          f ((a * s / m) * (x j / s) + (b * t / m) * (y j / t)) ≤
            (a * s / m) * f (x j / s) + (b * t / m) * f (y j / t) := by
        simpa only [smul_eq_mul] using
          hf.2 (normalized_mem_Icc hx j) (normalized_mem_Icc hy j)
            (div_nonneg has hmpos.le) (div_nonneg hbt hmpos.le) hweights
      calc
        _ ≤ m * ((a * s / m) * f (x j / s) + (b * t / m) * f (y j / t)) := by
          rw [hcoord j]
          exact mul_le_mul_of_nonneg_left hj hmpos.le
        _ = _ := by
          rw [mul_add, ← mul_assoc m (a * s / m), ← mul_assoc m (b * t / m),
            hcancel (a * s), hcancel (b * t)]
    _ = (a * s) * (∑ j, f (x j / s)) + (b * t) * (∑ j, f (y j / t)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Scaling a unit-mass row scales its entrywise objective in the perspective. -/
private theorem rowPerspective_smul_of_sum_eq_one [Fintype J] (f : ℝ → ℝ) {x : J → ℝ}
    (hx : ∑ j, x j = 1) (w : ℝ) :
    rowPerspective f (w • x) = w * (∑ j, f (x j)) := by
  have hmass : (∑ j, w * x j) = w := by rw [← Finset.mul_sum, hx, mul_one]
  simp only [rowPerspective, Pi.smul_apply, smul_eq_mul, hmass]
  by_cases hw : w = 0
  · simp [hw]
  have hcancel (j : J) : w * x j / w = x j := mul_div_cancel_left_of_imp (fun h => (hw h).elim)
  simp only [hcancel]

/-- The sum of the row perspectives of a matrix stored column-first. -/
private noncomputable def matrixPerspective [Fintype I] [Fintype J] (f : ℝ → ℝ)
    (Q : J → I → ℝ) : ℝ := ∑ i, rowPerspective f (fun j => Q j i)

private theorem convexOn_matrixPerspective [Fintype I] [Fintype J] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    ConvexOn ℝ (Set.Ici (0 : J → I → ℝ)) (matrixPerspective f) := by
  refine ⟨convex_Ici (𝕜 := ℝ) (0 : J → I → ℝ), ?_⟩
  intro X hX Y hY a b ha hb hab
  change 0 ≤ X at hX
  change 0 ≤ Y at hY
  have hsum :
      (∑ i, rowPerspective f (fun j => (a • X + b • Y) j i)) ≤
        ∑ i, (a * rowPerspective f (fun j => X j i) + b * rowPerspective f (fun j => Y j i)) := by
    apply Finset.sum_le_sum
    intro i _
    exact (convexOn_rowPerspective hf).2
      (show (fun j => X j i) ∈ Set.Ici (0 : J → ℝ) from fun j => hX j i)
      (show (fun j => Y j i) ∈ Set.Ici (0 : J → ℝ) from fun j => hY j i)
      ha hb hab
  simpa only [matrixPerspective, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib] using hsum

/-- A column-stochastic matrix can be rounded to one chosen row per column
while weakly increasing any convex objective on the nonnegative cone. -/
private theorem exists_column_rounding [Fintype I] [Finite J] [DecidableEq I]
    {F : (J → I → ℝ) → ℝ} (hF : ConvexOn ℝ (Set.Ici (0 : J → I → ℝ)) F)
    (Q : J → I → ℝ) (hNonneg : 0 ≤ Q) (hSum : ∀ j, ∑ i, Q j i = 1) :
    ∃ σ : J → I, F Q ≤ F (fun j => Pi.single (σ j) 1) := by
  let e : I → I → ℝ := fun i => Pi.single i 1
  let V : Set (J → I → ℝ) := Set.univ.pi (fun _ => Set.range e)
  have hHull : Q ∈ convexHull ℝ V := by
    refine mem_convexHull_pi (s := (Set.univ : Set J)) (t := fun _ => Set.range e)
      (fun j _ => ?_)
    exact mem_convexHull_of_exists_fintype (Q j) e (hNonneg j) (hSum j)
      (fun i => Set.mem_range_self i) (pi_eq_sum_univ' (Q j)).symm
  have hVertices : V ⊆ Set.Ici (0 : J → I → ℝ) := by
    intro R hR
    change R ∈ Set.univ.pi (fun _ : J => Set.range e) at hR
    change 0 ≤ R
    intro j
    obtain ⟨i, hi⟩ := Set.mem_univ_pi.mp hR j
    rw [← hi]
    exact (Pi.single_nonneg (α := fun _ : I => ℝ) (i := i)).2 zero_le_one
  obtain ⟨R, hR, hle⟩ := hF.exists_ge_of_mem_convexHull hVertices hHull
  change R ∈ Set.univ.pi (fun _ : J => Set.range e) at hR
  have hChoice (j : J) : ∃ i : I, e i = R j := Set.mem_univ_pi.mp hR j
  let σ : J → I := fun j => Classical.choose (hChoice j)
  have hσ : (fun j => Pi.single (σ j) (1 : ℝ)) = R := by
    funext j
    exact Classical.choose_spec (hChoice j)
  refine ⟨σ, ?_⟩
  rw [hσ]
  exact hle

/-- The number of columns assigned to a row by the rounding. -/
private def assignedCount [Fintype J] [DecidableEq I] (σ : J → I) (i : I) : ℕ :=
  (Finset.univ.filter (fun j => σ j = i)).card

/-- The shifted objective of a rounded row depends only on its assigned column count.
The formula also gives zero for an empty row. -/
private theorem rowPerspective_column_rounding [Fintype J] [DecidableEq I]
    (f : ℝ → ℝ) (σ : J → I) (i : I) :
    rowPerspective (fun u => f u - f 0) (fun j => Pi.single (M := fun _ : I => ℝ) (σ j) 1 i) =
      (assignedCount σ i : ℝ) ^ 2 * (f (1 / (assignedCount σ i : ℝ)) - f 0) := by
  let s : ℝ := assignedCount σ i
  have hentry (j : J) :
      Pi.single (M := fun _ : I => ℝ) (σ j) 1 i = if σ j = i then 1 else 0 := by
    by_cases h : σ j = i
    · simp [h]
    · rw [ite_eq_right h, Pi.single_eq_of_ne' h]
  have hmass : (∑ j, Pi.single (M := fun _ : I => ℝ) (σ j) 1 i) = s := by
    simp only [hentry, Finset.sum_boole, s, assignedCount]
  have hterm (j : J) :
      f (Pi.single (M := fun _ : I => ℝ) (σ j) 1 i / s) - f 0 =
        if σ j = i then f (1 / s) - f 0 else 0 := by
    rw [hentry]
    by_cases h : σ j = i <;> simp [h]
  unfold rowPerspective
  rw [hmass]
  change
    s * (∑ j, (f (Pi.single (M := fun _ : I => ℝ) (σ j) 1 i / s) - f 0)) = s ^ 2 * (f (1 / s) - f 0)
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change s * (s * (f (1 / s) - f 0)) = s ^ 2 * (f (1 / s) - f 0)
  rw [pow_two, mul_assoc]

/-- Rounding bounds the shifted matrix objective by the sum of the rounded row values. -/
private theorem exists_column_rounding_bound [Fintype I] [Fintype J] [DecidableEq I]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (Q : J → I → ℝ) (hNonneg : 0 ≤ Q) (hSum : ∀ j, ∑ i, Q j i = 1) :
    ∃ σ : J → I, matrixPerspective (fun u => f u - f 0) Q ≤
      ∑ i, (assignedCount σ i : ℝ) ^ 2 * (f (1 / (assignedCount σ i : ℝ)) - f 0) := by
  have hshift : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => f u - f 0) :=
    hf.sub (concaveOn_const (f 0) hf.1)
  obtain ⟨σ, hσ⟩ :=
    exists_column_rounding (convexOn_matrixPerspective (I := I) (J := J) hshift) Q hNonneg hSum
  refine ⟨σ, ?_⟩
  calc
    _ ≤ matrixPerspective (fun u => f u - f 0) (fun j => Pi.single (σ j) 1) := hσ
    _ = _ := by
      unfold matrixPerspective
      exact Finset.sum_congr rfl (fun i _ => rowPerspective_column_rounding f σ i)

end LaviPerspective

/-! ## Power sums over block sizes -/

namespace LaviPowerBound

private theorem block_rpow {x p : ℝ} (hx : 0 < x) :
    x ^ (2 : ℕ) * (x⁻¹) ^ p = x ^ (2 - p) := by
  have hexponent : -p + ((2 : ℕ) : ℝ) = 2 - p := by
    rw [Nat.cast_ofNat, sub_eq_add_neg, add_comm]
  calc
    x ^ (2 : ℕ) * (x⁻¹) ^ p = x ^ (-p) * x ^ (2 : ℕ) := by
      rw [Real.rpow_neg_eq_inv_rpow, mul_comm]
    _ = x ^ (-p + ((2 : ℕ) : ℝ)) := (Real.rpow_add_natCast (ne_of_gt hx) (-p) 2).symm
    _ = x ^ (2 - p) := by rw [hexponent]

/-- Empty labels contribute zero even when the exponent is zero. -/
private theorem sum_block_rpow {ι : Type*} (S : Finset ι) (s : ι → ℕ) (p : ℝ) :
    (∑ i ∈ S, (s i : ℝ) ^ (2 : ℕ) * ((s i : ℝ)⁻¹) ^ p) =
      ∑ i ∈ S.filter (fun i => 0 < s i), (s i : ℝ) ^ (2 - p) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < s i
  · rw [ite_eq_left hi]
    exact block_rpow (Nat.cast_pos.mpr hi)
  · simp [Nat.eq_zero_of_not_pos hi]

private theorem rpow_merge {a b q : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : q ≤ 0) :
    a ^ q + b ^ q ≤ 1 + (a + b - 1) ^ q := by
  have haPow := Real.rpow_le_one_of_one_le_of_nonpos ha hq
  have hbPow := Real.rpow_le_one_of_one_le_of_nonpos hb hq
  have hbase : a + b - 1 ≤ a * b := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hpos : 0 < a + b - 1 := by linarith only [ha, hb]
  calc
    a ^ q + b ^ q ≤ 1 + a ^ q * b ^ q := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr haPow) (sub_nonneg.mpr hbPow)]
    _ = 1 + (a * b) ^ q := by rw [Real.mul_rpow (zero_le_one.trans ha) (zero_le_one.trans hb)]
    _ ≤ 1 + (a + b - 1) ^ q := add_le_add_right (Real.rpow_le_rpow_of_nonpos hpos hbase hq) 1

private theorem rpow_sum_shifted_le {ι : Type*} (S : Finset ι) (d : ι → ℝ) {q : ℝ}
    (hd : ∀ i ∈ S, 0 ≤ d i) (hq : q ≤ 0) :
    (∑ i ∈ S, (1 + d i) ^ q) ≤ (S.card : ℝ) - 1 + (1 + ∑ i ∈ S, d i) ^ q := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S hi ih =>
    obtain ⟨hdi, hds⟩ := (Finset.forall_mem_cons hi (fun j => 0 ≤ d j)).mp hd
    have htail : 0 ≤ ∑ j ∈ S, d j := Finset.sum_nonneg hds
    have hmerge := rpow_merge
      (show 1 ≤ 1 + d i from le_add_of_nonneg_right hdi)
      (show 1 ≤ 1 + ∑ j ∈ S, d j from le_add_of_nonneg_right htail) hq
    have hbase : (1 + d i) + (1 + ∑ j ∈ S, d j) - 1 = 1 + (d i + ∑ j ∈ S, d j) := by linarith
    rw [hbase] at hmerge
    simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih hds, hmerge]

private theorem rpow_partition_le {ι : Type*} (S : Finset ι) (s : ι → ℝ)
    {n q : ℝ} {r : ℕ}
    (hs : ∀ i ∈ S, 1 ≤ s i) (hsum : (∑ i ∈ S, s i) = n)
    (hk : S.card ≤ r) (hr : (r : ℝ) ≤ n) (hq : q ≤ 0) :
    (∑ i ∈ S, s i ^ q) ≤ (r : ℝ) - 1 + (n - (r : ℝ) + 1) ^ q := by
  have hshift : (∑ i ∈ S, (s i - 1)) = n - (S.card : ℝ) := by
    simp only [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_one]
  have hparts : (∑ i ∈ S, (1 + (s i - 1)) ^ q) = ∑ i ∈ S, s i ^ q := by
    apply Finset.sum_congr rfl
    intro i _
    have hbase : 1 + (s i - 1) = s i := by linarith
    rw [hbase]
  have hbound := rpow_sum_shifted_le S (fun i => s i - 1)
    (fun i hi => sub_nonneg.mpr (hs i hi)) hq
  rw [hparts, hshift, add_comm 1 (n - (S.card : ℝ))] at hbound
  have hcard : (S.card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk
  have hpos : 0 < n - (r : ℝ) + 1 := by linarith only [hr]
  have hbase : n - (r : ℝ) + 1 ≤ n - (S.card : ℝ) + 1 := by linarith only [hcard]
  have hpow := Real.rpow_le_rpow_of_nonpos hpos hbase hq
  linarith only [hbound, hcard, hpow]

private theorem block_partition_power_le {ι : Type*} (S : Finset ι) (s : ι → ℕ)
    {n r : ℕ} {p : ℝ} (hsum : (∑ i ∈ S, s i) = n)
    (hk : (S.filter (fun i => 0 < s i)).card ≤ r) (hr : r ≤ n) (hp : 2 ≤ p) :
    (∑ i ∈ S, (s i : ℝ) ^ (2 : ℕ) * ((s i : ℝ)⁻¹) ^ p) ≤
      (r : ℝ) - 1 + ((n : ℝ) - (r : ℝ) + 1) ^ (2 - p) := by
  have hfiltered : (∑ i ∈ S.filter (fun i => 0 < s i), s i) = n := by
    rw [Finset.sum_filter, ← hsum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < s i
    · rw [ite_eq_left hi]
    · exact (ite_eq_right hi).trans (Nat.eq_zero_of_not_pos hi).symm
  rw [sum_block_rpow]
  refine rpow_partition_le _ (fun i => (s i : ℝ)) ?_ ?_ hk (Nat.cast_le.mpr hr)
    (sub_nonpos.mpr hp)
  · intro i hi
    exact Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2)
  · rw [← Nat.cast_sum, hfiltered]

end LaviPowerBound

/-! ## Convex maximum and sharp power bound -/

namespace LaviResult

open Lavi64.RowWeights (positiveRows mem_positiveRows)
open LaviBlocks (blockMatrix fiberSize)
open LaviPerspective (assignedCount matrixPerspective)

/-- The objective of the block matrix defined by a labeling. -/
noncomputable def fiberObjective {n r : ℕ} (f : ℝ → ℝ) (c : Fin n → Fin r) : ℝ :=
  (n : ℝ) ^ (2 : ℕ) * f 0 +
    ∑ b, (fiberSize c b : ℝ) ^ (2 : ℕ) * (f ((fiberSize c b : ℝ)⁻¹) - f 0)

private theorem blockMatrix_objective {n r : ℕ} (f : ℝ → ℝ) (c : Fin n → Fin r) :
    (∑ i, ∑ j, f (blockMatrix c i j)) = fiberObjective f c := by
  simpa only [fiberObjective, Fintype.card_fin] using LaviBlocks.sum_blockMatrix c f

private theorem blockMatrix_rank {n r : ℕ} (c : Fin n → Fin r) :
    (blockMatrix c).rank ≤ r := by
  simpa only [Fintype.card_fin] using LaviBlocks.rank_blockMatrix_le c

private theorem sum_assignedCount_embedding {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (e : I ↪ Fin r) (σ : Fin n → I) (g : ℕ → ℝ) (hg : g 0 = 0) :
    (∑ i, g (assignedCount σ i)) = ∑ b, g (fiberSize (fun j => e (σ j)) b) := by
  let c : Fin n → Fin r := fun j => e (σ j)
  have hfiber (i : I) : fiberSize c (e i) = assignedCount σ i := by
    unfold fiberSize assignedCount
    apply congrArg Finset.card
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
    exact ⟨fun h => e.injective h, fun h => congrArg (fun a => e a) h⟩
  have hzero (b : Fin r) (hb : b ∉ Finset.univ.map e) : fiberSize c b = 0 := by
    unfold fiberSize
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro j _ h
    exact hb (Finset.mem_map.mpr ⟨σ j, Finset.mem_univ _, h⟩)
  calc
    (∑ i, g (assignedCount σ i)) = ∑ i, g (fiberSize c (e i)) :=
      Finset.sum_congr rfl (fun i _ => congrArg g (hfiber i).symm)
    _ = ∑ b ∈ Finset.univ.map e, g (fiberSize c b) :=
      (Finset.sum_map Finset.univ e (fun b => g (fiberSize c b))).symm
    _ = ∑ b, g (fiberSize c b) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      rw [hzero b hb, hg]

/-- Every feasible matrix is dominated by the objective of a labeling into at most `r` blocks. -/
private theorem exists_dominating_labeling {n r : ℕ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (hrank : A.rank ≤ r) :
    ∃ c : Fin n → Fin r, (∑ i, ∑ j, f (A i j)) ≤ fiberObjective f c := by
  classical
  obtain ⟨hA0, hrow, hcol⟩ := mem_doublyStochastic_iff_sum.mp hA
  let score (i : Fin n) : ℝ := ∑ j, (f (A i j) - f 0)
  obtain ⟨u, hu, _, hsupp, hcols, hscore⟩ :=
    Lavi64.RowWeights.exists_weights A score (fun _ => 1) hrow (fun _ => zero_le_one)
  let support := positiveRows u
  have hcard : Fintype.card support ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hsupp.trans hrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have sum_on_support (g : Fin n → ℝ) :
      (∑ i : support, u i * g i) = ∑ i, u i * g i := by
    calc
      (∑ i : support, u i * g i) = ∑ i ∈ support, u i * g i :=
        Finset.sum_coe_sort support (fun i : Fin n => u i * g i)
      _ = ∑ i, u i * g i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hnot : ¬ 0 < u i := fun hp => hi (mem_positiveRows.mpr hp)
        rw [le_antisymm (le_of_not_gt hnot) (hu i), zero_mul]
  let Q (j : Fin n) (i : support) : ℝ := u i * A i j
  have hQ0 : 0 ≤ Q := fun j i => mul_nonneg (hu i) (hA0 i j)
  have hQsum (j : Fin n) : (∑ i, Q j i) = 1 := by
    calc
      (∑ i, Q j i) = ∑ i, u i * A i j := sum_on_support (fun i => A i j)
      _ = 1 := by simpa only [one_mul, hcol j] using hcols j
  have hQscore : matrixPerspective (fun x => f x - f 0) Q = ∑ i, u i * score i := by
    calc
      _ = ∑ i : support, u i * score i := by
        unfold matrixPerspective
        apply Finset.sum_congr rfl
        intro i _
        exact LaviPerspective.rowPerspective_smul_of_sum_eq_one (fun x => f x - f 0)
          (x := fun j => A i j) (hrow i) (u i)
      _ = _ := sum_on_support score
  have hinitial : (∑ i, ∑ j, (f (A i j) - f 0)) ≤ matrixPerspective (fun x => f x - f 0) Q := by
    rw [hQscore]
    simpa only [one_mul, score] using hscore
  obtain ⟨σ, hround⟩ := LaviPerspective.exists_column_rounding_bound hf Q hQ0 hQsum
  let contribution (s : ℕ) : ℝ := (s : ℝ) ^ (2 : ℕ) * (f ((s : ℝ)⁻¹) - f 0)
  have hround' : matrixPerspective (fun x => f x - f 0) Q ≤
      ∑ i, contribution (assignedCount σ i) := by
    simpa only [contribution, one_div] using hround
  have hlabels := sum_assignedCount_embedding e σ contribution (by simp [contribution])
  have hcentered := hinitial.trans (hround'.trans_eq hlabels)
  refine ⟨fun j => e (σ j), ?_⟩
  change (∑ i, ∑ j, f (A i j)) ≤ (n : ℝ) ^ (2 : ℕ) * f 0 +
    ∑ b, contribution (fiberSize (fun j => e (σ j)) b)
  rw [add_comm ((n : ℝ) ^ (2 : ℕ) * f 0), ← sub_le_iff_le_add]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc] using hcentered

/-- A maximizing labeling gives the maximum of the convex entrywise objective
over doubly stochastic matrices of rank at most `r`. -/
theorem exists_convex_entrywise_maximizer {n r : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) :
    ∃ c : Fin n → Fin r,
      (∀ d : Fin n → Fin r, fiberObjective f d ≤ fiberObjective f c) ∧
      blockMatrix c ∈ doublyStochastic ℝ (Fin n) ∧
      (blockMatrix c).rank ≤ r ∧
      (∑ i, ∑ j, f (blockMatrix c i j)) = fiberObjective f c ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A ∈ doublyStochastic ℝ (Fin n) → A.rank ≤ r →
        (∑ i, ∑ j, f (A i j)) ≤ fiberObjective f c := by
  classical
  have hne : (Finset.univ : Finset (Fin n → Fin r)).Nonempty :=
    ⟨fun _ => ⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image Finset.univ (fiberObjective f) hne
  refine ⟨c, fun d => hmax d (Finset.mem_univ d), LaviBlocks.blockMatrix_mem_doublyStochastic c,
    blockMatrix_rank c, blockMatrix_objective f c, ?_⟩
  intro A hA hrank
  obtain ⟨d, hd⟩ := exists_dominating_labeling hf A hA hrank
  exact hd.trans (hmax d (Finset.mem_univ d))

private theorem sum_fiberSize {n r : ℕ} (c : Fin n → Fin r) :
    (∑ b, fiberSize c b) = n := by
  simpa [fiberSize] using
    Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin r)) c

private theorem fiberObjective_rpow {n r : ℕ} (c : Fin n → Fin r) {p : ℝ} (hp : p ≠ 0) :
    fiberObjective (fun x => x ^ p) c =
      ∑ b, (fiberSize c b : ℝ) ^ (2 : ℕ) * ((fiberSize c b : ℝ)⁻¹) ^ p := by
  simp only [fiberObjective, Real.zero_rpow hp, mul_zero, zero_add, sub_zero]

/-- The rank cap gives the sharp bound on the sum of entrywise real powers. -/
theorem power_sum_le {n r : ℕ} {p : ℝ} (hrn : r ≤ n) (hp : 2 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ doublyStochastic ℝ (Fin n))
    (hrank : A.rank ≤ r) :
    (∑ i, ∑ j, A i j ^ p) ≤ (r : ℝ) - 1 + ((n : ℝ) - (r : ℝ) + 1) ^ (2 - p) := by
  have hp1 : 1 ≤ p := by linarith only [hp]
  have hp0 : p ≠ 0 := by linarith only [hp]
  have hconvex : ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ => x ^ p) :=
    (convexOn_rpow hp1).subset (fun _ hx => hx.1) (convex_Icc _ _)
  obtain ⟨c, hc⟩ := exists_dominating_labeling hconvex A hA hrank
  have hcard : ((Finset.univ : Finset (Fin r)).filter (fun b => 0 < fiberSize c b)).card ≤ r := by
    simpa only [Finset.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin r)) (fun b => 0 < fiberSize c b)
  calc
    _ ≤ fiberObjective (fun x => x ^ p) c := hc
    _ = ∑ b, (fiberSize c b : ℝ) ^ (2 : ℕ) * ((fiberSize c b : ℝ)⁻¹) ^ p :=
      fiberObjective_rpow c hp0
    _ ≤ _ := LaviPowerBound.block_partition_power_le Finset.univ (fiberSize c)
      (sum_fiberSize c) hcard hrn hp

private theorem exists_labeling_with_fiber_sizes {n r : ℕ} (s : Fin r → ℕ)
    (hsum : (∑ b, s b) = n) :
    ∃ c : Fin n → Fin r, ∀ b, fiberSize c b = s b := by
  let e : Fin n ≃ (Σ b : Fin r, Fin (s b)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin, Fintype.card_sigma] using hsum.symm)
  refine ⟨fun i => (e i).1, fun b => ?_⟩
  let fiber := (Finset.univ : Finset (Fin n)).filter (fun i => (e i).1 = b)
  have hcard : (Finset.univ : Finset (Fin (s b))).card = fiber.card := by
    refine Finset.card_bij (fun j _ => e.symm ⟨b, j⟩) ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro j _ k _ hjk
      apply Fin.ext
      exact congrArg (fun z : Σ a : Fin r, Fin (s a) => z.2.val) (e.symm.injective hjk)
    · intro i hi
      have hb : (e i).1 = b := (Finset.mem_filter.mp hi).2
      subst b
      exact ⟨(e i).2, Finset.mem_univ _, e.symm_apply_apply i⟩
  exact hcard.symm.trans (Finset.card_fin (s b))

/-- The exact power sum for one block of size `n - r + 1` and `r - 1` singleton blocks. -/
theorem exists_power_sum_eq {n r : ℕ} {p : ℝ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hp : p ≠ 0 ∨ r = 1) :
    ∃ (c : Fin n → Fin r) (large : Fin r),
      fiberSize c large = n - r + 1 ∧
      (∀ b : Fin r, b ≠ large → fiberSize c b = 1) ∧
      blockMatrix c ∈ doublyStochastic ℝ (Fin n) ∧
      (blockMatrix c).rank ≤ r ∧
      (∑ i, ∑ j, blockMatrix c i j ^ p) =
        (r : ℝ) - 1 + ((n : ℝ) - (r : ℝ) + 1) ^ (2 - p) := by
  cases r with
  | zero => simp at hr
  | succ k =>
    have hkn : k ≤ n := Nat.le_of_succ_le hrn
    have hlarge : 0 < n - k := Nat.sub_pos_of_lt (Nat.lt_of_succ_le hrn)
    let s : Fin (k + 1) → ℕ := Fin.cons (n - k) (fun _ => 1)
    have hsum : (∑ b, s b) = n := by
      simpa [s, Fin.sum_cons, Finset.sum_const, nsmul_one] using Nat.sub_add_cancel hkn
    obtain ⟨c, hc⟩ := exists_labeling_with_fiber_sizes s hsum
    refine ⟨c, 0, ?_, ?_, LaviBlocks.blockMatrix_mem_doublyStochastic c, blockMatrix_rank c, ?_⟩
    · simp only [hc, s, Fin.cons_zero]
      omega
    · intro b
      refine Fin.cases (motive := fun a => a ≠ 0 → fiberSize c a = 1) ?_ ?_ b
      · exact fun h => (h rfl).elim
      · intro a _
        simp only [hc, s, Fin.cons_succ]
    · by_cases hp0 : p = 0
      · have hr1 : k + 1 = 1 := hp.resolve_left (fun h => h hp0)
        have hk : k = 0 := by omega
        subst p
        subst k
        simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_one, sub_self, zero_add, sub_zero, sub_add_cancel,
          Real.rpow_two, pow_two]
      · calc
          (∑ i, ∑ j, blockMatrix c i j ^ p) = fiberObjective (fun x => x ^ p) c :=
            blockMatrix_objective (fun x => x ^ p) c
          _ = ∑ b, (s b : ℝ) ^ (2 : ℕ) * ((s b : ℝ)⁻¹) ^ p := by
            simpa only [hc] using fiberObjective_rpow c hp0
          _ = _ := by
            rw [Fin.sum_univ_succ]
            simp only [s, Fin.cons_zero, Fin.cons_succ, Nat.cast_one, one_pow, inv_one,
              Real.one_rpow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_one]
            rw [LaviPowerBound.block_rpow (Nat.cast_pos.mpr hlarge), Nat.cast_sub hkn, Nat.cast_succ]
            have hbase : (n : ℝ) - ((k : ℝ) + 1) + 1 = (n : ℝ) - (k : ℝ) := by linarith
            rw [hbase]
            linarith

end LaviResult
