/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrientationSigns
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Real planar orientation tables satisfy the necessary sign conditions. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.OrbitCoverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace VisibilityGeometry.FiveOrderTypes

def GeneralPosition (p : PointIndex → RPoint) : Prop :=
  Function.Injective p ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set RPoint)

def NonzeroOrientations (p : PointIndex → RPoint) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0

private theorem collinear_of_orientation_zero (a b c : RPoint)
    (hab : a ≠ b) (h : orientation a b c = 0) :
    Collinear ℝ ({a, b, c} : Set RPoint) := by
  have hc : c ∈ affineSpan ℝ ({a, b} : Set RPoint) := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := by
        intro hy
        apply hab
        exact Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm
      have hcx : c.1 - a.1 = 0 := by
        unfold orientation at h
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hy
      refine ⟨(c.2 - a.2) / (b.2 - a.2), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1 - (c.2 - a.2) / (b.2 - a.2)) * a.1 +
          (c.2 - a.2) / (b.2 - a.2) * b.1 = c.1
        have hbxa : b.1 = a.1 := sub_eq_zero.mp hx
        have hcxa : c.1 = a.1 := sub_eq_zero.mp hcx
        rw [hbxa, hcxa]
        ring
      · change (1 - (c.2 - a.2) / (b.2 - a.2)) * a.2 +
          (c.2 - a.2) / (b.2 - a.2) * b.2 = c.2
        field_simp [hy]
        ring
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1 - (c.1 - a.1) / (b.1 - a.1)) * a.1 +
          (c.1 - a.1) / (b.1 - a.1) * b.1 = c.1
        field_simp [hx]
        ring
      · change (1 - (c.1 - a.1) / (b.1 - a.1)) * a.2 +
          (c.1 - a.1) / (b.1 - a.1) * b.2 = c.2
        field_simp [hx]
        unfold orientation at h
        linear_combination -h
  have hset : ({a, b, c} : Set RPoint) = {c, a, b} := by
    ext x
    simp [or_comm, or_left_comm]
  rw [hset]
  exact collinear_insert_of_mem_affineSpan_pair hc

theorem nonzero_of_generalPosition {p : PointIndex → RPoint} (hp : GeneralPosition p) :
    NonzeroOrientations p := by
  intro i j k hij hik hjk hz
  exact hp.2 i j k hij hik hjk
    (collinear_of_orientation_zero _ _ _ (fun he => hij (hp.1 he)) hz)

private theorem affineIdentity {K : Type*} [CommRing K] (a b c d : K × K) :
    orientation b c d - orientation a c d + orientation a b d - orientation a b c = 0 := by
  unfold orientation
  ring

private theorem pluckerIdentity {K : Type*} [CommRing K] (s a b c d : K × K) :
    orientation s a b * orientation s c d - orientation s a c * orientation s b d +
      orientation s a d * orientation s b c = 0 := by
  unfold orientation
  ring

noncomputable def sign (x : ℝ) : Bool := by
  classical
  exact decide (0 < x)

theorem sign_pos {x : ℝ} : sign x = true ↔ 0 < x := by
  classical
  simp [sign]

theorem sign_neg {x : ℝ} (hx : x ≠ 0) : sign x = false ↔ x < 0 := by
  classical
  simp only [sign, decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hx, le_of_lt⟩

theorem sign_negate {x : ℝ} (hx : x ≠ 0) : sign (-x) = !(sign x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [(sign_neg hx).2 h, sign_pos.2 (neg_pos.mpr h)]
    rfl
  · rw [sign_pos.2 h, (sign_neg (neg_ne_zero.mpr hx)).2 (neg_lt_zero.mpr h)]
    rfl

private theorem sign_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sign (x * y) = mulSign (sign x) (sign y) := by
  have hz := mul_ne_zero hx hy
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
  · simp [mulSign, (sign_neg hx).2 h, (sign_neg hy).2 k, sign_pos.2 (mul_pos_of_neg_of_neg h k)]
  · simp [mulSign, (sign_neg hx).2 h, sign_pos.2 k, (sign_neg hz).2 (mul_neg_of_neg_of_pos h k)]
  · simp [mulSign, sign_pos.2 h, (sign_neg hy).2 k, (sign_neg hz).2 (mul_neg_of_pos_of_neg h k)]
  · simp [mulSign, sign_pos.2 h, sign_pos.2 k, sign_pos.2 (mul_pos h k)]

private theorem mixedFour {x y z w : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : x + y + z + w = 0) :
    sign x ≠ sign y ∨ sign x ≠ sign z ∨ sign x ≠ sign w := by
  by_contra hn
  push Not at hn
  obtain ⟨hy', hz', hw'⟩ := hn
  cases hs : sign x
  · have hx' := (sign_neg hx).1 hs
    have hy'' := (sign_neg hy).1 (hy'.symm.trans hs)
    have hz'' := (sign_neg hz).1 (hz'.symm.trans hs)
    have hw'' := (sign_neg hw).1 (hw'.symm.trans hs)
    linarith
  · have hx' := sign_pos.1 hs
    have hy'' := sign_pos.1 (hy'.symm.trans hs)
    have hz'' := sign_pos.1 (hz'.symm.trans hs)
    have hw'' := sign_pos.1 (hw'.symm.trans hs)
    linarith

private theorem mixedThree {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x + y + z = 0) : sign x ≠ sign y ∨ sign x ≠ sign z := by
  by_contra hn
  push Not at hn
  obtain ⟨hy', hz'⟩ := hn
  cases hs : sign x
  · have hx' := (sign_neg hx).1 hs
    have hy'' := (sign_neg hy).1 (hy'.symm.trans hs)
    have hz'' := (sign_neg hz).1 (hz'.symm.trans hs)
    linarith
  · have hx' := sign_pos.1 hs
    have hy'' := sign_pos.1 (hy'.symm.trans hs)
    have hz'' := sign_pos.1 (hz'.symm.trans hs)
    linarith

noncomputable def realTable (p : PointIndex → RPoint) (t : Slot) : Bool :=
  let (a,b,c) := triples t
  sign (orientation (p a) (p b) (p c))

private theorem orientation_cyclic (a b c : RPoint) : orientation b c a = orientation a b c := by
  unfold orientation
  ring

private theorem orientation_swap (a b c : RPoint) : orientation b a c = -orientation a b c := by
  unfold orientation
  ring

theorem chi_realTable {p : PointIndex → RPoint} (hp : NonzeroOrientations p)
    {i j k : PointIndex} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    chi (realTable p) i j k = sign (orientation (p i) (p j) (p k)) := by
  cases h : lookup i j k with
  | none => exact (lookup_total i j k hij hik hjk h).elim
  | some row =>
    obtain ⟨t, reverse⟩ := row
    have spec := lookup_sound i j k t reverse h
    -- Use a retained equation for the projections of triples t.
    cases ht : triples t with
    | mk a bc =>
      obtain ⟨b, c⟩ := bc
      have hdist := triples_distinct t
      rw [ht] at hdist
      have hz := hp a b c hdist.1 hdist.2.1 hdist.2.2
      have hca : orientation (p c) (p a) (p b) = orientation (p a) (p b) (p c) :=
        (orientation_cyclic (p b) (p c) (p a)).trans (orientation_cyclic (p a) (p b) (p c))
      have hcb : orientation (p c) (p b) (p a) = -orientation (p a) (p b) (p c) :=
        (orientation_swap (p b) (p c) (p a)).trans (congrArg Neg.neg (orientation_cyclic _ _ _))
      have hac : orientation (p a) (p c) (p b) = -orientation (p a) (p b) (p c) :=
        (orientation_swap (p c) (p a) (p b)).trans (congrArg Neg.neg hca)
      have habc : orientation (p b) (p c) (p a) = orientation (p a) (p b) (p c) :=
        orientation_cyclic _ _ _
      have hba : orientation (p b) (p a) (p c) = -orientation (p a) (p b) (p c) :=
        orientation_swap _ _ _
      cases reverse
      · simp only [lookupSpec, ht, Bool.false_eq_true, ite_false] at spec
        rcases spec with eq | eq | eq <;>
          rcases Prod.mk.inj eq with ⟨rfl, eq'⟩ <;>
          rcases Prod.mk.inj eq' with ⟨rfl, rfl⟩
        · simp [chi, h, realTable, ht, flip]
        · simpa only [chi, h, realTable, ht, flip, ite_false, Bool.false_eq_true]
            using (congrArg sign habc).symm
        · simpa only [chi, h, realTable, ht, flip, ite_false, Bool.false_eq_true]
            using (congrArg sign hca).symm
      · simp only [lookupSpec, ht, ite_true] at spec
        rcases spec with eq | eq | eq <;>
          rcases Prod.mk.inj eq with ⟨rfl, eq'⟩ <;>
          rcases Prod.mk.inj eq' with ⟨rfl, rfl⟩ <;>
          simp [chi, h, realTable, ht, flip, hba, hac, hcb, sign_negate hz]

private theorem affine_of_nonzero (a b c d : RPoint)
    (h₁ : orientation b c d ≠ 0) (h₂ : orientation a c d ≠ 0)
    (h₃ : orientation a b d ≠ 0) (h₄ : orientation a b c ≠ 0) :
    sign (orientation b c d) ≠ !(sign (orientation a c d)) ∨
    sign (orientation b c d) ≠ sign (orientation a b d) ∨
    sign (orientation b c d) ≠ !(sign (orientation a b c)) := by
  simpa only [sign_negate h₂, sign_negate h₄] using
    mixedFour h₁ (neg_ne_zero.mpr h₂) h₃ (neg_ne_zero.mpr h₄)
      (by simpa [sub_eq_add_neg] using affineIdentity a b c d)

private theorem plucker_of_nonzero (s a b c d : RPoint)
    (hab : orientation s a b ≠ 0) (hcd : orientation s c d ≠ 0)
    (hac : orientation s a c ≠ 0) (hbd : orientation s b d ≠ 0)
    (had : orientation s a d ≠ 0) (hbc : orientation s b c ≠ 0) :
    mulSign (sign (orientation s a b)) (sign (orientation s c d)) ≠
      !(mulSign (sign (orientation s a c)) (sign (orientation s b d))) ∨
    mulSign (sign (orientation s a b)) (sign (orientation s c d)) ≠
      mulSign (sign (orientation s a d)) (sign (orientation s b c)) := by
  simpa only [sign_negate (mul_ne_zero hac hbd), sign_mul hab hcd, sign_mul hac hbd,
    sign_mul had hbc] using
    mixedThree (mul_ne_zero hab hcd) (neg_ne_zero.mpr (mul_ne_zero hac hbd))
      (mul_ne_zero had hbc) (by simpa [sub_eq_add_neg] using pluckerIdentity s a b c d)

theorem necessary_realTable {p : PointIndex → RPoint} (hp : NonzeroOrientations p) :
    Necessary (realTable p) := by
  intro s
  constructor
  · fin_cases s <;> unfold affineCondition <;>
      simp (disch := decide) only [complement,
        chi_realTable hp] <;>
      apply affine_of_nonzero <;> apply hp <;> decide
  · fin_cases s <;> unfold pluckerCondition <;>
      simp (disch := decide) only [complement,
        chi_realTable hp] <;>
      apply plucker_of_nonzero <;> apply hp <;> decide

end VisibilityGeometry.FiveOrderTypes
