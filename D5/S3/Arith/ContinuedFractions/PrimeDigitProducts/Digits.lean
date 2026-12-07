/- GID: D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits
   generality: G
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Prime-selected continued-fraction digits and inverse Gauss branches. -/

import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Prime-selected continued-fraction digits and inverse Gauss branches
-/


section

open Filter Function MeasureTheory Topology
open scoped BigOperators

namespace PrimeDigitProducts

/-- The Gauss map on the unit interval, extended to all real inputs for measurability. -/
noncomputable def gauss (x : ℝ) : ℝ := Int.fract x⁻¹

/-- Zero-based index for the paper's one-based digit (a'_j). -/
noncomputable def selectedDigit (j : ℕ) (x : ℝ) : ℕ :=
  let a := ⌊(gauss^[j] x)⁻¹⌋₊
  if a.Prime then a else 0

noncomputable def adjacentProduct (j : ℕ) (x : ℝ) : ℕ :=
  selectedDigit j x * selectedDigit (j + 1) x

noncomputable def productSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (adjacentProduct j x : ℝ)

noncomputable def digitMaximum (n : ℕ) (x : ℝ) : ℝ :=
  (((Finset.range n).sup (fun j => selectedDigit j x) : ℕ) : ℝ)

noncomputable def lawScale (n : ℕ) : ℝ :=
  if 3 ≤ n then (n : ℝ) * (Real.log (Real.log n)) ^ 2 else 1

noncomputable def unitLebesgue : Measure ℝ :=
  volume.restrict (Set.Ioo 0 1)

theorem measurable_selectedDigit (j : ℕ) : Measurable (selectedDigit j) := by
  have hGauss : Measurable gauss := measurable_fract.comp measurable_inv
  exact (measurable_of_countable (fun a : ℕ => if a.Prime then a else 0)).comp
    (Nat.measurable_floor.comp (measurable_inv.comp (hGauss.iterate j)))

theorem measurable_adjacentProduct (j : ℕ) : Measurable (adjacentProduct j) :=
  (measurable_selectedDigit j).mul (measurable_selectedDigit (j + 1))

theorem lawScale_pos (n : ℕ) : 0 < lawScale n := by
  unfold lawScale
  split_ifs with hn
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have he : Real.exp 1 < (n : ℝ) := Real.exp_one_lt_three.trans_le hn'
    have hl : 1 < Real.log (n : ℝ) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
    have hll := Real.log_pos hl
    positivity
  · norm_num

/-- Restricting further to the irrational points in the paper leaves the
measure unchanged, since the excluded rationals are countable. -/
theorem unitLebesgue_eq_irrational_restriction :
    unitLebesgue = volume.restrict {x : ℝ | x ∈ Set.Ioo 0 1 ∧ Irrational x} := by
  unfold unitLebesgue
  apply Measure.restrict_congr_set
  have hr : (volume : Measure ℝ) (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [(ae_iff (μ := (volume : Measure ℝ)) (p := Irrational)).mpr (by
    simpa only [Irrational, not_not, Set.setOf_mem_eq] using hr)] with x hx
  simp [hx]

theorem unitLebesgue_ne_zero : unitLebesgue ≠ 0 := by
  have h : unitLebesgue Set.univ = 1 := by
    simp [unitLebesgue, Real.volume_Ioo]
  intro hzero
  simp [hzero] at h

end PrimeDigitProducts

end


section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace PrimeDigitProducts.GaussGeometry

/-- The fractional-part map used for continued-fraction digits. -/
noncomputable abbrev gauss (x : ℝ) : ℝ := Int.fract x⁻¹

/-- The unselected digit at a point, before iterating the Gauss map. -/
noncomputable abbrev digit (x : ℝ) : ℕ := ⌊x⁻¹⌋₊

/-- The branch with first digit a. -/
noncomputable def branch (a : ℕ) (y : ℝ) : ℝ := ((a : ℝ) + y)⁻¹

private theorem cast_one_le {a : ℕ} (ha : 0 < a) : (1 : ℝ) ≤ a := by
  exact_mod_cast ha

theorem branch_mem {a : ℕ} (ha : 0 < a) {y : ℝ} (hy : y ∈ Ico 0 1) :
    branch a y ∈ Ioc 0 1 := by
  have h : 1 ≤ (a : ℝ) + y := le_add_of_le_of_nonneg (cast_one_le ha) hy.1
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

theorem digit_branch (a : ℕ) {y : ℝ} (hy : y ∈ Ico 0 1) :
    digit (branch a y) = a := by
  change ⌊(branch a y)⁻¹⌋₊ = a
  rw [show (branch a y)⁻¹ = (a : ℝ) + y from inv_inv _]
  exact (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hy.1)).mpr
    ⟨le_add_of_nonneg_right hy.1, by linarith [hy.2]⟩

theorem gauss_branch (a : ℕ) {y : ℝ} (hy : y ∈ Ico 0 1) :
    gauss (branch a y) = y := by
  change Int.fract (((a : ℝ) + y)⁻¹)⁻¹ = y
  rw [inv_inv, Int.fract_natCast_add, Int.fract_eq_self.mpr hy]

theorem gauss_mem (x : ℝ) : gauss x ∈ Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem digit_pos {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 < digit x := by
  have h : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx.1).mpr hx.2
  exact (Nat.one_le_floor_iff _).mpr h

theorem branch_digit_gauss {x : ℝ} (hx : x ∈ Ioc 0 1) :
    branch (digit x) (gauss x) = x := by
  change ((⌊x⁻¹⌋₊ : ℝ) + Int.fract x⁻¹)⁻¹ = x
  rw [natCast_floor_eq_intCast_floor (inv_nonneg.mpr hx.1.le)]
  rw [add_comm, Int.fract_add_floor, inv_inv]

theorem branch_injOn (a : ℕ) : InjOn (branch a) (Ico 0 1) := by
  intro x hx y hy h
  exact (gauss_branch a hx).symm.trans ((congrArg gauss h).trans (gauss_branch a hy))

theorem branch_hasDerivAt {a : ℕ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (branch a) (-(((a : ℝ) + y) ^ 2)⁻¹) y := by
  have h : (a : ℝ) + y ≠ 0 := ne_of_gt (by positivity)
  change HasDerivAt ((fun z : ℝ => (a : ℝ) + z)⁻¹) (-(((a : ℝ) + y) ^ 2)⁻¹) y
  simpa only [id_eq, neg_div, one_div] using
    ((hasDerivAt_id y).const_add (a : ℝ)).inv h

/-- Successive inverse branches, in the order of the digits. -/
noncomputable def wordBranch : List ℕ → ℝ → ℝ
  | [] => id
  | a :: w => branch a ∘ wordBranch w

/-- At positive tails every intermediate point is strictly inside the unit interval. -/
theorem wordBranch_mem_open : ∀ (w : List ℕ), (∀ a ∈ w, 0 < a) →
    MapsTo (wordBranch w) (Ioo 0 1) (Ioo 0 1)
  | [], _, _, hy => hy
  | a :: w, hw, y, hy => by
    have ht := wordBranch_mem_open w (fun b hb => hw b (List.mem_cons_of_mem a hb)) hy
    have hden : 1 < (a : ℝ) + wordBranch w y :=
      lt_add_of_le_of_pos (cast_one_le (hw a (by simp))) ht.1
    exact ⟨inv_pos.mpr (zero_lt_one.trans hden), inv_lt_one_of_one_lt₀ hden⟩

/-- Image of the open tail interval. The omitted terminating expansions have zero mass. -/
noncomputable def cylinder (w : List ℕ) : Set ℝ := wordBranch w '' Ioo 0 1

/-- Exact matching of a raw digit word with every intermediate point in the open unit interval. -/
def Matches : List ℕ → ℝ → Prop
  | [], x => x ∈ Ioo 0 1
  | a :: w, x => x ∈ Ioo 0 1 ∧ digit x = a ∧ Matches w (gauss x)

theorem mem_cylinder_iff : ∀ (w : List ℕ), (∀ a ∈ w, 0 < a) → ∀ x : ℝ,
    x ∈ cylinder w ↔ Matches w x
  | [], _, x => by simp [cylinder, wordBranch, Matches]
  | a :: w, hw, x => by
    have hwp : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    change x ∈ cylinder (a :: w) ↔ x ∈ Ioo 0 1 ∧ digit x = a ∧ Matches w (gauss x)
    constructor
    · rintro ⟨y, hy, rfl⟩
      have ht := wordBranch_mem_open w hwp hy
      have hgt : gauss (wordBranch (a :: w) y) = wordBranch w y :=
        gauss_branch a ⟨ht.1.le, ht.2⟩
      exact ⟨wordBranch_mem_open (a :: w) hw hy, digit_branch a ⟨ht.1.le, ht.2⟩,
        by rw [hgt]; exact (mem_cylinder_iff w hwp _).mp ⟨y, hy, rfl⟩⟩
    · rintro ⟨hx, ha, ht⟩
      obtain ⟨y, hy, heq⟩ := (mem_cylinder_iff w hwp _).mpr ht
      exact ⟨y, hy, by
        change branch a (wordBranch w y) = x
        rw [heq, ← ha]
        exact branch_digit_gauss ⟨hx.1, hx.2.le⟩⟩

theorem measurable_gauss : Measurable gauss := measurable_fract.comp measurable_inv

theorem measurable_digit : Measurable digit := Nat.measurable_floor.comp measurable_inv

private theorem measurable_matches : ∀ w : List ℕ, MeasurableSet {x | Matches w x}
  | [] => measurableSet_Ioo
  | a :: w => measurableSet_Ioo.inter
      ((measurable_digit (measurableSet_singleton a)).inter
        (measurable_gauss (measurable_matches w)))

theorem measurable_cylinder {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    MeasurableSet (cylinder w) := by
  have he : cylinder w = {x | Matches w x} := Set.ext (mem_cylinder_iff w hw)
  rw [he]
  exact measurable_matches w

theorem wordBranch_injOn : ∀ (w : List ℕ), (∀ a ∈ w, 0 < a) →
    InjOn (wordBranch w) (Ioo 0 1)
  | [], _ => fun _ _ _ _ h => h
  | a :: w, hw => by
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    exact (branch_injOn a).comp (wordBranch_injOn w hw') (fun _ hx => by
      have h := wordBranch_mem_open w hw' hx
      exact ⟨h.1.le, h.2⟩)

end PrimeDigitProducts.GaussGeometry

end
