/- GID: D5/S3/Geometry/Polygons/ThinRings/FacetProfiles
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/FacetProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rounded left row from the optimum over generator heights. -/

module

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The rounded left row from the optimum over generator heights. -/

open scoped BigOperators

namespace MehrdadFacets

/-! The generators are oriented upward. An allocation records each generator's
vertical contribution. The rightward horizontal generator contributes zero to
the left minimum and zero to the vertical width. -/

abbrev Direction := ℤ × ℕ

def generators (n : ℕ) : Finset Direction :=
  ((Finset.Icc (-(n : ℤ)) n).product (Finset.Icc 1 n)).filter
    fun d => d.1.natAbs.Coprime d.2

theorem mem_generators {n : ℕ} {d : Direction} :
    d ∈ generators n ↔ -(n : ℤ) ≤ d.1 ∧ d.1 ≤ n ∧
      1 ≤ d.2 ∧ d.2 ≤ n ∧ d.1.natAbs.Coprime d.2 := by
  obtain ⟨a, b⟩ := d
  simp only [generators, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  tauto

def height (n : ℕ) (d : Direction) : ℕ :=
  n / max d.1.natAbs d.2 * d.2

noncomputable def cost (d : Direction) : ℝ := ((d.1 : ℝ) + d.2) / d.2

def southwest (d : Direction) : Prop := d.1 + (d.2 : ℤ) < 0

instance (d : Direction) : Decidable (southwest d) := inferInstanceAs (Decidable (_ < _))

def base (n : ℕ) (d : Direction) : ℕ := if southwest d then height n d else 0

def corner (n : ℕ) : ℕ := ∑ d ∈ generators n, base n d

def width (n : ℕ) : ℕ := ∑ d ∈ generators n, height n d

def Feasible (n : ℕ) (y : ℝ) (w : Direction → ℝ) : Prop :=
  (∀ d ∈ generators n, 0 ≤ w d ∧ w d ≤ height n d) ∧
    (∑ d ∈ generators n, w d) = y

noncomputable def objective (n : ℕ) (w : Direction → ℝ) : ℝ :=
  ∑ d ∈ generators n, cost d * (w d - base n d)

def values (n : ℕ) (y : ℝ) : Set ℝ :=
  { e | ∃ w, Feasible n y w ∧ objective n w = e }

noncomputable def excess (n : ℕ) (y : ℝ) : ℝ := sInf (values n y)

noncomputable def row (n : ℕ) (h y : ℤ) : ℤ := h - y + ⌈excess n y⌉

private theorem base_le_height (n : ℕ) (d : Direction) : base n d ≤ height n d := by
  unfold base
  split <;> omega

private theorem base_feasible (n : ℕ) :
    Feasible n (corner n) (fun d => (base n d : ℝ)) := by
  constructor
  · intro d _
    exact ⟨by positivity, by simpa only [Nat.cast_le] using base_le_height n d⟩
  · simp [corner, Nat.cast_sum]

private theorem feasible_nonempty {n : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (hW : y ≤ width n) : (values n y).Nonempty := by
  by_cases hw : (width n : ℝ) = 0
  · have : y = 0 := by linarith
    subst y
    refine ⟨objective n (fun _ => 0), fun _ => 0, ?_, rfl⟩
    exact ⟨fun _ _ => ⟨le_rfl, by positivity⟩, by simp⟩
  · have hpos : 0 < (width n : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hw)
    refine ⟨objective n (fun d => (y / width n) * height n d),
      fun d => (y / width n) * height n d, ?_, rfl⟩
    constructor
    · intro d _
      have hdiv : y / width n ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hW)
      exact ⟨by positivity, by simpa using
        mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (height n d))⟩
    · rw [← Finset.mul_sum]
      simp only [width, Nat.cast_sum] at hw ⊢
      exact div_mul_cancel₀ y hw

private theorem cost_sign {n : ℕ} {d : Direction} (hd : d ∈ generators n) :
    (cost d < 0 ↔ southwest d) := by
  have hb : 0 < (d.2 : ℝ) := by exact_mod_cast (mem_generators.mp hd).2.2.1
  rw [cost, div_lt_iff₀ hb, zero_mul]
  unfold southwest
  exact_mod_cast (Iff.rfl : (d.1 + (d.2 : ℤ) < 0) ↔ _)

private theorem objective_nonneg {n : ℕ} {y : ℝ} {w : Direction → ℝ}
    (hw : Feasible n y w) : 0 ≤ objective n w := by
  apply Finset.sum_nonneg
  intro d hd
  by_cases hs : southwest d
  · have hc := (cost_sign hd).2 hs
    have hb : (base n d : ℝ) = height n d := by simp [base, hs]
    exact mul_nonneg_of_nonpos_of_nonpos hc.le (sub_nonpos.mpr (hb ▸ (hw.1 d hd).2))
  · have hc : 0 ≤ cost d := le_of_not_gt fun h => hs ((cost_sign hd).1 h)
    simpa [base, hs] using mul_nonneg hc (hw.1 d hd).1

private theorem values_bddBelow (n : ℕ) (y : ℝ) : BddBelow (values n y) := by
  refine ⟨0, ?_⟩
  rintro e ⟨w, hw, rfl⟩
  exact objective_nonneg hw

private theorem excess_nonneg {n : ℕ} {y : ℝ} (hy : 0 ≤ y) (hW : y ≤ width n) :
    0 ≤ excess n y := by
  apply le_csInf (feasible_nonempty hy hW)
  rintro e ⟨w, hw, rfl⟩
  exact objective_nonneg hw

private theorem excess_le {n : ℕ} {y : ℝ} {w : Direction → ℝ}
    (hw : Feasible n y w) : excess n y ≤ objective n w :=
  csInf_le (values_bddBelow n y) ⟨w, hw, rfl⟩

private theorem corner_le_width (n : ℕ) : corner n ≤ width n :=
  Finset.sum_le_sum fun d _ => base_le_height n d

/-- Convex interpolation with the saturated southwest allocation. -/
theorem excess_mono_from_corner {n : ℕ} {s t : ℝ}
    (hs : corner n ≤ s) (hst : s ≤ t) (ht : t ≤ width n) :
    excess n s ≤ excess n t := by
  by_cases hst' : s = t
  · rw [hst']
  have hpos : 0 < t - corner n := sub_pos.mpr (hs.trans_lt (lt_of_le_of_ne hst hst'))
  let a := (s - (corner n : ℝ)) / (t - corner n)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hs) hpos.le
  have ha' : a ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  have ha_mul : a * (t - corner n) = s - corner n := div_mul_cancel₀ _ hpos.ne'
  apply le_csInf (feasible_nonempty (le_trans (by positivity) (hs.trans hst)) ht)
  rintro e ⟨w, hw, rfl⟩
  let u : Direction → ℝ := fun d => a * w d + (1 - a) * base n d
  have hu : Feasible n s u := by
    constructor
    · intro d hd
      have hw₀ := (hw.1 d hd).1
      have hw₁ := (hw.1 d hd).2
      have hb₁ : (base n d : ℝ) ≤ height n d := by exact_mod_cast base_le_height n d
      refine ⟨by dsimp [u]; positivity, ?_⟩
      dsimp [u]
      nlinarith [mul_le_mul_of_nonneg_left hw₁ ha,
        mul_le_mul_of_nonneg_left hb₁ (sub_nonneg.mpr ha')]
    · dsimp [u]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.2,
        (base_feasible n).2]
      linarith [ha_mul]
  have heq : objective n u = a * objective n w := by
    unfold objective
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [u]
    ring
  calc
    excess n s ≤ objective n u := excess_le hu
    _ = a * objective n w := heq
    _ ≤ objective n w := by
      simpa using mul_le_mul_of_nonneg_right ha' (objective_nonneg hw)

def steep (m : ℕ) : Direction := (-(m : ℤ), m - 1)

private theorem steep_mem {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    steep m ∈ generators n := by
  have hsum : m - 1 + 1 = m := by omega
  have hc : Nat.Coprime m (m - 1) := by
    conv_lhs => rw [← hsum]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  simp only [mem_generators, steep, Int.natAbs_neg, Int.natAbs_natCast]
  exact ⟨by omega, by omega, by omega, by omega, hc⟩

private theorem steep_sw {m : ℕ} (hm : 2 ≤ m) : southwest (steep m) := by
  unfold southwest steep
  simp only
  omega

private theorem steep_height {n m : ℕ} (hlo : m ≤ n) (hhi : n < 2 * m) :
    height n (steep m) = m - 1 := by
  have hdiv : n / m = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  simp [height, steep, hdiv]

private theorem steep_cost {m : ℕ} (hm : 2 ≤ m) :
    cost (steep m) = -1 / (m - 1 : ℕ) := by
  have hm' : (1 : ℕ) ≤ m := by omega
  simp [cost, steep, Nat.cast_sub hm']
  ring_nf

private theorem steep_bound {n : ℕ} {d : Direction} (hd : d ∈ generators n)
    (hm : 2 ≤ n) (hs : southwest d) (j : ℕ) (hj : j = n - 1 ∨ j = n - 2)
    (hjpos : 0 < j) (hex : j = n - 2 → d ≠ steep n) :
    cost d ≤ -1 / (j : ℝ) := by
  obtain ⟨ha, _, hb, _, _⟩ := mem_generators.mp hd
  have hsum : d.1 + (d.2 : ℤ) ≤ -1 := by unfold southwest at hs; omega
  have hbj : d.2 ≤ j := by
    rcases hj with rfl | rfl
    · omega
    · by_contra! hn
      obtain ⟨a,b⟩ := d
      have he : b = n - 1 := by simp_all; omega
      have he' : a = -(n : ℤ) := by simp_all; omega
      exact hex rfl (by simp [steep, he, he'])
  have hsum' : (d.1 : ℝ) + d.2 ≤ -1 := by exact_mod_cast hsum
  have hb' : (0 : ℝ) < d.2 := by exact_mod_cast hb
  have hj' : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hbj' : (d.2 : ℝ) ≤ j := by exact_mod_cast hbj
  apply (div_le_iff₀ hb').2
  calc
    (d.1 : ℝ) + d.2 ≤ -1 := hsum'
    _ ≤ -1 / (j : ℝ) * d.2 := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hj').2
      linarith

private theorem support_bound {n : ℕ} {y : ℝ} {w : Direction → ℝ} (hw : Feasible n y w)
    (m : ℝ) (hm : m ≤ 0) (b : Direction → ℝ)
    (hl : ∀ d ∈ generators n,
      southwest d → cost d ≤ m ∨ (cost d - m) * height n d ≤ b d)
    (hb : ∀ d ∈ generators n, 0 ≤ b d) :
    m * (y - corner n) - (∑ d ∈ generators n, b d) ≤ objective n w := by
  have hterm (d) (hd : d ∈ generators n) :
      m * (w d - base n d) - b d ≤ cost d * (w d - base n d) := by
    by_cases hs : southwest d
    · have hbase : (base n d : ℝ) = height n d := by simp [base, hs]
      have hwle : w d - base n d ≤ 0 := by rw [hbase]; linarith [(hw.1 d hd).2]
      rcases hl d hd hs with hc | hac
      · linarith [mul_le_mul_of_nonpos_right hc hwle, hb d hd]
      · by_cases hc : cost d ≤ m
        · linarith [mul_le_mul_of_nonpos_right hc hwle, hb d hd]
        · have habs : (cost d - m) * (height n d - w d) ≤ b d := by
            have hn : m ≤ cost d := by linarith
            have h := mul_nonneg (sub_nonneg.mpr hn) (hw.1 d hd).1
            linarith
          rw [hbase]
          linarith
    · have hc : 0 ≤ cost d := le_of_not_gt fun h => hs ((cost_sign hd).1 h)
      simp only [base, hs, ite_false, Nat.cast_zero, sub_zero]
      linarith [mul_nonpos_of_nonpos_of_nonneg hm (hw.1 d hd).1,
        mul_nonneg hc (hw.1 d hd).1, hb d hd]
  have hh := Finset.sum_le_sum (s := generators n) (fun d hd => hterm d hd)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2, (base_feasible n).2] at hh
  exact hh

private theorem allocations_below_corner {n : ℕ} {y : ℝ} {d : Direction}
    (hd : d ∈ generators n) (hs : southwest d) {q : ℝ} (hq : 0 ≤ q)
    (hcap : q ≤ height n d) (hw : Feasible n y (fun g => (base n g : ℝ)))
    : Feasible n (y - q) (fun g => (base n g : ℝ) - if g = d then q else 0) ∧
      objective n (fun g => (base n g : ℝ) - if g = d then q else 0) =
        -(cost d * q) := by
  constructor
  · constructor
    · intro g hg
      by_cases he : g = d
      · subst g
        simp only [base, hs, ite_true]
        exact ⟨sub_nonneg.mpr hcap, sub_le_self _ hq⟩
      · simpa [he] using hw.1 g hg
    · simp [Finset.sum_sub_distrib, hw.2, hd]
  · unfold objective
    simp only [sub_sub_cancel_left, mul_neg, Finset.sum_neg_distrib]
    congr 1
    calc
      ∑ g ∈ generators n, cost g * (if g = d then q else 0) =
          ∑ g ∈ generators n, (if g = d then cost d * q else 0) := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases h : g = d <;> simp [h]
      _ = cost d * q := by simp [hd]

private theorem first_support {n : ℕ} (hn : 7 ≤ n) {y : ℝ}
    (hy : 0 ≤ y) (hW : y ≤ width n) :
    ((corner n : ℝ) - y) / (n - 1 : ℕ) ≤ excess n y := by
  have hp : 0 < n - 1 := by omega
  have hp' : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast hp
  apply le_csInf (feasible_nonempty hy hW)
  rintro e ⟨w, hw, rfl⟩
  have hs := support_bound hw (-1 / (n - 1 : ℕ)) (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    (fun _ => 0) (fun d hd hsw =>
      Or.inl (steep_bound hd (by omega) hsw (n - 1) (Or.inl rfl) hp
        (by omega))) (fun _ _ => le_rfl)
  simp only [Finset.sum_const_zero, sub_zero] at hs
  convert hs using 1
  ring

theorem excess_first_edge {n : ℕ} (hn : 7 ≤ n) {q : ℝ} (hq : 0 ≤ q)
    (hcap : q ≤ (n - 1 : ℕ)) :
    excess n ((corner n : ℝ) - q) = q / (n - 1 : ℕ) := by
  have hd : steep n ∈ generators n := steep_mem (by omega) le_rfl
  have hheight : height n (steep n) = n - 1 := steep_height le_rfl (by omega)
  have ha := allocations_below_corner hd (steep_sw (by omega))
    hq (by simpa [hheight] using hcap) (base_feasible n)
  have hy : 0 ≤ (corner n : ℝ) - q := by
    rw [← ha.1.2]
    exact Finset.sum_nonneg fun d hm => (ha.1.1 d hm).1
  have hW : (corner n : ℝ) - q ≤ width n := by
    have hh : (corner n : ℝ) ≤ width n := by exact_mod_cast corner_le_width n
    linarith
  apply le_antisymm
  · calc
      _ ≤ objective n _ := excess_le ha.1
      _ = _ := by rw [ha.2, steep_cost (by omega : 2 ≤ n)]; ring
  · simpa only [sub_sub_cancel] using first_support hn hy hW

private theorem second_support {n : ℕ} (hn : 7 ≤ n) {y : ℝ}
    (hy : 0 ≤ y) (hW : y ≤ width n) :
    1 + ((corner n : ℝ) - (n - 1 : ℕ) - y) / (n - 2 : ℕ) ≤ excess n y := by
  have hp : 0 < n - 2 := by omega
  have hp' : (0 : ℝ) < (n - 2 : ℕ) := by exact_mod_cast hp
  have hd : steep n ∈ generators n := steep_mem (by omega) le_rfl
  let m : ℝ := -1 / (n - 2 : ℕ)
  let b : Direction → ℝ := fun g => if g = steep n then
    (cost (steep n) - m) * height n (steep n) else 0
  have he : (cost (steep n) - m) * height n (steep n) =
      ((n - 1 : ℕ) : ℝ) / (n - 2 : ℕ) - 1 := by
    rw [steep_cost (by omega : 2 ≤ n), steep_height le_rfl (by omega)]
    dsimp [m]
    have hpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
    field_simp
    ring
  have hn' : ((n - 2 : ℕ) : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show n - 2 ≤ n - 1 by omega)
  have hb (g) : 0 ≤ b g := by
    by_cases heq : g = steep n
    · simp only [b, heq, ite_true, he]
      exact sub_nonneg.mpr ((le_div_iff₀ hp').2 (by simpa using hn'))
    · simp [b, heq]
  apply le_csInf (feasible_nonempty hy hW)
  rintro e ⟨w, hw, rfl⟩
  have hs := support_bound hw m (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) b (fun g hg hsw => by
    by_cases heq : g = steep n
    · subst g
      exact Or.inr (by simp [b])
    · exact Or.inl (steep_bound hg (by omega) hsw (n - 2) (Or.inr rfl) hp (fun _ => heq)))
    (fun g _ => hb g)
  have hsum : ∑ g ∈ generators n, b g = ((n - 1 : ℕ) : ℝ) / (n - 2 : ℕ) - 1 := by
    simp [b, hd, he]
  rw [hsum] at hs
  convert hs using 1
  dsimp [m]
  ring

theorem excess_second_edge {n : ℕ} (hn : 7 ≤ n) {q : ℝ} (hq : 0 ≤ q)
    (hcap : q ≤ (n - 2 : ℕ)) :
    excess n ((corner n : ℝ) - (n - 1 : ℕ) - q) = 1 + q / (n - 2 : ℕ) := by
  let d₁ := steep n
  let d₂ := steep (n - 1)
  have hd₁ : d₁ ∈ generators n := steep_mem (by omega) le_rfl
  have hd₂ : d₂ ∈ generators n := steep_mem (by omega) (by omega)
  have hne : d₁ ≠ d₂ := by
    intro he
    have := congrArg Prod.fst he
    dsimp [d₁, d₂, steep] at this
    omega
  have hh₁ : height n d₁ = n - 1 := steep_height le_rfl (by omega)
  have hh₂ : height n d₂ = n - 2 := by
    have hh : height n d₂ = n - 1 - 1 := steep_height (by omega) (by omega)
    rw [hh]
    omega
  have hs₁ : southwest d₁ := steep_sw (by omega)
  have hs₂ : southwest d₂ := steep_sw (by omega)
  let w : Direction → ℝ := fun g =>
    (base n g : ℝ) - (if g = d₁ then ((n - 1 : ℕ) : ℝ) else 0) -
      (if g = d₂ then q else 0)
  have hw : Feasible n ((corner n : ℝ) - (n - 1 : ℕ) - q) w := by
    constructor
    · intro d hd
      by_cases h₁ : d = d₁
      · subst d
        simp [w, hne, base, hs₁, hh₁]
      · by_cases h₂ : d = d₂
        · subst d
          simp only [w, Ne.symm hne, ite_false, ite_true, sub_zero, base, hs₂, hh₂]
          exact ⟨sub_nonneg.mpr hcap, sub_le_self _ hq⟩
        · simpa [w, h₁, h₂] using (base_feasible n).1 d hd
    · have hb := (base_feasible n).2
      simp only [w, Finset.sum_sub_distrib, Finset.sum_ite_eq', hd₁, hd₂, ite_true]
      rw [hb]
  have hc₁ : cost d₁ = -1 / (n - 1 : ℕ) := steep_cost (by omega)
  have hc₂ : cost d₂ = -1 / (n - 2 : ℕ) := by
    have h : n - 1 - 1 = n - 2 := by omega
    simpa only [d₂, h] using (steep_cost (m := n - 1) (by omega))
  have he : objective n w = 1 + q / (n - 2 : ℕ) := by
    unfold objective
    calc
      _ = ∑ d ∈ generators n, ((if d = d₁ then -cost d₁ * (n - 1 : ℕ) else 0) +
          (if d = d₂ then -cost d₂ * q else 0)) := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases h₁ : d = d₁ <;> by_cases h₂ : d = d₂
        all_goals simp [w, h₁, h₂, hne, Ne.symm hne]
      _ = _ := by
        simp [Finset.sum_add_distrib, hd₁, hd₂, hc₁, hc₂]
        have hpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
        field_simp
  have hy : 0 ≤ (corner n : ℝ) - (n - 1 : ℕ) - q := by
    rw [← hw.2]
    exact Finset.sum_nonneg fun d hd => (hw.1 d hd).1
  have hW : (corner n : ℝ) - (n - 1 : ℕ) - q ≤ width n := by
    have hc : (corner n : ℝ) ≤ width n := by exact_mod_cast corner_le_width n
    linarith [show (0 : ℝ) ≤ (n - 1 : ℕ) by positivity]
  apply le_antisymm
  · exact (excess_le hw).trans_eq he
  · convert second_support hn hy hW using 1
    ring

/-- Inequality (1), for the full first-edge range. -/
theorem row_slope {n : ℕ} (hn : 7 ≤ n) (h s t : ℤ)
    (hs : (corner n : ℤ) - ((n - 1 : ℕ) : ℤ) ≤ s)
    (hst : s ≤ t) (ht : t ≤ width n) :
    row n h s - row n h t ≤ t - s + 1 := by
  have hv : (n - 1 : ℕ) ≤ corner n := by
    have hd : steep n ∈ generators n := steep_mem (by omega) le_rfl
    have hb : base n (steep n) = n - 1 := by
      simp [base, steep_sw (by omega : 2 ≤ n), steep_height le_rfl (by omega : n < 2 * n)]
    rw [← hb]
    exact Finset.single_le_sum (fun g _ => Nat.zero_le (base n g)) hd
  have hs₀ : 0 ≤ s := by omega
  have ht₀ : 0 ≤ t := hs₀.trans hst
  have htc : (t : ℝ) ≤ width n := by exact_mod_cast ht
  unfold row
  suffices hceil : ⌈excess n s⌉ ≤ ⌈excess n t⌉ + 1 by omega
  by_cases hsc : (corner n : ℤ) ≤ s
  · have hmono := excess_mono_from_corner (n := n)
      (s := (s : ℝ)) (t := (t : ℝ)) (by exact_mod_cast hsc) (by exact_mod_cast hst) htc
    have := Int.ceil_mono hmono
    omega
  · have hlo : 0 ≤ (corner n : ℝ) - s := by
      exact sub_nonneg.mpr (by exact_mod_cast (show s ≤ corner n by omega))
    have hhi : (corner n : ℝ) - s ≤ (n - 1 : ℕ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show (corner n : ℤ) ≤ (n - 1 : ℕ) + s by omega)
    have hform := excess_first_edge hn hlo hhi
    rw [sub_sub_cancel] at hform
    have hp : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hceil₁ : ⌈excess n s⌉ ≤ 1 := Int.ceil_le.mpr (by
      rw [hform]
      simpa only [Int.cast_one] using (div_le_one hp).2 hhi)
    have hceil₀ : 0 ≤ ⌈excess n t⌉ := by
      simpa using Int.ceil_mono (excess_nonneg (by exact_mod_cast ht₀) htc)
    omega

private def mirror (d : Direction) : Direction := (-d.1, d.2)

private theorem mirror_mem {n : ℕ} {d : Direction} (hd : d ∈ generators n) :
    mirror d ∈ generators n := by
  obtain ⟨ha, ha', hb, hb', hc⟩ := mem_generators.mp hd
  apply mem_generators.mpr
  simpa only [mirror, Int.natAbs_neg] using
    (show -(n : ℤ) ≤ -d.1 ∧ -d.1 ≤ (n : ℤ) ∧ _ from
      ⟨by omega, by omega, hb, hb', hc⟩)

private theorem mirror_height (n : ℕ) (d : Direction) :
    height n (mirror d) = height n d := by simp [height, mirror]

private theorem sum_mirror_real (n : ℕ) (f : Direction → ℝ) :
    (∑ d ∈ generators n, f (mirror d)) = ∑ d ∈ generators n, f d := by
  refine Finset.sum_nbij' mirror mirror (fun _ => mirror_mem) (fun _ => mirror_mem) ?_ ?_ ?_
  · intro d _
    simp [mirror]
  · intro d _
    simp [mirror]
  · intro _ _
    rfl

private theorem mirror_cost {n : ℕ} {d : Direction} (hd : d ∈ generators n) :
    cost (mirror d) - 1 = -(cost d - 1) := by
  have hb : (0 : ℝ) < d.2 := by exact_mod_cast (mem_generators.mp hd).2.2.1
  simp only [cost, mirror, Int.cast_neg]
  field_simp
  ring

private theorem objective_reflect {n : ℕ} {y : ℝ} {w : Direction → ℝ}
    (hw : Feasible n y w) :
    ∃ u, Feasible n (width n - y) u ∧ objective n u - (width n - y) = objective n w - y := by
  let u : Direction → ℝ := fun d => (height n d : ℝ) - w (mirror d)
  have hsum : (∑ d ∈ generators n, (height n d : ℝ)) = width n := by
    simp [width, Nat.cast_sum]
  have hu : Feasible n (width n - y) u := by
    constructor
    · intro d hd
      have h := hw.1 (mirror d) (mirror_mem hd)
      rw [mirror_height] at h
      exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
    · simp only [u, Finset.sum_sub_distrib, hsum, sum_mirror_real, hw.2]
  have hterm (d : Direction) (hd : d ∈ generators n) :
      (cost d - 1) * u d =
        (cost d - 1) * height n d + (cost (mirror d) - 1) * w (mirror d) := by
    rw [mirror_cost hd]
    dsimp [u]
    ring
  have hzero : (∑ d ∈ generators n, (cost d - 1) * (height n d : ℝ)) = 0 := by
    have he : (∑ d ∈ generators n, (cost (mirror d) - 1) * (height n (mirror d) : ℝ)) =
        -(∑ d ∈ generators n, (cost d - 1) * (height n d : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      rw [mirror_cost hd, mirror_height, neg_mul]
    rw [sum_mirror_real n (fun d => (cost d - 1) * (height n d : ℝ))] at he
    linarith
  have hlinear (f : Direction → ℝ) :
      (∑ d ∈ generators n, (cost d - 1) * f d) =
        objective n f - (∑ d ∈ generators n, f d) +
          ∑ d ∈ generators n, cost d * (base n d : ℝ) := by
    unfold objective
    simp only [sub_mul, mul_sub, one_mul, Finset.sum_sub_distrib]
    ring
  have he := Finset.sum_congr (s₁ := generators n) rfl hterm
  rw [hlinear, hu.2, Finset.sum_add_distrib, hzero, zero_add, sum_mirror_real n (fun d => (cost d - 1) * w d), hlinear, hw.2] at he
  exact ⟨u, hu, by linarith⟩

private theorem excess_reflect_le {n : ℕ} {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ width n) :
    excess n (width n - y) - (width n - y) ≤ excess n y - y := by
  suffices excess n (width n - y) - (width n - y) + y ≤ excess n y by linarith
  apply le_csInf (feasible_nonempty hy hy')
  rintro e ⟨w, hw, rfl⟩
  obtain ⟨u, hu, he⟩ := objective_reflect hw
  linarith [excess_le hu]

theorem row_reflect {n : ℕ} (h y : ℤ) (hy : 0 ≤ y) (hy' : y ≤ width n) :
    row n h ((width n : ℤ) - y) = row n h y := by
  have h₁ : 0 ≤ (y : ℝ) := by exact_mod_cast hy
  have h₂ : (y : ℝ) ≤ width n := by exact_mod_cast hy'
  have hle := excess_reflect_le h₁ h₂
  have hge := excess_reflect_le (n := n) (y := (width n : ℝ) - y) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hge
  have he := le_antisymm hle hge
  have hc := congrArg Int.ceil he
  have hcast : (width n : ℝ) - y = (((width n : ℤ) - y : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast] at hc
  simp only [sub_eq_add_neg, ← Int.cast_neg, Int.ceil_add_intCast] at hc
  simp only [row, sub_eq_add_neg]
  omega

private def negative (n : ℕ) := (generators n).filter fun d => d.1 < 0

private def positive (n : ℕ) := (generators n).filter fun d => 0 < d.1

private def vertical (n : ℕ) := (generators n).filter fun d => d.1 = 0

private theorem sum_negative_eq_positive (n : ℕ) :
    (∑ d ∈ negative n, height n d) = ∑ d ∈ positive n, height n d := by
  refine Finset.sum_nbij' mirror mirror ?_ ?_ ?_ ?_ (fun d _ => (mirror_height n d).symm)
  · intro d hd
    obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨mirror_mem hg, by dsimp [mirror]; omega⟩
  · intro d hd
    obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨mirror_mem hg, by dsimp [mirror]; omega⟩
  · intro d _
    simp [mirror]
  · intro d _
    simp [mirror]

private theorem width_partition (n : ℕ) :
    width n = 2 * (∑ d ∈ negative n, height n d) + ∑ d ∈ vertical n, height n d := by
  have hs (d : Direction) :
      (if d.1 < 0 then height n d else 0) + (if 0 < d.1 then height n d else 0) +
        (if d.1 = 0 then height n d else 0) = height n d := by
    rcases lt_trichotomy d.1 0 with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h]
  have h := Finset.sum_congr (s₁ := generators n) rfl (fun d _ => hs d)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at h
  change (∑ d ∈ negative n, height n d) + (∑ d ∈ positive n, height n d) +
    (∑ d ∈ vertical n, height n d) = width n at h
  rw [← sum_negative_eq_positive] at h
  omega

private def downwardToDiagonal (n : ℕ) := (generators n).filter southwest

private theorem sum_sw (n : ℕ) :
    (∑ d ∈ downwardToDiagonal n, height n d) = corner n := by
  simp [downwardToDiagonal, Finset.sum_filter, corner, base]

private def diagonalAndShallow (n : ℕ) : Finset Direction :=
  {(-1, 1), (-1, n), (-(↑(n - 1) : ℤ), n), (-1, n - 1), (-(↑(n - 2) : ℤ), n - 1)}

private theorem diagonalAndShallow_mem {n : ℕ} (hn : 7 ≤ n) {d : Direction}
    (hd : d ∈ diagonalAndShallow n) :
    d ∈ negative n ∧ ¬ southwest d := by
  have hcop (m : ℕ) (hm : 1 ≤ m) : Nat.Coprime (m - 1) m := by
    have hsum : m - 1 + 1 = m := by omega
    conv_rhs => rw [← hsum]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  simp only [diagonalAndShallow, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [negative, Finset.mem_filter, mem_generators, southwest, Int.natAbs_neg,
      Int.natAbs_natCast]
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, ?_⟩, by omega⟩, by omega⟩
  · simp
  · simp
  · exact hcop n (by omega)
  · simp
  · have he : n - 1 - 1 = n - 2 := by omega
    simpa only [he] using hcop (n - 1) (by omega)

private theorem sum_diagonalAndShallow {n : ℕ} (hn : 7 ≤ n) :
    (∑ d ∈ diagonalAndShallow n, height n d) = n + 2 * n + 2 * (n - 1) := by
  have hdiv : n / (n - 1) = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hn₁ : 1 ≤ n := by omega
  have hn₂ : 1 ≤ n - 1 := by omega
  have hm : n - 2 ≤ n - 1 := by omega
  have h₁ : (-1 : ℤ) ≠ -(↑(n - 1) : ℤ) := by omega
  have h₂ : (-1 : ℤ) ≠ -(↑(n - 2) : ℤ) := by omega
  have h₃ : (-(↑(n - 1) : ℤ)) ≠ -(↑(n - 2) : ℤ) := by omega
  have h₄ : (1 : ℕ) ≠ n := by omega
  have h₅ : (1 : ℕ) ≠ n - 1 := by omega
  have h₆ : n ≠ n - 1 := by omega
  simp [diagonalAndShallow, h₁, h₂, h₃, h₄, h₅, h₆, height, hdiv,
    max_eq_right hn₁, max_eq_right hn₂, max_eq_right hm,
    Nat.div_self (show 0 < n by omega)]
  omega

/-- Inequality (2), twice the vertical distance from the top of the diagonal. -/
theorem midpoint_gap {n : ℕ} (hn : 7 ≤ n) :
    2 * (corner n + n) + (9 * n - 4) ≤ width n := by
  have hv : (0, 1) ∈ vertical n := by
    simp [vertical, mem_generators]
    omega
  have hheight : height n (0, 1) = n := by simp [height]
  have hvertical : n ≤ ∑ d ∈ vertical n, height n d := by
    calc
      n = height n (0, 1) := hheight.symm
      _ ≤ _ := Finset.single_le_sum (fun d _ => Nat.zero_le (height n d)) hv
  have hs : Disjoint (downwardToDiagonal n) (diagonalAndShallow n) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd he
    exact (diagonalAndShallow_mem hn he).2 (Finset.mem_filter.mp hd).2
  have hsub : downwardToDiagonal n ∪ diagonalAndShallow n ⊆ negative n := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨hg, hs⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hg, by dsimp [southwest] at hs; omega⟩
    · exact (diagonalAndShallow_mem hn hd).1
  have hneg := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun d _ _ => Nat.zero_le (height n d))
  rw [Finset.sum_union hs, sum_sw, sum_diagonalAndShallow hn] at hneg
  rw [width_partition]
  omega

private theorem half_width_available (n : ℕ) :
    (width n : ℝ) ≤ 2 * ∑ d ∈ generators n, (if d.1 ≤ 0 then (height n d : ℝ) else 0) := by
  have he : (∑ d ∈ generators n, if d.1 ≤ 0 then height n d else 0) =
      (∑ d ∈ negative n, height n d) + (∑ d ∈ vertical n, height n d) := by
    simp only [negative, vertical, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rcases lt_trichotomy d.1 0 with h | h | h
    · simp [h.le, h, h.ne]
    · simp [h]
    · simp [h.ne', h.not_ge, not_lt_of_gt h]
  have hw := width_partition n
  have h : width n ≤ 2 * ∑ d ∈ generators n, (if d.1 ≤ 0 then height n d else 0) := by
    rw [he, hw]
    omega
  exact_mod_cast h

private theorem left_antitone {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 2 * t ≤ width n) : excess n t - t ≤ excess n s - s := by
  by_cases he : s = t
  · simp [he]
  have htW : t ≤ width n := by linarith
  suffices excess n t - (t - s) ≤ excess n s by linarith
  apply le_csInf (feasible_nonempty hs (hst.trans htW))
  rintro e ⟨w, hw, rfl⟩
  let rem : Direction → ℝ := fun d => if d.1 ≤ 0 then (height n d : ℝ) - w d else 0
  let R : ℝ := ∑ d ∈ generators n, rem d
  have hrem (d) (hd : d ∈ generators n) : 0 ≤ rem d ∧ rem d ≤ height n d - w d := by
    dsimp [rem]
    split
    · exact ⟨sub_nonneg.mpr (hw.1 d hd).2, le_rfl⟩
    · exact ⟨le_rfl, sub_nonneg.mpr (hw.1 d hd).2⟩
  have hR : t - s ≤ R := by
    have hsum (d) (hd : d ∈ generators n) :
        (if d.1 ≤ 0 then (height n d : ℝ) else 0) ≤ rem d + w d := by
      dsimp [rem]
      split
      · linarith
      · simpa using (hw.1 d hd).1
    have h := Finset.sum_le_sum (s := generators n) hsum
    rw [Finset.sum_add_distrib, hw.2] at h
    change _ ≤ R + s at h
    linarith [half_width_available n]
  have hRpos : 0 < R := lt_of_lt_of_le (sub_pos.mpr (lt_of_le_of_ne hst he)) hR
  let a : ℝ := (t-s)/R
  have ha₀ : 0 ≤ a := div_nonneg (sub_nonneg.mpr hst) hRpos.le
  have ha₁ : a ≤ 1 := (div_le_one hRpos).2 hR
  have haR : a * R = t - s := div_mul_cancel₀ _ hRpos.ne'
  let u : Direction → ℝ := fun d => w d + a * rem d
  have hu : Feasible n t u := by
    constructor
    · intro d hd
      obtain ⟨h₀, h₁⟩ := hrem d hd
      have hm₀ := mul_nonneg ha₀ h₀
      have hm₁ := mul_le_mul_of_nonneg_right ha₁ h₀
      dsimp [u]
      constructor <;> linarith [(hw.1 d hd).1]
    · dsimp [u]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2]
      change s + a * R = t
      linarith
  have hcost (d) (hd : d ∈ generators n) :
      cost d * (u d - base n d) ≤ cost d * (w d - base n d) + a * rem d := by
    by_cases hd₀ : d.1 ≤ 0
    · have hb : (0 : ℝ) < d.2 := by exact_mod_cast (mem_generators.mp hd).2.2.1
      have hd' : (d.1 : ℝ) ≤ 0 := by exact_mod_cast hd₀
      have hc : cost d ≤ 1 := (div_le_one hb).2 (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg ha₀ (hrem d hd).1)
      dsimp [u]
      linarith
    · simp [u, rem, hd₀]
  have h := Finset.sum_le_sum (s := generators n) hcost
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  change objective n u ≤ objective n w + a * R at h
  linarith [excess_le hu]

/-- The lower half of the integer left boundary is antitone. -/
theorem row_antitone {n : ℕ} (h : ℤ) {s t : ℤ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 2 * t ≤ width n) :
    row n h t ≤ row n h s := by
  have ht' : 2 * (t : ℝ) ≤ width n := by exact_mod_cast ht
  have hh := left_antitone (n := n) (s := (s : ℝ)) (by exact_mod_cast hs) (by exact_mod_cast hst) ht'
  have hceil := Int.ceil_mono hh
  simp only [sub_eq_add_neg, ← Int.cast_neg, Int.ceil_add_intCast] at hceil
  unfold row
  omega

theorem row_below_diagonal {n : ℕ} (hn : 7 ≤ n) (h y : ℤ)
    (hy₀ : (corner n : ℤ) - (n - 1 : ℕ) ≤ y) (hy₁ : y < corner n) :
    row n h y = h - y + 1 := by
  have hq₀ : 0 < (corner n : ℝ) - y :=
    sub_pos.mpr (by exact_mod_cast hy₁)
  have hq₁ : (corner n : ℝ) - y ≤ (n - 1 : ℕ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show (corner n : ℤ) ≤ (n - 1 : ℕ) + y by omega)
  have he := excess_first_edge hn hq₀.le hq₁
  rw [sub_sub_cancel] at he
  have hp : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hu : ⌈excess n y⌉ ≤ 1 := Int.ceil_le.mpr (by
    rw [he]
    simpa only [Int.cast_one] using (div_le_one hp).2 hq₁)
  have hl : 0 < ⌈excess n y⌉ := Int.lt_ceil.mpr (by
    rw [he, Int.cast_zero]
    exact div_pos hq₀ hp)
  unfold row
  omega

theorem row_two_edges_below {n : ℕ} (hn : 7 ≤ n) (h y : ℤ)
    (hy₀ : (corner n : ℤ) - (n - 1 : ℕ) - (n - 2 : ℕ) ≤ y)
    (hy₁ : y < (corner n : ℤ) - (n - 1 : ℕ)) :
    row n h y = h - y + 2 := by
  have hq₀ : 0 < (corner n : ℝ) - (n - 1 : ℕ) - y := by
    apply sub_pos.mpr
    have hh : (y : ℝ) + (n - 1 : ℕ) < corner n := by
      exact_mod_cast (show y + ((n - 1 : ℕ) : ℤ) < corner n by omega)
    linarith
  have hq₁ : (corner n : ℝ) - (n - 1 : ℕ) - y ≤ (n - 2 : ℕ) := by
    have hh : (corner n : ℝ) ≤ (y : ℝ) + (n - 1 : ℕ) + (n - 2 : ℕ) := by
      exact_mod_cast (show (corner n : ℤ) ≤ y + (n - 1 : ℕ) + (n - 2 : ℕ) by omega)
    linarith
  have he := excess_second_edge hn hq₀.le hq₁
  rw [sub_sub_cancel] at he
  have hp : (0 : ℝ) < (n - 2 : ℕ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hu : ⌈excess n y⌉ ≤ 2 := Int.ceil_le.mpr (by
    rw [he]
    linarith [(div_le_one hp).2 hq₁])
  have hl : 1 < ⌈excess n y⌉ := Int.lt_ceil.mpr (by
    rw [he, Int.cast_one]
    linarith [div_pos hq₀ hp])
  unfold row
  omega

def diagonalLevel (n : ℕ) : ℤ := 2 * (corner n : ℤ) + n

def sectorStart (n : ℕ) : ℤ := corner n + ((n : ℤ) + 1) / 2

def diagonalFloor (n : ℕ) : ℤ := diagonalLevel n - sectorStart n

end MehrdadFacets
