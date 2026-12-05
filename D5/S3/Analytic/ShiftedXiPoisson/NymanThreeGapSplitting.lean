/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.BoxIntegral.UnitPartition]
   utility: none
   digest: Control the critical remainder for three moving squared gaps. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanTwoGapFixedTail
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure

/-! # Three moving squared gaps -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting

open NymanFiniteGapMovingDepth (positiveRemainder reciprocalProduct)

private theorem pair_boundary (t z s : ℝ) (n : ℕ) :
    (1 + s * z)⁻¹ * positiveRemainder [t, z] n 0 - positiveRemainder [t, z] n s =
      (1 + s * z)⁻¹ * (1 - (1 + s * t)⁻¹) * t ^ n := by
  induction n with
  | zero => simp [positiveRemainder, reciprocalProduct]; ring
  | succ n ih =>
    have hstep (x : ℝ) : positiveRemainder [t, z] (n + 1) x =
        positiveRemainder [z] (n + 1) x + t * positiveRemainder [t, z] n x := by
      rw [positiveRemainder.eq_3]
    rw [hstep 0, hstep s]
    simp only [NymanTwoGapSplitting.singleton, zero_mul, add_zero, inv_one, mul_one, pow_succ t]
    linear_combination t * ih

private theorem triple_boundary (r t z s : ℝ) (n : ℕ) :
    (1 + s * z)⁻¹ * positiveRemainder [r, t, z] n 0 - positiveRemainder [r, t, z] n s =
      (1 + s * z)⁻¹ *
        ((1 - (1 + s * t)⁻¹) * positiveRemainder [r, t] n 0 +
          (1 + s * t)⁻¹ * (1 - (1 + s * r)⁻¹) * r ^ n) := by
  induction n with
  | zero => simp [positiveRemainder, reciprocalProduct]; ring
  | succ n ih =>
    have hpair := pair_boundary t z s (n + 1)
    have hstep (x : ℝ) : positiveRemainder [r, t, z] (n + 1) x =
        positiveRemainder [t, z] (n + 1) x + r * positiveRemainder [r, t, z] n x := by
      rw [positiveRemainder.eq_3]
    have htwo : positiveRemainder [r, t] (n + 1) 0 =
        t ^ (n + 1) + r * positiveRemainder [r, t] n 0 := by
      simp only [positiveRemainder.eq_3, NymanTwoGapSplitting.singleton, zero_mul, add_zero,
        inv_one, mul_one, positiveRemainder.eq_2, zero_add, pow_succ' t]
    rw [hstep 0, hstep s, htwo, pow_succ r]
    linear_combination hpair + r * ih

open scoped BigOperators

private theorem homogeneous_cons (r : ℝ) (rates : List ℝ) (n : ℕ) :
    positiveRemainder (r :: rates) n 0 =
      ∑ i ∈ Finset.range (n + 1), r ^ i * positiveRemainder rates (n - i) 0 := by
  rw [NymanTwoGapFixedTail.remainder_cons_sum, Finset.sum_range_succ]
  have hzero (rs : List ℝ) : positiveRemainder rs 0 0 = 1 := by
    simp [positiveRemainder, reciprocalProduct]
  simp only [Nat.sub_self, hzero, mul_one]

private theorem homogeneous_pair (r t : ℝ) (n : ℕ) :
    positiveRemainder [r, t] n 0 = ∑ i ∈ Finset.range (n + 1), r ^ i * t ^ (n - i) := by
  rw [homogeneous_cons]
  simp only [NymanTwoGapSplitting.singleton, zero_mul, add_zero, inv_one, mul_one]

private theorem homogeneous_triple (r t z : ℝ) (n : ℕ) :
    positiveRemainder [r, t, z] n 0 =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n - i + 1), r ^ i * t ^ j * z ^ (n - i - j) := by
  rw [homogeneous_cons]
  simp only [homogeneous_pair, Finset.mul_sum, mul_assoc]

private theorem power_product_le (α β γ : ℝ) {k i j h : ℕ} (horder : i + j + h ≤ k) :
    Real.exp (α / k) ^ i * Real.exp (β / k) ^ j * Real.exp (γ / k) ^ h ≤
      Real.exp (max |α| (max |β| |γ|)) := by
  let M := max |α| (max |β| |γ|)
  have hM : 0 ≤ M := (abs_nonneg α).trans (le_max_left ..)
  have ha : α ≤ M := (le_abs_self α).trans (le_max_left ..)
  have hb : β ≤ M := (le_abs_self β).trans ((le_max_left ..).trans (le_max_right ..))
  have hc : γ ≤ M := (le_abs_self γ).trans ((le_max_right ..).trans (le_max_right ..))
  match k with
  | 0 => simp
  | k + 1 =>
    have hk : 0 < (↑(k + 1) : ℝ) := by positivity
    have hsum : (i : ℝ) + j + h ≤ (↑(k + 1) : ℝ) := by exact_mod_cast horder
    simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    calc
      (i : ℝ) * (α / ↑(k + 1)) + j * (β / ↑(k + 1)) + h * (γ / ↑(k + 1))
          = ((i : ℝ) * α + j * β + h * γ) / ↑(k + 1) := by ring
      _ ≤ (((i : ℝ) + j + h) * M) / ↑(k + 1) := by
        apply div_le_div_of_nonneg_right _ hk.le
        rw [add_mul, add_mul]
        gcongr
      _ ≤ ((↑(k + 1) : ℝ) * M) / ↑(k + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hM) hk.le
      _ = M := by field_simp

open Filter MeasureTheory Set
open scoped Pointwise Topology

def triangle : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

private theorem triangle_closed : IsClosed triangle := by
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

private theorem triangle_convex : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hxsum⟩
  rcases hy with ⟨hy0, hy1, hysum⟩
  change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
    (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 1
  refine ⟨by positivity, by positivity, ?_⟩
  have hx' := mul_le_mul_of_nonneg_left hxsum ha
  have hy' := mul_le_mul_of_nonneg_left hysum hb
  nlinarith

private theorem triangle_bounded : Bornology.IsBounded triangle := by
  refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := fun _ => 1)).isBounded.subset ?_
  intro x hx
  rcases hx with ⟨hx0, hx1, hxsum⟩
  constructor
  · intro i
    fin_cases i
    · exact hx0
    · exact hx1
  · intro i
    fin_cases i
    · exact le_trans (le_add_of_nonneg_right hx1) hxsum
    · exact le_trans (le_add_of_nonneg_left hx0) hxsum

noncomputable def simplexExp (α β γ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.exp (x 0 * α + x 1 * β + (1 - (x 0 + x 1)) * γ)

private theorem simplexExp_continuous (α β γ : ℝ) : Continuous (simplexExp α β γ) := by
  unfold simplexExp
  fun_prop

private abbrev GridIndex (k : ℕ) := Σ i : Fin (k + 1), Fin (k - i.val + 1)

private abbrev triangleLattice (k : ℕ) : Set (Fin 2 → ℝ) :=
  triangle ∩ ((k : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) :
    Set (Fin 2 → ℝ))

private noncomputable def gridPoint {k : ℕ} [NeZero k] (w : GridIndex k) : triangleLattice k := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  have hw : w.1.val + w.2.val ≤ k := by have := w.1.isLt; have := w.2.isLt; omega
  have hsum : (w.1.val : ℝ) + w.2.val ≤ k := by exact_mod_cast hw
  refine ⟨![(w.1.val : ℝ) / k, (w.2.val : ℝ) / k], ⟨?_, ?_⟩⟩
  · change 0 ≤ (w.1.val : ℝ) / k ∧ 0 ≤ (w.2.val : ℝ) / k ∧
      (w.1.val : ℝ) / k + (w.2.val : ℝ) / k ≤ 1
    refine ⟨by positivity, by positivity, ?_⟩
    rwa [← add_div, div_le_one hk]
  · refine BoxIntegral.unitPartition.mem_smul_span_iff.mpr ?_
    intro i
    fin_cases i
    · refine ⟨(w.1.val : ℤ), ?_⟩
      change (w.1.val : ℝ) = ↑k * ((w.1.val : ℝ) / k)
      field_simp
    · refine ⟨(w.2.val : ℤ), ?_⟩
      change (w.2.val : ℝ) = ↑k * ((w.2.val : ℝ) / k)
      field_simp

private theorem gridPoint_injective {k : ℕ} [NeZero k] :
    Function.Injective (@gridPoint k _) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hcoord (a : Fin 2) := congrFun (congrArg Subtype.val h) a
  have hi : i = i' := by
    have hzero := hcoord 0
    change (i.val : ℝ) / k = (i'.val : ℝ) / k at hzero
    apply Fin.ext
    exact_mod_cast (div_left_inj' hk).mp hzero
  subst i'
  have hj : j = j' := by
    have hone := hcoord 1
    change (j.val : ℝ) / k = (j'.val : ℝ) / k at hone
    apply Fin.ext
    exact_mod_cast (div_left_inj' hk).mp hone
  subst j'
  rfl

private theorem gridPoint_surjective {k : ℕ} [NeZero k] :
    Function.Surjective (@gridPoint k _) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  intro w
  obtain ⟨hw0, hw1, hws⟩ := w.property.1
  obtain ⟨u, hu⟩ := BoxIntegral.unitPartition.mem_smul_span_iff.mp w.property.2 0
  obtain ⟨v, hv⟩ := BoxIntegral.unitPartition.mem_smul_span_iff.mp w.property.2 1
  change (u : ℝ) = (k : ℝ) * w.val 0 at hu
  change (v : ℝ) = (k : ℝ) * w.val 1 at hv
  have hu₀ : 0 ≤ u := by exact_mod_cast (hu ▸ mul_nonneg hk.le hw0)
  have hv₀ : 0 ≤ v := by exact_mod_cast (hv ▸ mul_nonneg hk.le hw1)
  have hu' : (u.toNat : ℝ) = (k : ℝ) * w.val 0 := by
    exact (show (u.toNat : ℝ) = (u : ℝ) by exact_mod_cast Int.toNat_of_nonneg hu₀).trans hu
  have hv' : (v.toNat : ℝ) = (k : ℝ) * w.val 1 := by
    exact (show (v.toNat : ℝ) = (v : ℝ) by exact_mod_cast Int.toNat_of_nonneg hv₀).trans hv
  have hsum : u.toNat + v.toNat ≤ k := by
    have hsum' : (u.toNat : ℝ) + (v.toNat : ℝ) ≤ (k : ℝ) := by
      rw [hu', hv', ← mul_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hws hk.le
    exact_mod_cast hsum'
  refine ⟨⟨⟨u.toNat, by omega⟩, ⟨v.toNat, by change v.toNat < k - u.toNat + 1; omega⟩⟩, ?_⟩
  apply Subtype.ext
  funext i
  fin_cases i
  · change (u.toNat : ℝ) / k = w.val 0
    rw [div_eq_iff hk.ne']
    simpa only [mul_comm] using hu'
  · change (v.toNat : ℝ) / k = w.val 1
    rw [div_eq_iff hk.ne']
    simpa only [mul_comm] using hv'

private noncomputable def gridEquiv (k : ℕ) [NeZero k] : GridIndex k ≃ triangleLattice k :=
  Equiv.ofBijective gridPoint ⟨gridPoint_injective, gridPoint_surjective⟩

private theorem tsum_simplexExp_eq (α β γ : ℝ) {k : ℕ} [NeZero k] :
    (∑' x : triangleLattice k, simplexExp α β γ x.val) =
      positiveRemainder [Real.exp (α / k), Real.exp (β / k), Real.exp (γ / k)] k 0 := by
  classical
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  rw [← (gridEquiv k).tsum_eq, tsum_fintype, Fintype.sum_sigma, homogeneous_triple,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hi : i.val ≤ k := by have := i.isLt; omega
  have hj : j.val ≤ k - i.val := by have := j.isLt; omega
  change Real.exp ((i.val : ℝ) / k * α + (j.val : ℝ) / k * β +
      (1 - ((i.val : ℝ) / k + (j.val : ℝ) / k)) * γ) = _
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, Nat.cast_sub hj, Nat.cast_sub hi]
  apply congrArg Real.exp
  field_simp
  ring

private theorem homogeneous_limit (α β γ : ℝ) :
    Tendsto (fun k : ℕ =>
      positiveRemainder [Real.exp (α / k), Real.exp (β / k), Real.exp (γ / k)] k 0 /
        (k : ℝ) ^ 2) atTop (𝓝 (∫ x in triangle, simplexExp α β γ x)) := by
  have h := tendsto_tsum_div_pow_atTop_integral triangle (simplexExp α β γ)
    (simplexExp_continuous α β γ) triangle_bounded triangle_closed.measurableSet
    (triangle_convex.addHaar_frontier volume)
  simp only [Fintype.card_fin] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : NeZero k := ⟨hk.ne'⟩
  rw [tsum_simplexExp_eq]

noncomputable def rate (α : ℝ) (k : ℕ) : ℝ := Real.exp (α / k)

noncomputable def envelope (α β γ : ℝ) : ℝ := Real.exp (max |α| (max |β| |γ|))

private theorem envelope_nonneg (α β γ : ℝ) : 0 ≤ envelope α β γ := Real.exp_nonneg _

theorem homogeneous_pair_le (α β γ : ℝ) {k n : ℕ} (hn : n ≤ k) :
    positiveRemainder [rate α k, rate β k] n 0 ≤ ((n : ℝ) + 1) * envelope α β γ := by
  rw [homogeneous_pair]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), envelope α β γ := by
      apply Finset.sum_le_sum
      intro i hi
      have h : i + (n - i) + 0 ≤ k := by
        have := Finset.mem_range.mp hi
        omega
      simpa [rate, envelope] using power_product_le α β γ h
    _ = _ := by simp

theorem homogeneous_triple_le (α β γ : ℝ) {k n : ℕ} (hn : n ≤ k) :
    positiveRemainder [rate α k, rate β k, rate γ k] n 0 ≤
      ((n : ℝ) + 1) ^ 2 * envelope α β γ := by
  rw [homogeneous_triple]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (((n : ℝ) + 1) * envelope α β γ) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ j ∈ Finset.range (n - i + 1), envelope α β γ := by
          apply Finset.sum_le_sum
          intro j hj
          have h : i + j + (n - i - j) ≤ k := by
            have := Finset.mem_range.mp hi
            have := Finset.mem_range.mp hj
            omega
          exact power_product_le α β γ h
        _ = (((n - i : ℕ) : ℝ) + 1) * envelope α β γ := by simp
        _ ≤ ((n : ℝ) + 1) * envelope α β γ := by
          exact mul_le_mul_of_nonneg_right
            (add_le_add (Nat.cast_le.mpr (Nat.sub_le n i)) le_rfl) (envelope_nonneg ..)
    _ = _ := by simp [pow_two, mul_assoc]

private theorem triple_boundary_le (α β γ s : ℝ) (hs : 0 ≤ s) {k n : ℕ} (hn : n ≤ k) :
    let r := rate α k
    let t := rate β k
    let z := rate γ k
    let diff := (1 + s * z)⁻¹ * positiveRemainder [r, t, z] n 0 -
      positiveRemainder [r, t, z] n s
    0 ≤ diff ∧ diff ≤ ((n : ℝ) + 1) * envelope α β γ := by
  dsimp only
  rw [triple_boundary]
  let r := rate α k
  let t := rate β k
  let z := rate γ k
  let B := ((n : ℝ) + 1) * envelope α β γ
  let u (x : ℝ) := (1 + s * x)⁻¹
  have hu (x : ℝ) (hx : 0 ≤ x) : 0 ≤ u x ∧ u x ≤ 1 := by
    have h : 1 ≤ 1 + s * x := le_add_of_nonneg_right (mul_nonneg hs hx)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans h), inv_le_one_of_one_le₀ h⟩
  have hr : 0 ≤ r := by dsimp [r, rate]; positivity
  have ht : 0 ≤ t := by dsimp [t, rate]; positivity
  have hz : 0 ≤ z := by dsimp [z, rate]; positivity
  have hpair : 0 ≤ positiveRemainder [r, t] n 0 :=
    NymanFiniteGapMovingDepth.positiveRemainder_nonneg _ (by simpa using And.intro hr ht) _
      le_rfl _
  have hpow : r ^ n ≤ envelope α β γ := by
    have horder : n + 0 + 0 ≤ k := by simpa using hn
    simpa [r, rate, envelope] using power_product_le α β γ horder
  have he₀ : 0 ≤ envelope α β γ := by dsimp [envelope]; positivity
  have heB : envelope α β γ ≤ B := by
    exact le_mul_of_one_le_left he₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hinner : u t * ((1 - u r) * r ^ n) ≤ u t * B := by
    refine mul_le_mul_of_nonneg_left (?_ : (1 - u r) * r ^ n ≤ B) (hu t ht).1
    calc
      _ ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right (sub_le_self _ (hu r hr).1) (pow_nonneg hr _)
      _ ≤ B := by rw [one_mul]; exact hpow.trans heB
  have h₀ : 0 ≤ (1 - u t) * positiveRemainder [r, t] n 0 + u t * ((1 - u r) * r ^ n) := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hu t ht).2) hpair)
      (mul_nonneg (hu t ht).1 (mul_nonneg (sub_nonneg.mpr (hu r hr).2) (pow_nonneg hr _)))
  change 0 ≤ u z * ((1 - u t) * positiveRemainder [r, t] n 0 + u t * (1 - u r) * r ^ n) ∧ _ ≤ B
  rw [mul_assoc]
  refine ⟨mul_nonneg (hu z hz).1 h₀, ?_⟩
  calc
    _ ≤ 1 * ((1 - u t) * positiveRemainder [r, t] n 0 + u t * ((1 - u r) * r ^ n)) :=
      mul_le_mul_of_nonneg_right (hu z hz).2 h₀
    _ ≤ (1 - u t) * B + u t * B := by
      rw [one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (homogeneous_pair_le α β γ hn)
        (sub_nonneg.mpr (hu t ht).2)) hinner
    _ = B := by ring

private theorem linear_over_quadratic_tendsto_zero (f : ℕ → ℝ) (E : ℝ)
    (hn : ∀ k, 0 ≤ f k) (hb : ∀ k, f k ≤ ((k : ℝ) + 1) * E) :
    Tendsto (fun k : ℕ => f k / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat E).comp (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun k : ℕ => E / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · exact Eventually.of_forall fun k => div_nonneg (hn k) (by positivity)
  · refine Eventually.of_forall fun k => ?_
    have hk : 0 < (k : ℝ) + 1 := by positivity
    calc
      _ ≤ (((k : ℝ) + 1) * E) / ((k : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right (hb k) (by positivity)
      _ = E / ((k : ℝ) + 1) := by field_simp

private theorem rate_one (a : ℝ) : Tendsto (rate a) atTop (𝓝 1) := by
  exact (NymanTwoGapSplitting.rate_tendsto 1 a).congr fun k => by simp [rate]

private theorem shifted_homogeneous_limit (α β γ : ℝ) (i : ℕ) :
    Tendsto (fun k : ℕ => positiveRemainder [rate α k, rate β k, rate γ k] (k - i) 0 /
      ((k : ℝ) + 1) ^ 2) atTop (𝓝 (∫ x in triangle, simplexExp α β γ x)) := by
  let I := ∫ x in triangle, simplexExp α β γ x
  let rates (k : ℕ) := [rate α k, rate β k, rate γ k]
  let D (k : ℕ) := ((k : ℝ) + 1) ^ 2
  induction i with
  | zero =>
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      rw [sub_zero] at h'
      refine h'.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      field_simp
      <;> ring
    have hp := (homogeneous_limit α β γ).mul (hratio.pow 2)
    rw [one_pow, mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [Nat.sub_zero, rate]
    field_simp
  | succ i ih =>
    have hPair (k : ℕ) : 0 ≤ positiveRemainder [rate β k, rate γ k] (k - i) 0 :=
      NymanFiniteGapMovingDepth.positiveRemainder_nonneg _
        (by simp [rate, Real.exp_nonneg]) _ le_rfl _
    have hPair' (k : ℕ) : positiveRemainder [rate β k, rate γ k] (k - i) 0 ≤
        ((k : ℝ) + 1) * envelope β γ α := by
      refine (homogeneous_pair_le β γ α (Nat.sub_le k i)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (add_le_add (Nat.cast_le.mpr (Nat.sub_le k i)) le_rfl) (envelope_nonneg ..)
    have hzero := linear_over_quadratic_tendsto_zero _ _ hPair hPair'
    have h := (ih.sub hzero).div (rate_one α) one_ne_zero
    rw [sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    have he : k - i = (k - (i + 1)) + 1 := by omega
    have hr : rate α k ≠ 0 := by simp [rate]
    have hstep : positiveRemainder (rates k) (k - i) 0 =
        positiveRemainder [rate β k, rate γ k] (k - i) 0 +
          rate α k * positiveRemainder (rates k) (k - (i + 1)) 0 := by
      rw [he, positiveRemainder.eq_3]
    change (positiveRemainder (rates k) (k - i) 0 / D k -
      positiveRemainder [rate β k, rate γ k] (k - i) 0 / D k) / rate α k = _
    rw [hstep, add_div, add_sub_cancel_left, mul_div_assoc, mul_div_cancel_left₀ _ hr]

private theorem moving_gap_limit (α β γ s : ℝ) (hs : 0 ≤ s) (i : ℕ) :
    Tendsto (fun k : ℕ => positiveRemainder [rate α k, rate β k, rate γ k] (k - i) s /
      ((k : ℝ) + 1) ^ 2) atTop
      (𝓝 ((∫ x in triangle, simplexExp α β γ x) / (1 + s))) := by
  let rates (k : ℕ) := [rate α k, rate β k, rate γ k]
  let u (k : ℕ) := (1 + s * rate γ k)⁻¹
  let f (k : ℕ) := u k * positiveRemainder (rates k) (k - i) 0 -
    positiveRemainder (rates k) (k - i) s
  have hn (k : ℕ) : 0 ≤ f k := (triple_boundary_le α β γ s hs (Nat.sub_le k i)).1
  have hb (k : ℕ) : f k ≤ ((k : ℝ) + 1) * envelope α β γ := by
    refine (triple_boundary_le α β γ s hs (Nat.sub_le k i)).2.trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr (Nat.sub_le k i)) le_rfl) (envelope_nonneg ..)
  have hf := linear_over_quadratic_tendsto_zero f _ hn hb
  have hu : Tendsto u atTop (𝓝 (1 + s)⁻¹) := by
    have h := ((rate_one γ).const_mul s).const_add 1
    rw [mul_one] at h
    exact h.inv₀ (by positivity)
  have h := (hu.mul (shifted_homogeneous_limit α β γ i)).sub hf
  rw [sub_zero, mul_comm ((1 + s)⁻¹), ← div_eq_mul_inv] at h
  refine h.congr fun k => ?_
  dsimp only [f, rates]
  rw [← mul_div_assoc, ← sub_div]
  congr 1
  ring

open NymanFiniteGapMovingDepth (positiveRemainder_nonneg)
open NymanTwoGapFixedTail (remainder_cons_sum remainder_zero_le_one remainder_cons_bound)

private theorem fixed_rate_limit {r s M C : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (rates : ℕ → List ℝ) (hM : 0 ≤ M)
    (hn : ∀ k x, x ∈ rates k → 0 ≤ x)
    (hb : ∀ k j, j ≤ k → positiveRemainder (rates k) j s ≤ M * ((k : ℝ) + 1) ^ 2)
    (hl : ∀ i : ℕ, Tendsto (fun k : ℕ =>
      positiveRemainder (rates k) (k - i) s / ((k : ℝ) + 1) ^ 2) atTop (𝓝 C))
    (i : ℕ) : Tendsto (fun k : ℕ =>
      positiveRemainder (r :: rates k) (k - i) s / ((k : ℝ) + 1) ^ 2)
        atTop (𝓝 (C / (1 - r))) := by
  let W (k : ℕ) := ((k : ℝ) + 1) ^ 2
  let f (k j : ℕ) := if j < k - i then r ^ j * (positiveRemainder (rates k) (k - i - j) s / W k)
    else 0
  have hsum : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr hr'
  have hpoint (j : ℕ) : Tendsto (f · j) atTop (𝓝 (r ^ j * C)) := by
    refine ((hl (i + j)).const_mul (r ^ j)).congr' ?_
    filter_upwards [eventually_gt_atTop (i + j)] with k hk
    have hj : j < k - i := by omega
    simp [f, W, hj, Nat.sub_sub]
  have hdom : ∀ᶠ k : ℕ in atTop, ∀ j, ‖f k j‖ ≤ r ^ j * M := by
    refine Eventually.of_forall fun k j => ?_
    have hk : 0 < W k := by dsimp [W]; positivity
    by_cases hj : j < k - i
    · have hnonneg := positiveRemainder_nonneg (rates k) (hn k) s hs (k - i - j)
      rw [show f k j = _ from ite_eq_left hj, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mpr (hb k _ (by omega))) (pow_nonneg hr j)
    · simp [f, hj, mul_nonneg (pow_nonneg hr j) hM]
  have ht := tendsto_tsum_of_dominated_convergence (hsum.mul_right M) hpoint hdom
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr hr'] at ht
  have ht' : Tendsto (fun k : ℕ =>
      (∑ j ∈ Finset.range (k - i), r ^ j * positiveRemainder (rates k) (k - i - j) s) / W k)
        atTop (𝓝 (C / (1 - r))) := by
    rw [show (1 - r)⁻¹ * C = C / (1 - r) by ring] at ht
    refine ht.congr fun k => ?_
    rw [tsum_eq_sum (s := Finset.range (k - i)) (fun j hj => by
      have hlt : ¬ j < k - i := by simpa only [Finset.mem_range] using hj
      simp [f, hlt])]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < k - i := Finset.mem_range.mp hj
    simp [f, hlt, mul_div_assoc]
  have hrate (k : ℕ) : ∀ x ∈ r :: rates k, 0 ≤ x := by simpa using And.intro hr (hn k)
  let Z (k : ℕ) := r ^ (k - i) * positiveRemainder (r :: rates k) 0 s
  have hz₀ (k : ℕ) : 0 ≤ Z k :=
    mul_nonneg (pow_nonneg hr _) (positiveRemainder_nonneg _ (hrate k) s hs 0)
  have hz₁ (k : ℕ) : Z k ≤ ((k : ℝ) + 1) * 1 := by
    have hz : Z k ≤ 1 := by
      simpa only [mul_one] using mul_le_mul (pow_le_one₀ hr hr'.le : r ^ (k - i) ≤ 1)
        (remainder_zero_le_one _ _ (hrate k) hs) (positiveRemainder_nonneg _ (hrate k) s hs 0)
        zero_le_one
    rw [mul_one]
    exact hz.trans (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hZ := linear_over_quadratic_tendsto_zero Z 1 hz₀ hz₁
  have h := ht'.add hZ
  rw [add_zero] at h
  refine h.congr fun k => ?_
  rw [remainder_cons_sum, add_div]

theorem moving_tail_limit_bound (α β γ s : ℝ) (hs : 0 ≤ s) (tail : List ℝ)
    (ht : ∀ x ∈ tail, 0 ≤ x ∧ x < 1) :
    let P := reciprocalProduct tail (-1)
    let rates (k : ℕ) := tail ++ [rate α k, rate β k, rate γ k]
    (∀ i : ℕ, Tendsto (fun k : ℕ => positiveRemainder (rates k) (k - i) s / ((k : ℝ) + 1) ^ 2)
      atTop (𝓝 ((∫ x in triangle, simplexExp α β γ x) * P / (1 + s)))) ∧
    1 ≤ P ∧ ∀ k j, j ≤ k →
      positiveRemainder (rates k) j s ≤ envelope α β γ * P * ((k : ℝ) + 1) ^ 2 := by
  let I := ∫ x in triangle, simplexExp α β γ x
  let E := envelope α β γ
  have hE : 1 ≤ E := by
    apply Real.one_le_exp
    exact (abs_nonneg α).trans (le_max_left ..)
  induction tail with
  | nil =>
    simp only [List.nil_append, reciprocalProduct, List.map_nil, List.prod_nil, mul_one]
    refine ⟨moving_gap_limit α β γ s hs, le_rfl, ?_⟩
    intro k j hj
    have hn : ∀ x ∈ [rate α k, rate β k, rate γ k], 0 ≤ x := by simp [rate, Real.exp_nonneg]
    have hnonneg := positiveRemainder_nonneg _ hn s hs (j + 1)
    have heq := NymanFiniteGapMovingDepth.positiveRemainder_difference _ hn s hs j
    have hle : positiveRemainder [rate α k, rate β k, rate γ k] j s ≤
        positiveRemainder [rate α k, rate β k, rate γ k] j 0 :=
      sub_nonneg.mp (heq ▸ mul_nonneg hs hnonneg)
    refine hle.trans ((homogeneous_triple_le α β γ hj).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hj) le_rfl) 2)
      (envelope_nonneg ..)
  | cons r tail ih =>
    obtain ⟨hr, hr'⟩ := ht r (List.mem_cons_self ..)
    obtain ⟨hlim, hP, hB⟩ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    let rates (k : ℕ) := tail ++ [rate α k, rate β k, rate γ k]
    let P := reciprocalProduct tail (-1)
    have hp : reciprocalProduct (r :: tail) (-1) = P / (1 - r) := by
      simp only [reciprocalProduct, List.map_cons, List.prod_cons, neg_mul, one_mul, P]
      rw [div_eq_mul_inv, sub_eq_add_neg, mul_comm]
    have hn (k : ℕ) (x : ℝ) (hx : x ∈ rates k) : 0 ≤ x := by
      rcases List.mem_append.mp hx with h | h
      · exact (ht x (List.mem_cons_of_mem _ h)).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> simp [rate, Real.exp_nonneg]
    dsimp only [List.cons_append] at hlim hB ⊢
    rw [hp]
    have hden : 0 < 1 - r := sub_pos.mpr hr'
    refine ⟨fun i => ?_, (le_div_iff₀ hden).mpr (by linarith), ?_⟩
    · have hh := fixed_rate_limit hr hr' hs rates (mul_nonneg (zero_le_one.trans hE)
        (zero_le_one.trans hP)) hn hB hlim i
      convert hh using 2
      change I * (P / (1 - r)) / (1 + s) = I * P / (1 + s) / (1 - r)
      ring
    · intro k j hj
      have hM : 1 ≤ E * P * ((k : ℝ) + 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE hP)
          (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)))
      have hh := remainder_cons_bound hr hr' hs (rates k) (hn k) hM (k := k) (hB k) j hj
      convert hh using 1
      change E * (P / (1 - r)) * _ = E * P * _ / (1 - r)
      ring

open NymanFiniteGapMovingDepth (depthRates depthRates_nonneg depthRemainder)
open NymanHigherGapCorrections (gapRemainder higherRemainderMass higherRemainder_integrable)
open NymanCriticalPairing
  (gapRemainder_eq_positiveRemainder positiveRemainder_scale finite_gap_series_critical_pairing
   positiveRemainder_perm binomialWeight binomialWeight_one_le reciprocalProduct_subcritical_pos
   normalizedRemainder_limit_and_bound criticalKernel_integral higherRemainderMass_binomial_limit)

/-- Three moving squared gap rates followed by a fixed gap vector. -/
noncomputable def splitTripleGapVector {N : ℕ} (v α β γ : ℝ) (q : Fin N → ℝ) (k : ℕ) :
    Fin (N + 2 + 1) → ℝ :=
  Fin.cons (Real.sqrt (v * Real.exp (α / k)))
    (Fin.cons (Real.sqrt (v * Real.exp (β / k))) (Fin.cons (Real.sqrt (v * Real.exp (γ / k))) q))

theorem splitTripleGapVector_rates {N : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (α β γ : ℝ) (q : Fin N → ℝ) (k : ℕ) :
    (List.ofFn fun j => (splitTripleGapVector v α β γ q k j) ^ 2) =
      [v * rate α k, v * rate β k, v * rate γ k] ++
        List.ofFn (fun j => (q j) ^ 2) := by
  simp only [splitTripleGapVector, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    rate, Real.sq_sqrt (mul_nonneg hv (Real.exp_pos _).le), List.cons_append, List.nil_append]

private theorem moving_tail_normalized_gap {N : ℕ} {v : ℝ} (hv : 0 < v) (α β γ : ℝ)
    (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v) (s : ℝ) (hs : 0 ≤ s) :
    let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
    let f (k : ℕ) :=
      positiveRemainder (List.ofFn fun j => (splitTripleGapVector v α β γ q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1) ^ 2)
    Tendsto f atTop
      (𝓝 ((∫ x in triangle, simplexExp α β γ x) * pg / (1 + v * s))) ∧
    ∀ k, 0 ≤ f k ∧ f k ≤ envelope α β γ * pg := by
  let tail := List.ofFn fun j => (q j) ^ 2
  let scaled := tail.map (· / v)
  have hscaled : ∀ x ∈ scaled, 0 ≤ x ∧ x < 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨div_nonneg (sq_nonneg _) hv.le, (div_lt_one hv).2 (hq j)⟩
  have hscale (k : ℕ) :
      positiveRemainder (List.ofFn fun j => (splitTripleGapVector v α β γ q k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1) ^ 2) =
      positiveRemainder (scaled ++ [rate α k, rate β k, rate γ k])
        k (v * s) / ((k : ℝ) + 1) ^ 2 := by
    have hp := List.perm_append_comm
      (l₁ := [v * rate α k, v * rate β k, v * rate γ k]) (l₂ := tail)
    rw [splitTripleGapVector_rates hv.le]
    rw [positiveRemainder_perm hp (by
      intro x hx
      obtain hx | hx := List.mem_append.mp hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact mul_nonneg hv.le (Real.exp_nonneg _)
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        positivity) s hs k]
    have hmap :
        (scaled ++ [rate α k, rate β k, rate γ k]).map (v * ·) =
          tail ++ [v * rate α k, v * rate β k, v * rate γ k] := by
      have hcancel (x : ℝ) : v * (x / v) = x := by field_simp [hv.ne']
      simp [scaled, List.map_append, List.map_map, Function.comp_def, hcancel]
    rw [← hmap, positiveRemainder_scale]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hv.ne')
  have h := moving_tail_limit_bound α β γ (v * s) (mul_nonneg hv.le hs) scaled hscaled
  refine ⟨(by simpa only [Nat.sub_zero] using (h.1 0).congr fun k => (hscale k).symm), fun k => ?_⟩
  dsimp only
  rw [hscale k]
  refine ⟨div_nonneg (positiveRemainder_nonneg _ ?_ _ (mul_nonneg hv.le hs) _) (by positivity),
    (div_le_iff₀ (by positivity : 0 < ((k : ℝ) + 1) ^ 2)).2 (h.2.2 k k le_rfl)⟩
  intro x hx
  obtain hx | hx := List.mem_append.mp hx
  · exact (hscaled x hx).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [rate, Real.exp_nonneg]

theorem critical_mass_from_gap_asymptotic (m n : ℕ) {a b v : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hcrit : b * v = 1) (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ r ∈ depthTail, 0 ≤ r ∧ r < b)
    (p : ℕ → Fin (n + 1) → ℝ) (weight : ℕ → ℝ) (G M : ℝ)
    (hgap : ∀ s : ℝ, 0 ≤ s →
      let f (k : ℕ) := weight k * positiveRemainder (List.ofFn fun j => (p k j) ^ 2) k s /
        (v ^ k * ((k : ℝ) + 1) ^ 2)
      Tendsto f atTop (𝓝 (G / (1 + v * s))) ∧ ∀ k, 0 ≤ f k ∧ f k ≤ M) :
    let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
    Tendsto (fun k : ℕ => weight k * higherRemainderMass m k n a (p k) /
      (binomialWeight d (n + k + 1) * ((k : ℝ) + 1) ^ 2)) atTop
      (𝓝 ((a ^ m)⁻¹ * b ^ (n + 1) * pd * G / Real.sqrt b)) := by
  let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
  let c := (a ^ m)⁻¹ * b ^ (n + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have hb1 : 1 ≤ b := by
    have hmem : (1 : ℝ) ∈ depthRates m a := by simp [depthRates]
    rcases List.mem_append.mp (hdepth.mem_iff.mp hmem) with hmax | htail
    · exact (List.eq_of_mem_replicate hmax).le
    · exact (hdt 1 htail).2.le
  have hpd : 0 < pd := reciprocalProduct_subcritical_pos (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact (div_lt_one hb).2 (hdt r hr).2)
  let w (k : ℕ) := binomialWeight d (n + k + 1) * ((k : ℝ) + 1) ^ 2
  let fd (u : ℝ) (j : ℕ) :=
    positiveRemainder (depthRates m a) j (u ^ 2) / (b ^ j * binomialWeight d j)
  let fg (u : ℝ) (k : ℕ) :=
    weight k * positiveRemainder (List.ofFn fun j => (p k j) ^ 2) k (u ^ 2)⁻¹ /
      (v ^ k * ((k : ℝ) + 1) ^ 2)
  let f (k : ℕ) (u : ℝ) :=
    weight k * (gapRemainder k n (p k) u * depthRemainder m (n + k + 1) a (u ^ 2)) / w k
  let K (u : ℝ) := (1 + b * u ^ 2)⁻¹ * (1 + v * (u ^ 2)⁻¹)⁻¹
  let g (u : ℝ) := (c * pd * G) * K u
  have heq (k : ℕ) (u : ℝ) (hu : 0 < u) : f k u = c * (fd u (n + k + 1) * fg u k) := by
    have hrate : b ^ (n + k + 1) * v ^ k = b ^ (n + 1) := by
      rw [show n + k + 1 = (n + 1) + k by omega, pow_add, mul_assoc, ← mul_pow, hcrit,
        one_pow, mul_one]
    dsimp only [f, w, c, fd, fg]
    rw [gapRemainder_eq_positiveRemainder k n _ _ hu, depthRemainder, div_mul_div_comm]
    have hden : b ^ (n + k + 1) * binomialWeight d (n + k + 1) *
        (v ^ k * ((k : ℝ) + 1) ^ 2) =
        b ^ (n + 1) * (binomialWeight d (n + k + 1) * ((k : ℝ) + 1) ^ 2) := by
      rw [← hrate]
      ring
    rw [hden]
    field_simp [hb.ne', (zero_lt_one.trans_le (binomialWeight_one_le d (n + k + 1))).ne']
  have hDCT : Tendsto (fun k : ℕ => ∫ u in Ioi (0 : ℝ), f k u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => c * pd * M * (1 + u ^ 2)⁻¹) ?_ ?_
      ((integrable_inv_one_add_sq.const_mul _).integrableOn) ?_
    · exact Eventually.of_forall fun k =>
        (((higherRemainder_integrable m k n ha (p k)).const_mul (weight k)).div_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      obtain ⟨hd0, hd1⟩ := (normalizedRemainder_limit_and_bound hb hdt d hdepth
        (u ^ 2) (sq_nonneg u)).2 (n + k + 1)
      obtain ⟨hg0, hg1⟩ := (hgap (u ^ 2)⁻¹ (by positivity)).2 k
      change 0 ≤ fd u (n + k + 1) at hd0
      change fd u (n + k + 1) ≤ pd / (1 + b * u ^ 2) at hd1
      change 0 ≤ fg u k at hg0
      change fg u k ≤ M at hg1
      have hd : fd u (n + k + 1) ≤ pd * (1 + u ^ 2)⁻¹ := by
        refine hd1.trans ?_
        rw [← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left hpd.le (by positivity)
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg u) hb1
      rw [heq k u (mem_Ioi.mp hu), Real.norm_of_nonneg (mul_nonneg hc (mul_nonneg hd0 hg0))]
      calc
        _ ≤ c * ((pd * (1 + u ^ 2)⁻¹) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd hg1 hg0 (by positivity)) hc
        _ = _ := by ring
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hd := (normalizedRemainder_limit_and_bound hb hdt d hdepth
        (u ^ 2) (sq_nonneg u)).1
      have hg := (hgap (u ^ 2)⁻¹ (by positivity)).1
      have hs : Tendsto (fun k : ℕ => n + k + 1) atTop atTop := by
        simpa only [add_assoc, add_comm n] using tendsto_add_atTop_nat (n + 1)
      have h := ((hd.comp hs).mul hg).const_mul c
      have ht := h.congr fun k => (heq k u (mem_Ioi.mp hu)).symm
      convert ht using 2
      change c * pd * G * ((1 + b * _)⁻¹ * (1 + v * _)⁻¹) =
        c * (pd / (1 + b * _) * (G / (1 + v * _)))
      ring
  have hmass (k : ℕ) : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), f k u) =
      weight k * higherRemainderMass m k n a (p k) / w k := by
    rw [higherRemainderMass]
    dsimp only [f]
    rw [integral_div, integral_const_mul]
    ring
  have hvalue : (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), g u) =
      c * pd * G / Real.sqrt b := by
    dsimp only [g, K]
    rw [integral_const_mul, mul_left_comm, criticalKernel_integral hb hcrit]
    ring
  have h := hDCT.const_mul (4 / Real.pi)
  rw [hvalue] at h
  exact h.congr hmass

private theorem moving_tail_binomial_limit (m N : ℕ) {a b v : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hcrit : b * v = 1) (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ r ∈ depthTail, 0 ≤ r ∧ r < b)
    (α β γ : ℝ) (q : Fin N → ℝ) (hq : ∀ j, (q j) ^ 2 < v) :
    let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
    let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
    let C := (a ^ m)⁻¹ * b ^ (N + 3) * pd * pg / Real.sqrt b
    Tendsto (fun k : ℕ => higherRemainderMass m k (N + 2) a (splitTripleGapVector v α β γ q k) /
      (binomialWeight d (N + 2 + k + 1) * ((k : ℝ) + 1) ^ 2)) atTop
      (𝓝 (C * ∫ x in triangle, simplexExp α β γ x)) := by
  let pg := reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1)
  let I := ∫ x in triangle, simplexExp α β γ x
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have h := critical_mass_from_gap_asymptotic m (N + 2) ha hb hcrit d hdepth hdt
    (splitTripleGapVector v α β γ q) (fun _ => 1) (I * pg) (envelope α β γ * pg) (fun s hs => by
      simpa only [one_mul, pg, I] using moving_tail_normalized_gap hv α β γ q hq s hs)
  let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
  have hc : (a ^ m)⁻¹ * b ^ (N + 2 + 1) * pd * (I * pg) / Real.sqrt b =
      ((a ^ m)⁻¹ * b ^ (N + 3) * pd * pg / Real.sqrt b) * I := by
    change (a ^ m)⁻¹ * b ^ (N + 3) * pd * (I * pg) / Real.sqrt b = _
    ring
  dsimp only at h
  rw [hc] at h
  simpa only [one_mul, pd, pg, I] using h

private theorem quadratic_binomial_ratio :
    Tendsto (fun k : ℕ => binomialWeight 2 k / ((k : ℝ) + 1) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_add 1).div_const 2
  rw [add_zero] at h'
  refine h'.congr fun k => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, binomialWeight, Nat.cast_choose_two]
  push_cast
  have hk : 0 < (k : ℝ) + 1 := by positivity
  field_simp
  ring

/-- Three rates move on the inverse cutoff scale at a critical tie. The normalized
mass sees the integral against the uniform probability measure on the triangle. -/
theorem threeGapSplitting_fixedTail_critical_limit (m N : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hcrit : b * v = 1) (d : ℕ) {depthTail : List ℝ}
    (hdepth : (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail))
    (hdt : ∀ r ∈ depthTail, r < b) (α β γ : ℝ) (q : Fin N → ℝ)
    (hq : ∀ j, (q j) ^ 2 < v) :
    let C := (a ^ m)⁻¹ * b ^ (N + 3) * reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct ((List.ofFn fun j => (q j) ^ 2).map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * 2)
    Tendsto (fun k : ℕ => higherRemainderMass m k (N + 2) a (splitTripleGapVector v α β γ q k) /
      (k : ℝ) ^ (d + 2)) atTop
      (𝓝 (C * (2 * ∫ x in triangle, simplexExp α β γ x))) := by
  have hb₀ : 0 ≤ b := depthRates_nonneg m ha b (hdepth.mem_iff.mpr (by simp [List.replicate_succ]))
  have hb : 0 < b := lt_of_le_of_ne hb₀ (fun h => by simp [← h] at hcrit)
  have hv : 0 < v := pos_of_mul_pos_right (hcrit ▸ zero_lt_one) hb.le
  have hdt' (r : ℝ) (hr : r ∈ depthTail) : 0 ≤ r ∧ r < b :=
    ⟨depthRates_nonneg m ha r (hdepth.mem_iff.mpr (List.mem_append_right _ hr)), hdt r hr⟩
  let qt := List.ofFn fun j => (q j) ^ 2
  have hqt (r : ℝ) (hr : r ∈ qt) : 0 ≤ r ∧ r < v := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨sq_nonneg _, hq j⟩
  let n := N + 2
  let p₀ := splitTripleGapVector v 0 0 0 q 0
  have hgap : (List.ofFn fun j => (p₀ j) ^ 2).Perm (List.replicate (2 + 1) v ++ qt) := by
    dsimp only [p₀]
    rw [splitTripleGapVector_rates hv.le]
    simp [rate, qt]
  have hfixed := finite_gap_series_critical_pairing m n ha p₀ hb hcrit d 2 hdepth hgap hdt' hqt
  let pd := reciprocalProduct (depthTail.map (· / b)) (-1)
  let pg := reciprocalProduct (qt.map (· / v)) (-1)
  let C₀ := (a ^ m)⁻¹ * b ^ (N + 3) * pd * pg / Real.sqrt b
  let C := (a ^ m)⁻¹ * b ^ (N + 3) * pd * pg / (Real.sqrt b * (d.factorial : ℝ) * 2)
  have hC : 0 < C := by
    simpa [n, C, pd, pg, Nat.factorial_succ] using hfixed.1
  have hC₀ : 0 < C₀ := by
    have heq : C₀ = C * ((d.factorial : ℝ) * 2) := by
      dsimp only [C₀, C]
      field_simp [(Real.sqrt_pos.mpr hb).ne', (Nat.cast_pos.mpr (Nat.factorial_pos d)).ne']
    rw [heq]
    exact mul_pos hC (by positivity)
  let W (k : ℕ) := binomialWeight d (n + k + 1) * ((k : ℝ) + 1) ^ 2
  let A₀ (k : ℕ) := higherRemainderMass m k n a p₀
  let A (k : ℕ) := higherRemainderMass m k n a (splitTripleGapVector v α β γ q k)
  let I := ∫ x in triangle, simplexExp α β γ x
  have h₀ : Tendsto (fun k : ℕ => A₀ k / W k) atTop (𝓝 (C₀ * (1 / 2))) := by
    have hB : Tendsto (fun k : ℕ => A₀ k / (binomialWeight d (n + k + 1) * binomialWeight 2 k))
        atTop (𝓝 C₀) := higherRemainderMass_binomial_limit m n ha p₀ hb hcrit d 2 hdepth hgap hdt' hqt
    refine (hB.mul quadratic_binomial_ratio).congr fun k => ?_
    have hk : 0 < binomialWeight 2 k := zero_lt_one.trans_le (binomialWeight_one_le 2 k)
    dsimp only [W]
    field_simp [hk.ne']
  have hm : Tendsto (fun k : ℕ => A k / W k) atTop (𝓝 (C₀ * I)) :=
    moving_tail_binomial_limit m N ha hb hcrit d hdepth hdt' α β γ q hq
  have hhalf : C₀ * (1 / 2 : ℝ) ≠ 0 := (mul_pos hC₀ (by norm_num)).ne'
  have hquot : Tendsto (fun k : ℕ => A k / A₀ k) atTop (𝓝 (2 * I)) := by
    have h := hm.div h₀ hhalf
    rw [show C₀ * I / (C₀ * (1 / 2)) = 2 * I by field_simp [hC₀.ne']] at h
    refine h.congr fun k => ?_
    have hw : 0 < W k := mul_pos (zero_lt_one.trans_le (binomialWeight_one_le _ _)) (by positivity)
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hw.ne' _ _
  have hp : Tendsto (fun k : ℕ => A₀ k / (k : ℝ) ^ (d + 2)) atTop (𝓝 C) := by
    simpa [A₀, C, n, pd, pg, Nat.factorial_succ] using hfixed.2.1
  have hnonzero : ∀ᶠ k : ℕ in atTop, A₀ k ≠ 0 := by
    have h : ∀ᶠ k : ℕ in atTop, A₀ k / W k ≠ 0 := h₀.eventually_ne hhalf
    exact h.mono fun k hk hzero => hk (by simp [hzero])
  have h := hp.mul hquot
  refine h.congr' ?_
  filter_upwards [hnonzero] with k hk
  field_simp [hk]
  <;> ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting
