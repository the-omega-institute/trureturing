/- GID: D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The common stationary denominator of the finite-ring addition and multiplication chain splits over the rationals. -/

/-
admission_basis: open-problem-resolution (#37482; Proved)
escape_witness: none
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator

open Finset Polynomial

noncomputable section

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- The transition probabilities for a uniform addend or a uniform multiplier. -/
def transition (α : ℝ) (y x : R) : ℝ :=
  α * ((univ.filter fun r : R => y + r = x).card : ℝ) / Fintype.card R +
    (1 - α) * ((univ.filter fun r : R => y * r = x).card : ℝ) / Fintype.card R

/-- A stationary probability vector for the addition and multiplication chain. -/
def Stationary (α : ℝ) (π : R → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∑ x, π x) = 1 ∧ ∀ x, π x = ∑ y, π y * transition α y x

private def principal (y : R) : Finset R := univ.image (y * ·)

private theorem mem_principal (x y : R) : x ∈ principal y ↔ ∃ r, y * r = x := by
  simp [principal]

private theorem self_mem (y : R) : y ∈ principal y :=
  (mem_principal y y).2 ⟨1, mul_one y⟩

private theorem principal_subset {x y : R} (h : x ∈ principal y) :
    principal x ⊆ principal y := by
  obtain ⟨r, rfl⟩ := (mem_principal x y).1 h
  intro z hz
  obtain ⟨s, rfl⟩ := (mem_principal z (y * r)).1 hz
  exact (mem_principal _ _).2 ⟨r * s, (mul_assoc y r s).symm⟩

private theorem mulFiber_eq (y x z t : R) (ht : y * t = z - x) :
    (univ.filter fun r : R => y * r = x).card =
      (univ.filter fun r : R => y * r = z).card := by
  refine card_bij (fun r _ => r + t) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [mul_add, hr, ht]
    abel
  · intro a _ b _ h
    exact add_right_cancel h
  · intro r hr
    refine ⟨r - t, ?_, sub_add_cancel r t⟩
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [mul_sub, hr, ht]
    abel

private theorem fiber_card_eq (y x : R) (hx : x ∈ principal y) :
    Fintype.card R = (principal y).card * (univ.filter fun r : R => y * r = x).card := by
  rw [← card_univ]
  calc
    (univ : Finset R).card =
        ∑ z ∈ principal y, (univ.filter fun r : R => y * r = z).card :=
      card_eq_sum_card_fiberwise (fun r _ => (mem_principal _ _).2 ⟨r, rfl⟩)
    _ = _ := by
      calc
        _ = ∑ _z ∈ principal y, (univ.filter fun r : R => y * r = x).card := by
          apply sum_congr rfl
          intro z hz
          obtain ⟨u, hu⟩ := (mem_principal x y).1 hx
          obtain ⟨v, hv⟩ := (mem_principal z y).1 hz
          exact mulFiber_eq y z x (u - v) (by rw [mul_sub, hu, hv])
        _ = _ := by simp

private theorem transition_eq (α : ℝ) (y x : R) :
    transition α y x =
      α / Fintype.card R + if x ∈ principal y then (1 - α) / (principal y).card else 0 := by
  have hadd : (univ.filter fun r : R => y + r = x) = {x - y} := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [eq_sub_iff_add_eq, add_comm r y]
  rw [transition, hadd, card_singleton, Nat.cast_one, mul_one]
  split_ifs with h
  · have hN : (Fintype.card R : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hP : ((principal y).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y, self_mem y⟩)
    have hc := congrArg (fun n : ℕ => (n : ℝ)) (fiber_card_eq y x h)
    push_cast at hc
    congr 1
    field_simp
    rw [hc]
    ring
  · have hf : (univ.filter fun r : R => y * r = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact h ((mem_principal _ _).2 ⟨r, (mem_filter.mp hr).2⟩)
    simp [hf]

private theorem stationarity_eq (α : ℝ) (π : R → ℝ) (h : Stationary α π) (x : R) :
    π x = α / Fintype.card R +
      (1 - α) * ∑ y ∈ univ.filter (fun y : R => x ∈ principal y), π y / (principal y).card := by
  classical
  rw [h.2.2 x]
  simp only [transition_eq, mul_add, sum_add_distrib, ← sum_mul, h.2.1, one_mul, sum_filter]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  split_ifs <;> ring

private theorem stationary_fiber (α : ℝ) (π : R → ℝ) (h : Stationary α π)
    {x y : R} (hxy : principal x = principal y) : π x = π y := by
  rw [stationarity_eq α π h x, stationarity_eq α π h y]
  have hs : univ.filter (fun z : R => x ∈ principal z) =
      univ.filter (fun z : R => y ∈ principal z) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> intro hz
    · exact principal_subset hz (hxy ▸ self_mem y)
    · exact principal_subset hz (hxy.symm ▸ self_mem x)
  rw [hs]


private def ideals (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    Finset (Finset R) :=
  univ.image principal

private def generators (I : Finset R) : Finset R :=
  univ.filter (fun y => principal y = I)

private theorem generators_subset (I : Finset R) : generators I ⊆ I := by
  intro y hy
  have hyI : principal y = I := (mem_filter.mp hy).2
  simpa only [← hyI] using self_mem y

private def diagonal (I : Finset R) : ℚ[X] :=
  C ((I.card : ℚ) - (generators I).card) + C ((generators I).card : ℚ) * X

private def evalReal (α : ℝ) : ℚ[X] →+* ℝ :=
  eval₂RingHom (Rat.castHom ℝ) α

private theorem eval_diagonal (α : ℝ) (I : Finset R) :
    evalReal α (diagonal I) =
      (I.card : ℝ) - (generators I).card + (generators I).card * α := by
  simp [evalReal, diagonal]

private theorem eval_diagonal_pos (α : ℝ) (hα : 0 < α) (I : Finset R)
    (hI : I ∈ ideals R) : 0 < evalReal α (diagonal I) := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hI
  have hg : 0 < (generators (principal x)).card :=
    card_pos.mpr ⟨x, by simp [generators]⟩
  have hle : (generators (principal x)).card ≤ (principal x).card :=
    card_le_card (generators_subset _)
  rw [eval_diagonal]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hle))
    (mul_pos (by exact_mod_cast hg) hα)

private theorem principal_recursion (α : ℝ) (π : R → ℝ) (hπ : Stationary α π) (x : R) :
    evalReal α (diagonal (principal x)) * π x =
      ((principal x).card : ℝ) *
        (α / Fintype.card R + (1 - α) *
          ∑ y ∈ univ.filter (fun y : R => principal x ⊂ principal y),
            π y / (principal y).card) := by
  let I := principal x
  have hn : ((I.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x, self_mem x⟩)
  have hpartition : univ.filter (fun y : R => x ∈ principal y) =
      generators I ∪ univ.filter (fun y : R => I ⊂ principal y) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, generators]
    constructor
    · intro hy
      by_cases he : principal y = I
      · exact Or.inl he
      · exact Or.inr (lt_of_le_of_ne (principal_subset hy) (Ne.symm he))
    · rintro (hy | hy)
      · rw [hy]
        exact self_mem x
      · exact hy.subset (self_mem x)
  have hd : Disjoint (generators I)
      (univ.filter (fun y : R => I ⊂ principal y)) := by
    apply disjoint_left.mpr
    intro y hy hy'
    exact (mem_filter.mp hy').2.ne ((mem_filter.mp hy).2.symm)
  have heq : ∑ y ∈ generators I, π y / ((principal y).card : ℝ) =
      (generators I).card * (π x / I.card) := by
    calc
      _ = ∑ _y ∈ generators I, π x / ((I.card : ℕ) : ℝ) := by
        apply sum_congr rfl
        intro y hy
        have hyI : principal y = I := (mem_filter.mp hy).2
        rw [stationary_fiber α π hπ hyI, hyI]
      _ = _ := by simp
  have hx := stationarity_eq α π hπ x
  rw [hpartition, sum_union hd, heq] at hx
  rw [eval_diagonal]
  change ((I.card : ℝ) - (generators I).card + (generators I).card * α) * π x = _
  have hh := congrArg (fun z : ℝ => (I.card : ℝ) * z) hx
  rw [mul_add, mul_left_comm (I.card : ℝ) (1 - α), mul_add,
    mul_left_comm (I.card : ℝ) ((generators I).card : ℝ),
    mul_div_cancel₀ (π x) hn] at hh
  linarith only [hh]

private def upper (I : Finset R) : Finset R :=
  univ.filter fun y => I ⊂ principal y

private theorem upper_rank {I : Finset R} {y : R} (hy : y ∈ upper I) :
    Fintype.card R - (principal y).card < Fintype.card R - I.card := by
  have hlt := card_lt_card (mem_filter.mp hy).2
  have hle := card_le_univ (principal y)
  omega

private def stationaryCandidate (α : ℝ) (I : Finset R) : ℝ :=
  ((I.card : ℝ) *
    (α / Fintype.card R + (1 - α) *
      ∑ y : upper I, stationaryCandidate α (principal (y : R)) / (principal (y : R)).card)) /
    evalReal α (diagonal I)
termination_by Fintype.card R - I.card
decreasing_by exact upper_rank y.property

private theorem candidate_nonneg (α : ℝ) (hα : 0 < α) (hα' : α ≤ 1)
    (I : Finset R) (hI : I ∈ ideals R) : 0 ≤ stationaryCandidate α I := by
  rw [stationaryCandidate]
  refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (div_nonneg hα.le (Nat.cast_nonneg _)) (mul_nonneg (sub_nonneg.mpr hα') ?_)))
    (eval_diagonal_pos α hα I hI).le
  exact sum_nonneg fun y _ => div_nonneg
    (candidate_nonneg α hα hα' (principal (y : R)) (mem_image.mpr ⟨y, mem_univ _, rfl⟩))
    (Nat.cast_nonneg _)
termination_by Fintype.card R - I.card
decreasing_by exact upper_rank y.property

private theorem candidate_affine (α : ℝ) (hα : 0 < α) (x : R) :
    stationaryCandidate α (principal x) =
      α / Fintype.card R + (1 - α) *
        ∑ y ∈ univ.filter (fun y : R => x ∈ principal y),
          stationaryCandidate α (principal y) / (principal y).card := by
  let I := principal x
  have hn : ((I.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x, self_mem x⟩)
  have hpartition : univ.filter (fun y : R => x ∈ principal y) =
      generators I ∪ upper I := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, generators, upper]
    constructor
    · intro hy
      by_cases he : principal y = I
      · exact Or.inl he
      · exact Or.inr (lt_of_le_of_ne (principal_subset hy) (Ne.symm he))
    · rintro (hy | hy)
      · rw [hy]
        exact self_mem x
      · exact hy.subset (self_mem x)
  have hd : Disjoint (generators I) (upper I) := by
    apply disjoint_left.mpr
    intro y hy hy'
    exact (mem_filter.mp hy').2.ne ((mem_filter.mp hy).2.symm)
  have heq : ∑ y ∈ generators I, stationaryCandidate α (principal y) / ((principal y).card : ℝ) =
      (generators I).card * (stationaryCandidate α I / I.card) := by
    calc
      _ = ∑ _y ∈ generators I, stationaryCandidate α I / (I.card : ℝ) := by
        apply sum_congr rfl
        intro y hy
        rw [(mem_filter.mp hy).2]
      _ = _ := by simp
  have hp := eval_diagonal_pos α hα I (mem_image.mpr ⟨x, mem_univ _, rfl⟩)
  have he := (eq_div_iff hp.ne').mp (stationaryCandidate.eq_1 α I)
  rw [eval_diagonal] at he
  have hs : (∑ y : upper I, stationaryCandidate α (principal (y : R)) / (principal (y : R)).card) =
      ∑ y ∈ upper I, stationaryCandidate α (principal y) / (principal y).card :=
    sum_coe_sort (upper I) (fun y : R => stationaryCandidate α (principal y) / (principal y).card)
  rw [hs] at he
  rw [hpartition, sum_union hd, heq]
  apply (mul_right_cancel₀ hn)
  rw [add_mul, mul_assoc, add_mul, mul_assoc ((generators I).card : ℝ),
    div_mul_cancel₀ _ hn]
  change stationaryCandidate α I * (I.card : ℝ) = _
  linarith only [he]

private theorem exists_stationary (α : ℝ) (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ π : R → ℝ, Stationary α π := by
  classical
  let π : R → ℝ := fun x => stationaryCandidate α (principal x)
  have ha (x : R) : π x = α / Fintype.card R + (1 - α) *
      ∑ y ∈ univ.filter (fun y : R => x ∈ principal y), π y / (principal y).card :=
    candidate_affine α hα x
  have hN : (Fintype.card R : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hswap : ∑ x : R, (∑ y ∈ univ.filter (fun y : R => x ∈ principal y),
      π y / ((principal y).card : ℝ)) = ∑ y, π y := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_filter]
    have hf : univ.filter (fun x : R => x ∈ principal y) = principal y := by simp
    rw [hf, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y, self_mem y⟩)
  have hs : (∑ x : R, π x) = α + (1 - α) * ∑ y, π y := by
    calc
      _ = ∑ x : R, (α / Fintype.card R + (1 - α) *
          ∑ y ∈ univ.filter (fun y : R => x ∈ principal y),
            π y / ((principal y).card : ℝ)) := sum_congr rfl fun x _ => ha x
      _ = _ := by rw [sum_add_distrib, sum_const, ← mul_sum, hswap, nsmul_eq_mul,
                      card_univ, ← mul_div_assoc, mul_div_cancel_left₀ _ hN]
  have hsum : (∑ x : R, π x) = 1 := by
    have he : α * ((∑ x : R, π x) - 1) = 0 := by linarith only [hs]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hα.ne')
  refine ⟨π, (fun x => candidate_nonneg α hα hα' _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩)),
    hsum, fun x => ?_⟩
  simp only [transition_eq, mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
  rw [ha x]
  congr 1
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro y _
  split_ifs <;> ring

private def denominatorProduct (A : Finset (Finset R)) : ℚ[X] :=
  ∏ I ∈ A, diagonal I

private theorem numerator_exists (A : Finset (Finset R)) (x : R)
    (hA : ∀ J ∈ ideals R, principal x ⊆ J → J ∈ A) :
    ∃ N : ℚ[X], ∀ (α : ℝ) (π : R → ℝ), Stationary α π →
      evalReal α (denominatorProduct A) * π x = evalReal α N := by
  classical
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    let I := principal x
    have hI : I ∈ A := hA I (mem_image.mpr ⟨x, mem_univ _, rfl⟩) subset_rfl
    let B := A.erase I
    let U : Finset R := univ.filter (fun y : R => I ⊂ principal y)
    have hN (y : U) : ∃ N : ℚ[X], ∀ (α : ℝ) (π : R → ℝ), Stationary α π →
        evalReal α (denominatorProduct B) * π y = evalReal α N := by
      have hy := (mem_filter.mp y.property).2
      apply ih B (erase_ssubset hI) y
      intro J hJ hsub
      refine mem_erase.mpr ⟨?_, hA J hJ (hy.subset.trans hsub)⟩
      rintro rfl
      exact hy.not_ge hsub
    choose N hN using hN
    refine ⟨C (I.card : ℚ) *
      (X * C ((Fintype.card R : ℚ)⁻¹) * denominatorProduct B +
        (1 - X) * ∑ y : U, N y * C (((principal (y : R)).card : ℚ)⁻¹)), ?_⟩
    intro α π hπ
    have hD : denominatorProduct A = denominatorProduct B * diagonal I :=
      (prod_erase_mul A diagonal hI).symm
    have hsum : (evalReal α (denominatorProduct B)) *
        (∑ y ∈ U, π y / ((principal y).card : ℝ)) =
        ∑ y : U, evalReal α (N y) * ((principal (y : R)).card : ℝ)⁻¹ := by
      rw [← sum_attach U, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [div_eq_mul_inv, ← mul_assoc, hN y α π hπ]
    rw [hD, map_mul, mul_assoc, principal_recursion α π hπ x]
    simp only [map_mul, map_add, map_sub, map_one, map_sum]
    have hC (c : ℚ) : evalReal α (C c) = (c : ℝ) := by simp [evalReal]
    have hX : evalReal α X = α := by simp [evalReal]
    simp only [hC, hX, Rat.cast_inv, Rat.cast_natCast]
    change evalReal α (denominatorProduct B) * ((I.card : ℝ) *
      (α / Fintype.card R + (1 - α) *
        ∑ y ∈ U, π y / ((principal y).card : ℝ))) = _
    change _ = (I.card : ℝ) * (α * (Fintype.card R : ℝ)⁻¹ *
      evalReal α (denominatorProduct B) + (1 - α) *
        ∑ y : U, evalReal α (N y) * ((principal (y : R)).card : ℝ)⁻¹)
    rw [← hsum]
    ring

private def embed (p : ℚ[X]) : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) p

/-- A common split polynomial represents every stationary probability at all positive
parameters. The reduced common denominator of the represented rational functions splits. -/
theorem result (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    ∃ (D : ℚ[X]) (N : R → ℚ[X]),
      (∀ α : ℝ, 0 < α → 0 < eval₂ (Rat.castHom ℝ) α D) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 → ∃! π : R → ℝ, Stationary α π) ∧
      (∀ (α : ℝ) (π : R → ℝ), 0 < α → α ≤ 1 → Stationary α π →
        ∀ x, π x = eval₂ (Rat.castHom ℝ) α (N x) / eval₂ (Rat.castHom ℝ) α D) ∧
      (univ.lcm fun x => (embed (N x) / embed D).denom).Splits := by
  classical
  have hN (x : R) := numerator_exists (ideals R) x (fun _ h _ => h)
  choose N hN using hN
  let D := denominatorProduct (ideals R)
  have hpos (α : ℝ) (hα : 0 < α) : 0 < evalReal α D := by
    change 0 < evalReal α (∏ I ∈ ideals R, diagonal I)
    rw [map_prod]
    exact prod_pos fun I hI => eval_diagonal_pos α hα I hI
  have hD : D ≠ 0 := by
    intro h
    simpa [h] using hpos 1 zero_lt_one
  refine ⟨D, N, hpos, ?_, ?_, ?_⟩
  · intro α hα hα'
    obtain ⟨π, hπ⟩ := exists_stationary (R := R) α hα hα'
    refine ⟨π, hπ, fun τ hτ => funext fun x => ?_⟩
    exact mul_left_cancel₀ (hpos α hα).ne'
      ((hN x α τ hτ).trans (hN x α π hπ).symm)
  · intro α π hα _ hπ x
    exact (eq_div_iff (hpos α hα).ne').mpr (by rw [mul_comm]; exact hN x α π hπ)
  · have hsplit : D.Splits := by
      apply Splits.prod
      intro I _
      let g : ℚ := (generators I).card
      let c : ℚ := (I.card : ℚ) - g
      change (C c + C g * X).Splits
      by_cases hg : g = 0
      · simp [hg]
      · have hf : C c + C g * X = C g * (X + C (c / g)) := by
          rw [mul_add, ← C_mul, mul_div_cancel₀ (c : ℚ) hg]
          ring
        rw [hf]
        exact (Splits.X_add_C _).C_mul _
    exact hsplit.of_dvd hD (lcm_dvd fun x _ => RatFunc.denom_div_dvd (N x) D)


private theorem stationary_observable (α : ℝ) (π : R → ℝ) (hπ : Stationary α π)
    (f : R → ℝ) :
    ∑ x, π x * f x =
      α * (∑ x, f x) / Fintype.card R +
        (1 - α) * (∑ y, π y * ∑ r, f (y * r)) / Fintype.card R := by
  classical
  have hp (y : R) : ∑ x, ((univ.filter (fun r : R => y * r = x)).card : ℝ) * f x =
      ∑ r, f (y * r) := by
    rw [← sum_fiberwise_of_maps_to (g := fun r : R => y * r)
      (s := univ) (t := univ) (fun _ _ => mem_univ _) (fun r => f (y * r))]
    apply sum_congr rfl
    intro x _
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro r hr
    rw [(mem_filter.mp hr).2]
  have hadd (y x : R) : (univ.filter fun r : R => y + r = x).card = 1 := by
    rw [show (univ.filter fun r : R => y + r = x) = {x - y} by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [eq_sub_iff_add_eq, add_comm r y]]
    simp
  calc
    _ = ∑ x, (∑ y, π y * transition α y x) * f x :=
      sum_congr rfl fun x _ => by rw [← hπ.2.2 x]
    _ = ∑ y, π y * ∑ x, transition α y x * f x := by
      simp only [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ = ∑ y, π y *
        (α * (∑ x, f x) / Fintype.card R +
          (1 - α) * (∑ r, f (y * r)) / Fintype.card R) := by
      apply sum_congr rfl
      intro y _
      congr 1
      simp only [transition, hadd, Nat.cast_one, mul_one, add_mul, sum_add_distrib,
        div_mul_eq_mul_div, mul_assoc, ← sum_div, ← mul_sum, hp]
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hπ.2.1, one_mul]
      congr 1
      simp only [div_eq_mul_inv, sum_mul, mul_sum]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro r _
      ring

private def momentEvent {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (S : Finset ι) (x : ∀ i, ZMod (p i)) : Prop :=
  ∀ i ∈ S, x i ≠ 0

private def momentIndicator {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ}
    (S : Finset ι) (x : ∀ i, ZMod (p i)) : ℝ :=
  if ∀ i ∈ S, x i ≠ 0 then 1 else 0

private def momentSize {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (S : Finset ι) : ℕ :=
  ∏ i, if i ∈ S then p i - 1 else p i

private theorem sum_momentIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, NeZero (p i)] (S : Finset ι) :
    ∑ x : (∀ i, ZMod (p i)), momentIndicator S x = (momentSize p S : ℝ) := by
  classical
  let t (i : ι) : Finset (ZMod (p i)) := if i ∈ S then univ.erase 0 else univ
  have hfilter : univ.filter (fun x : ∀ i, ZMod (p i) => ∀ i ∈ S, x i ≠ 0) =
      Fintype.piFinset t := by
    ext x
    rw [Fintype.mem_piFinset]
    rw [mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simpa [t, hi] using h i hi
      · simp [t, hi]
    · intro h i hi
      simpa [t, hi] using h i
  unfold momentIndicator
  rw [← sum_filter, sum_const, hfilter, Fintype.card_piFinset]
  simp only [nsmul_eq_mul, mul_one, momentSize, Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [t, hi, ZMod.card]

/-- Exact support moments in a product of prime fields. -/
theorem product_support_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)]
    (α : ℝ) (π : (∀ i, ZMod (p i)) → ℝ) (hπ : Stationary α π)
    (S : Finset ι) :
    let c : ℝ := (∏ i ∈ S, (p i - 1)) / ((∏ i ∈ S, p i) : ℕ)
    let μ := ∑ x : (∀ i, ZMod (p i)), π x * (if ∀ i ∈ S, x i ≠ 0 then 1 else 0)
    (1 - (1 - α) * c) * μ = α * c := by
  classical
  have hmul (x y : ∀ i, ZMod (p i)) :
      momentEvent S (x * y) ↔ momentEvent S x ∧ momentEvent S y := by
    simp only [momentEvent, Pi.mul_apply, mul_ne_zero_iff]
    constructor
    · intro h
      exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
    · rintro ⟨hx, hy⟩ i hi
      exact ⟨hx i hi, hy i hi⟩
  have hf (x y : ∀ i, ZMod (p i)) :
      momentIndicator S (x * y) = momentIndicator S x * momentIndicator S y := by
    unfold momentIndicator
    have hxy := hmul x y
    unfold momentEvent at hxy
    rw [if_congr hxy rfl rfl]
    split_ifs <;> simp_all
  have hratio : (momentSize p S : ℝ) / Fintype.card (∀ i, ZMod (p i)) =
      (∏ i ∈ S, (p i - 1)) / ((∏ i ∈ S, p i) : ℕ) := by
    simp only [momentSize, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [← prod_div_distrib]
    rw [← prod_div_distrib,
      ← show univ.filter (fun i => i ∈ S) = S by ext i; simp, prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, (show (p i : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne _))]
  have h := stationary_observable α π hπ (momentIndicator S)
  simp_rw [hf, ← mul_sum, sum_momentIndicator p S, ← mul_assoc, ← sum_mul] at h
  dsimp
  change (1 - (1 - α) * _) * (∑ x, π x * momentIndicator S x) = _
  rw [← hratio]
  have hh : (∑ x, π x * momentIndicator S x) =
      α * ((momentSize p S : ℝ) / Fintype.card (∀ i, ZMod (p i))) +
        (1 - α) * ((momentSize p S : ℝ) / Fintype.card (∀ i, ZMod (p i))) *
          (∑ x, π x * momentIndicator S x) := by
    calc
      _ = _ := h
      _ = _ := by ring
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact hh


private theorem transport_stationary {T : Type*} [CommRing T] [Fintype T] [DecidableEq T]
    (e : R ≃+* T) {α : ℝ} {π : R → ℝ} (hπ : Stationary α π) :
    Stationary α (π ∘ e.symm) := by
  have hcard := Fintype.card_congr e.toEquiv
  have hcounts (f : R → R) (g : T → T) (h : ∀ z, e (f z) = g (e z)) (x : R) :
      (univ.filter fun z => f z = x).card = (univ.filter fun z => g z = e x).card := by
    apply card_bij' (fun z _ => e z) (fun z _ => e.symm z)
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      rw [← h, hz]
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      apply e.injective
      simpa [h] using hz
    · intro z _
      exact e.symm_apply_apply z
    · intro z _
      exact e.apply_symm_apply z
  have htrans (y x : R) : transition α (e y) (e x) = transition α y x := by
    unfold transition
    rw [← hcard,
      ← hcounts (y + ·) (e y + ·) (map_add e y) x,
      ← hcounts (y * ·) (e y * ·) (map_mul e y) x]
  refine ⟨fun x => hπ.1 _, ?_, ?_⟩
  · simpa [Function.comp_def] using
      ((e.symm.toEquiv.sum_comp π).trans hπ.2.1)
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    have hs := e.toEquiv.sum_comp (fun y => (π ∘ e.symm) y * transition α y (e x))
    simp only [Function.comp_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      RingEquiv.symm_apply_apply, htrans] at hs ⊢
    exact (hπ.2.2 x).trans hs

/-- The Chinese remainder coordinates indexed by the prime factors of a squarefree modulus. -/
def squarefreeCRT {m : ℕ} (hm : Squarefree m) :
    ZMod m ≃+* (∀ p : m.primeFactors, ZMod (p : ℕ)) := by
  have hp (p : m.primeFactors) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  have hprod : (∏ p : m.primeFactors, (p : ℕ)) = m := by
    exact (prod_coe_sort m.primeFactors (fun p : ℕ => p)).trans
      (Nat.prod_primeFactors_of_squarefree hm)
  exact (ZMod.ringEquivCongr hprod.symm).trans
    (ZMod.prodEquivPi Subtype.val (fun p q hpq =>
      (Nat.coprime_primes (hp p) (hp q)).mpr (fun h => hpq (Subtype.ext h))))

/-- Exact support moments for the original chain on any squarefree modulus, including one. -/
theorem squarefree_support_moment {m : ℕ} (hm : Squarefree m)
    (α : ℝ) (π : ZMod m → ℝ) (hπ : letI : NeZero m := ⟨hm.ne_zero⟩; Stationary α π)
    (S : Finset m.primeFactors) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    let c : ℝ := (∏ p ∈ S, ((p : ℕ) - 1)) / ((∏ p ∈ S, (p : ℕ)) : ℕ)
    let μ := ∑ x : ZMod m, π x *
      (if ∀ p ∈ S, squarefreeCRT hm x p ≠ 0 then 1 else 0)
    (1 - (1 - α) * c) * μ = α * c := by
  let : NeZero m := ⟨hm.ne_zero⟩
  let (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let (p : m.primeFactors) : NeZero (p : ℕ) := ⟨(Fact.out : (p : ℕ).Prime).ne_zero⟩
  classical
  let e := squarefreeCRT hm
  have he := product_support_moment Subtype.val α (π ∘ e.symm)
    (transport_stationary e hπ) S
  dsimp at he ⊢
  have hs := e.toEquiv.sum_comp (fun x => (π ∘ e.symm) x *
    ((if ∀ p ∈ S, x p ≠ 0 then 1 else 0) : ℝ))
  simp only [Function.comp_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    RingEquiv.symm_apply_apply] at hs
  change _ * (∑ x : ZMod m, π x * (if ∀ p ∈ S, e x p ≠ 0 then 1 else 0)) = _
  rw [hs]
  exact he


private def primeProduct {m : ℕ} (S : Finset m.primeFactors) : ℕ :=
  ∏ p ∈ S, (p : ℕ)

private def predecessorProduct {m : ℕ} (S : Finset m.primeFactors) : ℕ :=
  ∏ p ∈ S, ((p : ℕ) - 1)

private theorem primeProduct_pos {m : ℕ} (S : Finset m.primeFactors) :
    0 < primeProduct S :=
  prod_pos fun p _ => (Nat.prime_of_mem_primeFactors p.property).pos

private theorem predecessorProduct_pos {m : ℕ} (S : Finset m.primeFactors) :
    0 < predecessorProduct S :=
  prod_pos fun p _ => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors p.property).one_lt

private theorem predecessorProduct_lt {m : ℕ} {S : Finset m.primeFactors} (hS : S.Nonempty) :
    predecessorProduct S < primeProduct S :=
  prod_lt_prod_of_nonempty₀
    (fun p _ => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors p.property).one_lt)
    (fun p _ => Nat.sub_lt (Nat.prime_of_mem_primeFactors p.property).pos Nat.zero_lt_one) hS

private def linear {m : ℕ} (S : Finset m.primeFactors) : ℤ[X] :=
  C ((primeProduct S : ℤ) - predecessorProduct S) + C (predecessorProduct S : ℤ) * X

private def root {m : ℕ} (S : Finset m.primeFactors) : ℚ :=
  1 - (primeProduct S : ℚ) / predecessorProduct S

private theorem root_injective (m : ℕ) : Function.Injective (root (m := m)) := by
  classical
  intro A B h
  have hrat : (primeProduct A : ℚ) / predecessorProduct A =
      (primeProduct B : ℚ) / predecessorProduct B := by simpa [root] using h
  have hmul : primeProduct A * predecessorProduct B =
      primeProduct B * predecessorProduct A := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast (predecessorProduct_pos A).ne')
      (by exact_mod_cast (predecessorProduct_pos B).ne')).mp hrat
  by_contra hne
  let L := A \ B
  let M := B \ A
  let C := A ∩ B
  have hA : L ∪ C = A := by ext i; simp [L, C]; tauto
  have hB : M ∪ C = B := by ext i; simp [M, C]; tauto
  have hLA : Disjoint L C := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
  have hMB : Disjoint M C := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).1
  have he : primeProduct L * predecessorProduct M =
      primeProduct M * predecessorProduct L := by
    have hA' : primeProduct A = primeProduct L * primeProduct C := by
      rw [← hA]; exact prod_union hLA
    have hB' : primeProduct B = primeProduct M * primeProduct C := by
      rw [← hB]; exact prod_union hMB
    have hA'' : predecessorProduct A = predecessorProduct L * predecessorProduct C := by
      rw [← hA]; exact prod_union hLA
    have hB'' : predecessorProduct B = predecessorProduct M * predecessorProduct C := by
      rw [← hB]; exact prod_union hMB
    rw [hA', hB', hA'', hB''] at hmul
    apply mul_right_cancel₀ (mul_ne_zero (primeProduct_pos C).ne'
      (predecessorProduct_pos C).ne')
    calc
      _ = (primeProduct L * primeProduct C) *
          (predecessorProduct M * predecessorProduct C) := by ac_rfl
      _ = (primeProduct M * primeProduct C) *
          (predecessorProduct L * predecessorProduct C) := hmul
      _ = _ := by ac_rfl
  have hn : (L ∪ M).Nonempty := by
    by_contra hn
    apply hne
    have hem := not_nonempty_iff_eq_empty.mp hn
    ext i
    constructor
    · intro hi
      by_contra hj
      have : i ∈ L ∪ M := mem_union_left _ (mem_sdiff.mpr ⟨hi, hj⟩)
      simp [hem] at this
    · intro hi
      by_contra hj
      have : i ∈ L ∪ M := mem_union_right _ (mem_sdiff.mpr ⟨hi, hj⟩)
      simp [hem] at this
  let q := (L ∪ M).max' hn
  have hq := (L ∪ M).max'_mem hn
  have hqprime := Nat.prime_of_mem_primeFactors q.property
  have hle (p : m.primeFactors) (hp : p ∈ L ∪ M) : (p : ℕ) ≤ q :=
    (L ∪ M).le_max' p hp
  have hnotPred (S : Finset m.primeFactors) (hS : S ⊆ L ∪ M) :
      ¬ (q : ℕ) ∣ predecessorProduct S := by
    intro hd
    obtain ⟨p, hp, hdiv⟩ := (hqprime.prime.dvd_finsetProd_iff _).mp hd
    have hp' := Nat.prime_of_mem_primeFactors p.property
    have hsmall : (p : ℕ) - 1 < (q : ℕ) := by
      have := hle p (hS hp)
      have := hp'.pos
      omega
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.sub_pos_of_lt hp'.one_lt) hdiv)
  have hnotPrime (S : Finset m.primeFactors) (hS : q ∉ S) :
      ¬ (q : ℕ) ∣ primeProduct S := by
    intro hd
    obtain ⟨p, hp, hdiv⟩ := (hqprime.prime.dvd_finsetProd_iff _).mp hd
    exact hS ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq hqprime
      (Nat.prime_of_mem_primeFactors p.property)).mp hdiv) : q = p).symm ▸ hp)
  rcases mem_union.mp hq with hqL | hqM
  · have hd : (q : ℕ) ∣ primeProduct M * predecessorProduct L := he ▸
      dvd_mul_of_dvd_left (dvd_prod_of_mem _ hqL) _
    exact (hqprime.dvd_mul.mp hd).elim
      (hnotPrime M (fun hqM => (mem_sdiff.mp hqL).2 (mem_sdiff.mp hqM).1))
      (hnotPred L subset_union_left)
  · have hd : (q : ℕ) ∣ primeProduct L * predecessorProduct M := he.symm ▸
      dvd_mul_of_dvd_left (dvd_prod_of_mem _ hqM) _
    exact (hqprime.dvd_mul.mp hd).elim
      (hnotPrime L (fun hqL => (mem_sdiff.mp hqM).2 (mem_sdiff.mp hqL).1))
      (hnotPred M subset_union_right)


/-- A polynomial with coefficients in the specified ring clears the stationary law if every
state has a numerator over the same ring throughout the parameter interval. -/
def Clears (R A : Type*) [CommRing R] [Fintype R] [DecidableEq R] [CommRing A]
    (f : A →+* ℝ) (D : A[X]) : Prop :=
  ∀ x : R, ∃ N : A[X], ∀ (α : ℝ) (π : R → ℝ), 0 < α → α ≤ 1 →
    Stationary α π → eval₂ f α D * π x = eval₂ f α N

private def evalInt (α : ℝ) : ℤ[X] →+* ℝ :=
  eval₂RingHom (Int.castRingHom ℝ) α

private def toRat : ℤ[X] →+* ℚ[X] :=
  mapRingHom (Int.castRingHom ℚ)

private theorem evalReal_toRat (α : ℝ) (D : ℤ[X]) :
    evalReal α (toRat D) = evalInt α D := by
  have h : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext n
    simp
  simp [evalReal, toRat, evalInt, eval₂_map, h]

private theorem eq_of_evalReal {P Q : ℚ[X]}
    (h : ∀ α : ℝ, 0 < α → α ≤ 1 → evalReal α P = evalReal α Q) : P = Q := by
  apply (Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (show (0 : ℝ) < 1 by exact zero_lt_one)).mono ?_
  intro α hα
  simpa [evalReal, eval_map] using h α hα.1 hα.2.le

private theorem eval_linear {m : ℕ} (S : Finset m.primeFactors) (α : ℝ) :
    evalInt α (linear S) =
      (primeProduct S : ℝ) - predecessorProduct S + predecessorProduct S * α := by
  simp [evalInt, linear]

private theorem eval_linear_root {m : ℕ} (S : Finset m.primeFactors) :
    (toRat (linear S)).eval (root S) = 0 := by
  have hu : (predecessorProduct S : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
  simp [toRat, linear, root]
  field_simp
  ring

private theorem squarefree_moment_linear {m : ℕ} [NeZero m] (hm : Squarefree m)
    (α : ℝ) (π : ZMod m → ℝ) (hπ : Stationary α π) (S : Finset m.primeFactors) :
    evalInt α (linear S) * (∑ x : ZMod m, π x *
      (if ∀ p ∈ S, squarefreeCRT hm x p ≠ 0 then 1 else 0)) =
        α * (predecessorProduct S : ℝ) := by
  have h := squarefree_support_moment hm α π hπ S
  dsimp at h
  change (1 - (1 - α) * ((predecessorProduct S : ℝ) / primeProduct S)) * _ =
    α * ((predecessorProduct S : ℝ) / primeProduct S) at h
  have hM : (primeProduct S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeProduct_pos S).ne'
  have hh := congrArg (fun r : ℝ => (primeProduct S : ℝ) * r) h
  field_simp at hh
  rw [eval_linear]
  convert hh using 1
  ring

private theorem root_isRoot_of_clears {m : ℕ} [NeZero m] (hm : Squarefree m)
    {D : ℚ[X]} (hD : Clears (ZMod m) ℚ (Rat.castHom ℝ) D)
    {S : Finset m.primeFactors} (hS : S.Nonempty) :
    D.IsRoot (root S) := by
  classical
  choose N hN using hD
  let U := univ.filter (fun x : ZMod m => ∀ p ∈ S, squarefreeCRT hm x p ≠ 0)
  have hpoly : toRat (linear S) * (∑ x ∈ U, N x) =
      D * (C (predecessorProduct S : ℚ) * X) := by
    apply eq_of_evalReal
    intro α hα hα'
    obtain ⟨π, hπ⟩ := exists_stationary (R := ZMod m) α hα hα'
    have hμ := squarefree_moment_linear hm α π hπ S
    have hμ' : evalInt α (linear S) * (∑ x ∈ U, π x) =
        α * (predecessorProduct S : ℝ) := by
      simpa [U, sum_filter, mul_ite] using hμ
    have hs : evalReal α (∑ x ∈ U, N x) =
        evalReal α D * ∑ x ∈ U, π x := by
      rw [map_sum, mul_sum]
      exact sum_congr rfl fun x _ => (hN x α π hα hα' hπ).symm
    rw [map_mul, map_mul, evalReal_toRat, hs, mul_left_comm, hμ']
    simp [evalReal, mul_comm α]
  have hh := congrArg (Polynomial.eval (root S)) hpoly
  simp only [eval_mul, eval_linear_root, zero_mul, eval_C, eval_X] at hh
  have hroot : root S ≠ 0 := by
    have hlt : (predecessorProduct S : ℚ) < (primeProduct S : ℚ) := by
      exact_mod_cast predecessorProduct_lt hS
    have hpos : (0 : ℚ) < predecessorProduct S := by exact_mod_cast predecessorProduct_pos S
    unfold root
    exact (sub_neg.mpr ((lt_div_iff₀ hpos).mpr (by simpa using hlt))).ne
  exact (mul_eq_zero.mp hh.symm).resolve_right
    (mul_ne_zero (Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne') hroot)


/-- The monic product of the linear factors indexed by all nonempty prime subsets. -/
def rationalDenominator (m : ℕ) : ℚ[X] :=
  ∏ S ∈ (univ : Finset m.primeFactors).powerset.erase ∅, (X - C (root S))

private theorem rationalDenominator_dvd {m : ℕ} [NeZero m] (hm : Squarefree m)
    (D : ℚ[X]) (hD : Clears (ZMod m) ℚ (Rat.castHom ℝ) D) :
    rationalDenominator m ∣ D := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact pairwise_coprime_X_sub_C (root_injective m) hab
  · intro S hS
    exact (dvd_iff_isRoot).mpr
      (root_isRoot_of_clears hm hD (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1))

private def support {m : ℕ} (hm : Squarefree m) (x : ZMod m) : Finset m.primeFactors :=
  univ.filter fun p => squarefreeCRT hm x p ≠ 0

private def supportClass {m : ℕ} [NeZero m] (hm : Squarefree m)
    (S : Finset m.primeFactors) : Finset (ZMod m) :=
  univ.filter fun x => support hm x = S

private theorem supportClass_card {m : ℕ} [NeZero m] (hm : Squarefree m)
    (S : Finset m.primeFactors) : (supportClass hm S).card = predecessorProduct S := by
  classical
  let (p : m.primeFactors) : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let e := squarefreeCRT hm
  let t (p : m.primeFactors) : Finset (ZMod (p : ℕ)) :=
    if p ∈ S then univ.erase 0 else {0}
  have he (x : ZMod m) : x ∈ supportClass hm S ↔ e x ∈ Fintype.piFinset t := by
    rw [Fintype.mem_piFinset, supportClass, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · intro h p
      have hp : p ∈ S ↔ e x p ≠ 0 := by simp [← h, support, e]
      by_cases hS : p ∈ S
      · simp [t, hS, hp.mp hS]
      · simp [t, hS, not_ne_iff.mp (mt hp.mpr hS)]
    · intro h
      ext p
      have hp := h p
      simp only [support, mem_filter, mem_univ, true_and]
      change e x p ≠ 0 ↔ _
      by_cases hS : p ∈ S
      · simpa [t, hS] using hp
      · simp [t, hS] at hp
        simp [hS, hp]
  calc
    _ = (Fintype.piFinset t).card := by
      refine card_bij' (fun x _ => e x) (fun x _ => e.symm x)
        (fun x hx => (he x).mp hx) (fun x hx => (he (e.symm x)).mpr (by simpa using hx))
        (fun x _ => e.symm_apply_apply x) (fun x _ => e.apply_symm_apply x)
    _ = _ := by
      rw [Fintype.card_piFinset, predecessorProduct,
        ← show univ.filter (fun p => p ∈ S) = S by ext p; simp, prod_filter]
      apply prod_congr rfl
      intro p _
      by_cases hp : p ∈ S <;> simp [hp, t, ZMod.card]

private theorem principal_eq_of_support {m : ℕ} [NeZero m] (hm : Squarefree m)
    {x y : ZMod m} (h : support hm x = support hm y) : principal x = principal y := by
  classical
  let (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let e := squarefreeCRT hm
  have hs (a b : ZMod m) (hab : support hm a = support hm b) : a ∈ principal b := by
    refine (mem_principal a b).mpr ⟨e.symm (fun p => e a p / e b p), e.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply]
    funext p
    change e b p * (e a p / e b p) = e a p
    by_cases hb : e b p = 0
    · have ha : e a p = 0 := by
        by_contra ha
        have hp : p ∈ support hm a := by simpa [e, support] using ha
        rw [hab] at hp
        exact (mem_filter.mp hp).2 hb
      simp [ha, hb]
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb]
  exact Subset.antisymm (principal_subset (hs x y h)) (principal_subset (hs y x h.symm))

private theorem sum_supportClass {m : ℕ} [NeZero m] (hm : Squarefree m)
    (α : ℝ) (π : ZMod m → ℝ) (hπ : Stationary α π) (x : ZMod m) :
    ∑ y ∈ supportClass hm (support hm x), π y =
      (predecessorProduct (support hm x) : ℝ) * π x := by
  calc
    _ = ∑ _y ∈ supportClass hm (support hm x), π x := by
      apply sum_congr rfl
      intro y hy
      exact stationary_fiber α π hπ (principal_eq_of_support hm (mem_filter.mp hy).2)
    _ = _ := by simp [supportClass_card]

private theorem sum_moment_classes {m : ℕ} [NeZero m] (hm : Squarefree m)
    (π : ZMod m → ℝ) (S : Finset m.primeFactors) :
    ∑ x : ZMod m, π x * (if ∀ p ∈ S, squarefreeCRT hm x p ≠ 0 then 1 else 0) =
      ∑ T ∈ univ.filter (fun T : Finset m.primeFactors => S ⊆ T),
        ∑ x ∈ supportClass hm T, π x := by
  classical
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  symm
  rw [show (univ.filter (fun x : ZMod m => ∀ p ∈ S, squarefreeCRT hm x p ≠ 0)) =
      univ.filter (fun x : ZMod m => S ⊆ support hm x) by
    ext x
    simp [support, Finset.subset_iff]]
  rw [← sum_fiberwise_of_maps_to (g := support hm)
    (t := univ.filter (fun T : Finset m.primeFactors => S ⊆ T))
    (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) π]
  apply sum_congr rfl
  intro T hT
  unfold supportClass
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ (mem_filter.mp hT).2, h⟩, And.right⟩


private theorem content_linear {m : ℕ} (S : Finset m.primeFactors) :
    (linear S).content = (Nat.gcd (primeProduct S) (predecessorProduct S) : ℤ) := by
  have hle : predecessorProduct S ≤ primeProduct S :=
    prod_le_prod fun p _ => Nat.sub_le (p : ℕ) 1
  have hdeg : (linear S).natDegree < 2 := by
    unfold linear
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt (by rw [natDegree_C]; decide)
    exact lt_of_le_of_lt natDegree_mul_le (by simp)
  have hr : range 2 = {0, 1} := by decide
  rw [content_eq_gcd_range_of_lt _ _ hdeg, hr, gcd_insert, gcd_singleton]
  have h0 : (linear S).coeff 0 = (primeProduct S : ℤ) - predecessorProduct S := by
    simp [linear, coeff_add]
  have h1 : (linear S).coeff 1 = (predecessorProduct S : ℤ) := by
    simp [linear, coeff_add]
  rw [h0, h1, show normalize (predecessorProduct S : ℤ) = _ from
    Int.normalize_of_nonneg (Int.natCast_nonneg _), ← Int.coe_gcd, ← Int.natCast_sub hle,
    Int.gcd_natCast_natCast,
    Nat.gcd_sub_self_left hle]

private def nonemptySubsets (m : ℕ) : Finset (Finset m.primeFactors) :=
  (univ : Finset m.primeFactors).powerset.erase ∅

private def topContent (m : ℕ) : ℤ :=
  (linear (univ : Finset m.primeFactors)).content

private def primitiveProduct (m : ℕ) : ℤ[X] :=
  ∏ S ∈ nonemptySubsets m, (linear S).primPart

/-- The positive-leading integral clearer, with one full-set content multiplier. -/
def integralDenominator (m : ℕ) : ℤ[X] :=
  C (topContent m) * primitiveProduct m

private theorem linear_dvd_integralDenominator {m : ℕ} {S : Finset m.primeFactors}
    (hS : S.Nonempty) : linear S ∣ integralDenominator m := by
  have hcontent : (linear S).content ∣ topContent m := by
    rw [topContent, content_linear, content_linear]
    exact_mod_cast Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (prod_dvd_prod_of_subset _ _ _ (subset_univ S)))
      ((Nat.gcd_dvd_right _ _).trans (prod_dvd_prod_of_subset _ _ _ (subset_univ S)))
  have hprim : (linear S).primPart ∣ primitiveProduct m :=
    dvd_prod_of_mem _ (mem_erase.mpr ⟨hS.ne_empty, mem_powerset.mpr (subset_univ _)⟩)
  rw [eq_C_content_mul_primPart (linear S), integralDenominator]
  exact mul_dvd_mul (_root_.map_dvd C hcontent) hprim

private theorem eval_linear_pos {m : ℕ} (S : Finset m.primeFactors)
    (α : ℝ) (hα : 0 < α) : 0 < evalInt α (linear S) := by
  have hle : predecessorProduct S ≤ primeProduct S := by
    by_cases hS : S.Nonempty
    · exact (predecessorProduct_lt hS).le
    · have e := not_nonempty_iff_eq_empty.mp hS
      simp [e, primeProduct, predecessorProduct]
  rw [eval_linear]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hle))
    (mul_pos (by exact_mod_cast predecessorProduct_pos S) hα)

private theorem integral_clears {m : ℕ} [NeZero m] (hm : Squarefree m) :
    Clears (ZMod m) ℤ (Int.castRingHom ℝ) (integralDenominator m) := by
  classical
  intro x
  let T := support hm x
  let D := integralDenominator m
  let denom := (predecessorProduct T : ℝ)
  have hdenom : denom ≠ 0 := Nat.cast_ne_zero.mpr (predecessorProduct_pos T).ne'
  let Good (F : (ZMod m → ℝ) → ℝ) :=
    ∃ N : ℤ[X], ∀ (α : ℝ) (π : ZMod m → ℝ), 0 < α → α ≤ 1 →
      Stationary α π → evalInt α D * (F π / denom) = evalInt α N
  have hcum (S : Finset m.primeFactors) (hTS : T ⊆ S) : Good (fun π =>
      ∑ U ∈ univ.filter (fun U : Finset m.primeFactors => S ⊆ U),
        ∑ y ∈ supportClass hm U, π y) := by
    by_cases hS : S.Nonempty
    · obtain ⟨E, hE⟩ := linear_dvd_integralDenominator hS
      obtain ⟨k, hk⟩ : predecessorProduct T ∣ predecessorProduct S :=
        prod_dvd_prod_of_subset _ _ _ hTS
      refine ⟨E * (C (k : ℤ) * X), fun α π _ _ hπ => ?_⟩
      have hmoment := squarefree_moment_linear hm α π hπ S
      rw [sum_moment_classes hm π S] at hmoment
      rw [show D = linear S * E from hE, map_mul, map_mul, map_mul]
      rw [← mul_div_assoc, mul_right_comm, hmoment, hk, Nat.cast_mul]
      have hC : evalInt α (C (k : ℤ)) = (k : ℝ) := by simp [evalInt]
      have hX : evalInt α X = α := by simp [evalInt]
      rw [hC, hX]
      change _ / (predecessorProduct T : ℝ) = _
      field_simp [show (predecessorProduct T : ℝ) ≠ 0 from hdenom]
    · have hS' := not_nonempty_iff_eq_empty.mp hS
      have hT' : T = ∅ := by simpa [hS'] using hTS
      refine ⟨D, fun α π _ _ hπ => ?_⟩
      dsimp only
      rw [← sum_moment_classes hm π S]
      simp [hS', denom, hT', predecessorProduct, hπ.2.1]
  have hexact (S : Finset m.primeFactors) (hTS : T ⊆ S) :
      Good (fun π => ∑ y ∈ supportClass hm S, π y) := by
    induction S using (measure (fun V : Finset m.primeFactors =>
      Fintype.card m.primeFactors - V.card)).wf.induction with
    | h S ih =>
      obtain ⟨N, hN⟩ := hcum S hTS
      let U := univ.filter (fun U : Finset m.primeFactors => S ⊂ U)
      have hq (U' : U) : Good (fun π => ∑ y ∈ supportClass hm U'.val, π y) :=
        ih U'.val (by
          have hlt := card_lt_card (mem_filter.mp U'.property).2
          have hle := card_le_univ U'.val
          change Fintype.card m.primeFactors - U'.val.card < Fintype.card m.primeFactors - S.card
          omega) (hTS.trans (mem_filter.mp U'.property).2.subset)
      choose Q hQ using hq
      refine ⟨N - ∑ U' : U, Q U', fun α π hα hα' hπ => ?_⟩
      have hf : univ.filter (fun U' : Finset m.primeFactors => S ⊆ U') = insert S U := by
        ext V
        simp only [mem_filter, mem_univ, true_and, mem_insert, U]
        exact ⟨fun h => if he : S = V then Or.inl he.symm else Or.inr (lt_of_le_of_ne h he),
          fun h => h.elim (fun he => he ▸ subset_rfl) (fun hv => hv.subset)⟩
      have hnot : S ∉ U := by simp [U]
      have h := hN α π hα hα' hπ
      dsimp only at h ⊢
      rw [hf, sum_insert hnot, add_div, mul_add] at h
      have hsum : evalInt α D * ((∑ V ∈ U, ∑ y ∈ supportClass hm V, π y) / denom) =
          evalInt α (∑ V : U, Q V) := by
        rw [sum_div, mul_sum, map_sum,
          ← sum_coe_sort U (fun V => evalInt α D * ((∑ y ∈ supportClass hm V, π y) / denom))]
        exact sum_congr rfl fun V _ => hQ V α π hα hα' hπ
      rw [map_sub, ← hsum, ← h, add_sub_cancel_right]
  obtain ⟨N, hN⟩ := hexact T subset_rfl
  refine ⟨N, fun α π hα hα' hπ => ?_⟩
  have h := hN α π hα hα' hπ
  dsimp only at h
  rw [sum_supportClass hm α π hπ x] at h
  change _ * (denom * π x / denom) = _ at h
  rw [mul_div_cancel_left₀ _ hdenom] at h
  exact h


private theorem content_linear_pos {m : ℕ} (S : Finset m.primeFactors) :
    0 < (linear S).content := by
  rw [content_linear]
  exact_mod_cast Nat.gcd_pos_of_pos_left _ (primeProduct_pos S)

private theorem eq_of_evalInt {P Q : ℤ[X]}
    (h : ∀ α : ℝ, 0 < α → α ≤ 1 → evalInt α P = evalInt α Q) : P = Q := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply eq_of_evalReal
  intro α hα hα'
  change evalReal α (toRat P) = evalReal α (toRat Q)
  rw [evalReal_toRat, evalReal_toRat]
  exact h α hα hα'

private theorem content_dvd_of_clears {m : ℕ} [NeZero m] (hm : Squarefree m)
    (D : ℤ[X]) (hD : Clears (ZMod m) ℤ (Int.castRingHom ℝ) D) :
    topContent m ∣ D.content := by
  obtain ⟨N, hN⟩ := hD 1
  let S : Finset m.primeFactors := univ
  have hsupport : support hm (1 : ZMod m) = S := by
    let (p : m.primeFactors) : Fact (p : ℕ).Prime :=
      ⟨Nat.prime_of_mem_primeFactors p.property⟩
    ext p
    simp [support, S]
  have hpoly : linear S * N = D * X := by
    apply eq_of_evalInt
    intro α hα hα'
    obtain ⟨π, hπ⟩ := exists_stationary (R := ZMod m) α hα hα'
    have hμ := squarefree_moment_linear hm α π hπ S
    rw [sum_moment_classes hm π S] at hμ
    have hU : univ.filter (fun U : Finset m.primeFactors => S ⊆ U) = {S} := by
      ext U
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      change univ ⊆ U ↔ U = univ
      exact ⟨fun h => Subset.antisymm (subset_univ U) h, fun h => h ▸ subset_rfl⟩
    rw [hU, sum_singleton] at hμ
    have hclass := sum_supportClass hm α π hπ (1 : ZMod m)
    rw [hsupport] at hclass
    rw [hclass, mul_left_comm] at hμ
    have hpre : (predecessorProduct S : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
    have hstate : evalInt α (linear S) * π 1 = α := mul_left_cancel₀ hpre (hμ.trans (mul_comm _ _))
    have hN' : evalInt α D * π 1 = evalInt α N := hN α π hα hα' hπ
    rw [map_mul, map_mul, ← hN', mul_left_comm, hstate]
    simp [evalInt]
  have h := congrArg Polynomial.content hpoly
  rw [content_mul, content_mul, content_X, mul_one] at h
  exact h ▸ dvd_mul_right _ _

private theorem primitive_image (m : ℕ) :
    ∃ c : ℚ, 0 < c ∧ toRat (primitiveProduct m) = C c * rationalDenominator m := by
  classical
  let b (S : Finset m.primeFactors) : ℚ := (predecessorProduct S : ℚ) / (linear S).content
  have hb (S : Finset m.primeFactors) : 0 < b S :=
    div_pos (by exact_mod_cast predecessorProduct_pos S)
      (by exact_mod_cast content_linear_pos S)
  have hl (S : Finset m.primeFactors) :
      toRat (linear S) = C (predecessorProduct S : ℚ) * (X - C (root S)) := by
    have hu : (predecessorProduct S : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
    have he : (predecessorProduct S : ℚ) * root S =
        (predecessorProduct S : ℚ) - primeProduct S := by
      unfold root
      field_simp
    have hC (z : ℤ) : toRat (C z) = C (z : ℚ) := by simp [toRat]
    have hX : toRat X = X := by simp [toRat]
    rw [linear, map_add, map_mul, hC, hC, hX, mul_sub, ← C_mul, he]
    push_cast
    simp only [map_sub]
    ring
  have hp (S : Finset m.primeFactors) :
      toRat (linear S).primPart = C (b S) * (X - C (root S)) := by
    let g : ℚ := (linear S).content
    have hg : g ≠ 0 := by
      dsimp [g]
      exact_mod_cast (content_linear_pos S).ne'
    have hC : toRat (C (linear S).content) = C g := by simp [toRat, g]
    have he := congrArg toRat (eq_C_content_mul_primPart (linear S))
    rw [map_mul, hC, hl] at he
    apply mul_left_cancel₀ (C_ne_zero.mpr hg)
    rw [← he, ← mul_assoc, ← C_mul]
    simp [b, g, hg, mul_comm g]
  refine ⟨∏ S ∈ nonemptySubsets m, b S, prod_pos fun S _ => hb S, ?_⟩
  rw [primitiveProduct, map_prod, rationalDenominator]
  simp_rw [hp, prod_mul_distrib, ← map_prod]
  rfl

private theorem integral_image (m : ℕ) :
    ∃ c : ℚ, 0 < c ∧ toRat (integralDenominator m) = C c * rationalDenominator m := by
  obtain ⟨b, hb, he⟩ := primitive_image m
  have hg : (0 : ℚ) < topContent m := by exact_mod_cast content_linear_pos (univ : Finset m.primeFactors)
  refine ⟨(topContent m : ℚ) * b, mul_pos hg hb, ?_⟩
  have hC : toRat (C (topContent m)) = C (topContent m : ℚ) := by simp [toRat]
  rw [integralDenominator, map_mul, hC, he, ← mul_assoc, ← C_mul]

private theorem rational_clears {m : ℕ} [NeZero m] (hm : Squarefree m) :
    Clears (ZMod m) ℚ (Rat.castHom ℝ) (rationalDenominator m) := by
  obtain ⟨c, hc, he⟩ := integral_image m
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  intro x
  obtain ⟨N, hN⟩ := integral_clears hm x
  refine ⟨C c⁻¹ * toRat N, fun α π hα hα' hπ => ?_⟩
  have h := hN α π hα hα' hπ
  change evalReal α (rationalDenominator m) * π x = evalReal α (C c⁻¹ * toRat N)
  have h' := congrArg (evalReal α) he
  rw [evalReal_toRat, map_mul] at h'
  have hC (z : ℚ) : evalReal α (C z) = (z : ℝ) := by simp [evalReal]
  rw [hC] at h'
  change evalInt α (integralDenominator m) * π x = evalInt α N at h
  rw [h', mul_assoc] at h
  rw [map_mul, hC, Rat.cast_inv, evalReal_toRat, ← h, inv_mul_cancel_left₀ hc']

private theorem primitiveProduct_primitive (m : ℕ) : (primitiveProduct m).IsPrimitive := by
  unfold primitiveProduct
  apply isPrimitive_iff_content_eq_one.mpr
  induction nonemptySubsets m using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, content_mul, content_primPart, ih, mul_one]

private theorem integralDenominator_dvd {m : ℕ} [NeZero m] (hm : Squarefree m)
    (D : ℤ[X]) (hD : Clears (ZMod m) ℤ (Int.castRingHom ℝ) D) :
    integralDenominator m ∣ D := by
  have hcd := content_dvd_of_clears hm D hD
  obtain ⟨Q, hQ⟩ := dvd_content_iff_C_dvd.mp hcd
  have hrat : Clears (ZMod m) ℚ (Rat.castHom ℝ) (toRat D) := by
    intro x
    obtain ⟨N, hN⟩ := hD x
    refine ⟨toRat N, fun α π hα hα' hπ => ?_⟩
    change evalReal α (toRat D) * π x = evalReal α (toRat N)
    rw [evalReal_toRat, evalReal_toRat]
    exact hN α π hα hα' hπ
  have hd := rationalDenominator_dvd hm _ hrat
  obtain ⟨c, hc, he⟩ := primitive_image m
  have hC : toRat (C (topContent m)) = C (topContent m : ℚ) := by simp [toRat]
  have hg : (topContent m : ℚ) ≠ 0 := by
    change ((linear (univ : Finset m.primeFactors)).content : ℚ) ≠ 0
    exact_mod_cast (content_linear_pos (univ : Finset m.primeFactors)).ne'
  rw [hQ, map_mul, hC, dvd_C_mul hg] at hd
  have hp : toRat (primitiveProduct m) ∣ toRat Q := by
    rw [he, C_mul_dvd]
    · exact hd
    · exact hc.ne'
  have hq : primitiveProduct m ∣ Q :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (primitiveProduct_primitive m)).mpr hp
  rw [integralDenominator, hQ]
  exact mul_dvd_mul_left _ hq


private theorem integralDenominator_leadingCoeff_pos (m : ℕ) :
    0 < (integralDenominator m).leadingCoeff := by
  unfold integralDenominator primitiveProduct
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_prod]
  refine mul_pos (content_linear_pos _) (prod_pos fun S _ => ?_)
  have hu : (predecessorProduct S : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (predecessorProduct_pos S).ne'
  have hlead : (linear S).leadingCoeff = (predecessorProduct S : ℤ) := by
    unfold linear
    rw [leadingCoeff_add_of_degree_lt (degree_C_lt_degree_C_mul_X hu),
      leadingCoeff_C_mul_X]
  have h := congrArg leadingCoeff (eq_C_content_mul_primPart (linear S))
  rw [hlead, leadingCoeff_mul, leadingCoeff_C] at h
  exact pos_of_mul_pos_right (h ▸ (by exact_mod_cast predecessorProduct_pos S))
    (content_linear_pos S).le

/-- For every positive squarefree modulus the displayed monic rational polynomial and
positive-leading integral polynomial clear the chain and divide every corresponding clearer. -/
theorem squarefree_denominators {m : ℕ} (hm : Squarefree m) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    (rationalDenominator m).Monic ∧
      Clears (ZMod m) ℚ (Rat.castHom ℝ) (rationalDenominator m) ∧
      (∀ D : ℚ[X], Clears (ZMod m) ℚ (Rat.castHom ℝ) D → rationalDenominator m ∣ D) ∧
      0 < (integralDenominator m).leadingCoeff ∧
      Clears (ZMod m) ℤ (Int.castRingHom ℝ) (integralDenominator m) ∧
      (∀ D : ℤ[X], Clears (ZMod m) ℤ (Int.castRingHom ℝ) D → integralDenominator m ∣ D) := by
  let : NeZero m := ⟨hm.ne_zero⟩
  exact ⟨monic_prod_X_sub_C _ _, rational_clears hm, rationalDenominator_dvd hm,
    integralDenominator_leadingCoeff_pos m, integral_clears hm, integralDenominator_dvd hm⟩

end

end D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
