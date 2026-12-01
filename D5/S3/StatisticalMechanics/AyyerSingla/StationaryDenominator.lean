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

end

end D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
