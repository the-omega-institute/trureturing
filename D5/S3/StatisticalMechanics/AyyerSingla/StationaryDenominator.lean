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

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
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
  refine ⟨D, N, hpos, ?_, ?_⟩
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

end

end D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
