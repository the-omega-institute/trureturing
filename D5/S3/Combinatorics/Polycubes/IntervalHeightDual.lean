/- GID: D5/S3/Combinatorics/Polycubes/IntervalHeightDual
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/IntervalHeightDual
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular]
   utility: none
   digest: Integral row-multiset certificates for height programs with interval columns. -/

import D5.S3.Combinatorics.Polycubes.IntervalRowFiber
import D5.S3.Geometry.ProbabilityTransport.CostCoupling
import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore

/-! Attained primal and integral dual optima for interval-column height programs. -/

set_option autoImplicit false

open Matrix Finset
open D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open scoped BigOperators

namespace D5.S3.Combinatorics.Polycubes.IntervalHeightDual

section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]

private def upperSlack : Matrix (Option G) G ℤ :=
  Matrix.of fun i j => if i = some j then 1 else 0

private def lowerSlack : Matrix (Option G) G ℤ :=
  Matrix.of fun i j => if i = some j then -1 else 0

private def dualMatrix (A : Matrix (Option G) I ℤ) :
    Matrix (Option G) ((I ⊕ G) ⊕ G) ℤ :=
  (A.fromCols upperSlack).fromCols lowerSlack

omit [Fintype I] [Fintype G] in
private theorem dualMatrix_tu (A : Matrix (Option G) I ℤ)
    (hA : A.IsTotallyUnimodular) : (dualMatrix A).IsTotallyUnimodular := by
  have pos : (A.fromCols (upperSlack (G := G))).IsTotallyUnimodular := by
    apply ((Matrix.transpose_isTotallyUnimodular_iff _).mp ?_)
    rw [Matrix.transpose_fromCols]
    apply hA.transpose.fromRows_unitlike
    intro _ g
    refine ⟨some g, 1, ?_⟩
    ext i
    simp [upperSlack, Pi.single_apply]
  apply ((Matrix.transpose_isTotallyUnimodular_iff _).mp ?_)
  unfold dualMatrix
  rw [Matrix.transpose_fromCols]
  apply pos.transpose.fromRows_unitlike
  intro _ g
  refine ⟨some g, -1, ?_⟩
  ext i
  simp [lowerSlack, Pi.single_apply]

private theorem evaluate {R : Type*} [CommRing R] (A : Matrix (Option G) I ℤ)
    (u : (I ⊕ G) ⊕ G → R) (g : G) :
    (dualMatrix A).map (Int.castRingHom R) (some g) ⬝ᵥ u =
      (∑ i, (A (some g) i : R) * u (.inl (.inl i))) + u (.inl (.inr g)) - u (.inr g) := by
  simp [dualMatrix, upperSlack, lowerSlack, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

private theorem evaluate_mass {R : Type*} [CommRing R] (A : Matrix (Option G) I ℤ)
    (hA : ∀ i, A none i = 1) (u : (I ⊕ G) ⊕ G → R) :
    (dualMatrix A).map (Int.castRingHom R) none ⬝ᵥ u = ∑ i, u (.inl (.inl i)) := by
  simp [dualMatrix, upperSlack, lowerSlack, dotProduct, Fintype.sum_sum_type, hA]

omit [DecidableEq G] in
private theorem integral_interval_dual (A : Matrix (Option G) I ℤ)
    (tu : A.IsTotallyUnimodular) (massRow : ∀ i, A none i = 1)
    (bit : ∀ g i, A (some g) i = 0 ∨ A (some g) i = 1)
    (d : I → ℝ) (c : G → ℝ) (pos : ∀ g, 0 ≤ c g)
    (q : ℕ) (v : G → ℤ) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = q) :
    ∃ z : I → ℤ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i = q) ∧
      (∑ i, d i * (z i : ℝ)) +
          (∑ g, c g * max 0 ((v g : ℝ) - ∑ i, (A (some g) i : ℝ) * (z i : ℝ))) ≤
        (∑ i, d i * a i) +
          (∑ g, c g * max 0 ((v g : ℝ) - ∑ i, (A (some g) i : ℝ) * a i)) := by
  classical
  let b : Option G → ℤ := fun i => i.elim q v
  let capacity : (I ⊕ G) ⊕ G → ℤ :=
    Sum.elim (Sum.elim (fun _ => q) (fun g => max 0 (v g))) (fun g => q + max 0 (-v g))
  let coverage (g : G) : ℝ := ∑ i, (A (some g) i : ℝ) * a i
  let x : (I ⊕ G) ⊕ G → ℝ :=
    Sum.elim (Sum.elim a (fun g => max 0 ((v g : ℝ) - coverage g)))
      (fun g => max 0 (coverage g - (v g : ℝ)))
  have cov (g : G) : 0 ≤ coverage g ∧ coverage g ≤ q := by
    constructor
    · apply sum_nonneg
      intro i _
      rcases bit g i with h | h <;> simp [h, ha i]
    · rw [← mass]
      apply sum_le_sum
      intro i _
      rcases bit g i with h | h <;> simp [h, ha i]
  have feasible : x ∈ boxFiber (dualMatrix A) b capacity := by
    constructor
    · funext i
      change (dualMatrix A).map (Int.castRingHom ℝ) i ⬝ᵥ x = (b i : ℝ)
      cases i with
      | none =>
        rw [evaluate_mass A massRow]
        exact mass
      | some g =>
        rw [evaluate A x]
        change coverage g + max 0 ((v g : ℝ) - coverage g) -
          max 0 (coverage g - (v g : ℝ)) = (v g : ℝ)
        rcases le_total (coverage g) (v g : ℝ) with h | h
        · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
          ring
        · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
          ring
    · rintro ((i | g) | g)
      · refine ⟨ha i, ?_⟩
        change a i ≤ q
        rw [← mass]
        exact Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i)
      · refine ⟨le_max_left _ _, ?_⟩
        change max 0 ((v g : ℝ) - coverage g) ≤ (↑(max 0 (v g)) : ℝ)
        push_cast
        exact max_le_max_left _ (sub_le_self _ (cov g).1)
      · refine ⟨le_max_left _ _, ?_⟩
        change max 0 (coverage g - (v g : ℝ)) ≤ ↑((q : ℤ) + max 0 (-v g))
        push_cast
        apply max_le
        · positivity
        · have h := (le_max_right 0 (-(v g : ℝ)))
          linarith [(cov g).2]
  let objective : (((I ⊕ G) ⊕ G) → ℝ) →L[ℝ] ℝ :=
    -(∑ i, d i • ContinuousLinearMap.proj (.inl (.inl i))) -
      ∑ g, c g • ContinuousLinearMap.proj (.inl (.inr g))
  have evalObjective (y : (I ⊕ G) ⊕ G → ℝ) :
      objective y = -(∑ i, d i * y (.inl (.inl i))) -
        ∑ g, c g * y (.inl (.inr g)) := by
    simp [objective]
  obtain ⟨u, eqn, bounds, best⟩ :=
    integer_maximizer (dualMatrix A) b capacity (dualMatrix_tu A tu) ⟨x, feasible⟩ objective
  let z : I → ℤ := fun i => u (.inl (.inl i))
  let uReal : (I ⊕ G) ⊕ G → ℝ := fun i => (u i : ℝ)
  have eqReal (i : Option G) : (dualMatrix A).map (Int.castRingHom ℝ) i ⬝ᵥ uReal = (b i : ℝ) := by
    rw [← Matrix.mulVec]
    exact ((Int.castRingHom ℝ).map_mulVec (dualMatrix A) u i).symm.trans
      (congrArg Int.cast (congrFun eqn i))
  have eqMass := eqReal none
  rw [evaluate_mass A massRow] at eqMass
  have intMass : ∑ i, z i = q := by
    change (∑ i, (z i : ℝ)) = q at eqMass
    exact_mod_cast eqMass
  refine ⟨z, fun i => (bounds (.inl (.inl i))).1, intMass, ?_⟩
  have cost := best x feasible
  rw [evalObjective, evalObjective] at cost
  have slack (g : G) :
      max 0 ((v g : ℝ) - ∑ i, (A (some g) i : ℝ) * (z i : ℝ)) ≤ uReal (.inl (.inr g)) := by
    have h := eqReal (some g)
    rw [evaluate] at h
    change (∑ i, (A (some g) i : ℝ) * (z i : ℝ)) +
      uReal (.inl (.inr g)) - uReal (.inr g) = (v g : ℝ) at h
    have hl : 0 ≤ uReal (.inl (.inr g)) := by
      unfold uReal
      exact_mod_cast (bounds (.inl (.inr g))).1
    have hr : 0 ≤ uReal (.inr g) := by
      unfold uReal
      exact_mod_cast (bounds (.inr g)).1
    exact max_le hl (by linarith)
  have groupCost := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset G)) =>
    mul_le_mul_of_nonneg_left (slack g) (pos g))
  change -(∑ i, d i * a i) -
      (∑ g, c g * max 0 ((v g : ℝ) - coverage g)) ≤
    -(∑ i, d i * (z i : ℝ)) - (∑ g, c g * uReal (.inl (.inr g))) at cost
  unfold coverage at cost
  linarith only [cost, groupCost]

end

section

open D5.S3.Analytic.Convexity.FarkasAlternative
open D5.S3.Analytic.Convexity.ExtendedFarkas
open D5.S3.Analytic.Convexity.FiniteStrongDuality
open scoped Matrix
open private realLP real_solution real_dual_solution e_dot e_inj e_ne_top
  from D5.S3.Geometry.ProbabilityTransport.CostCoupling

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

omit [DecidableEq I] [DecidableEq G] in
private theorem continuous_height_dual (i₀ : I) (B : I → G → ℝ)
    (Bpos : ∀ i g, 0 ≤ B i g) (d : I → ℝ) (c : G → ℝ) (cpos : ∀ g, 0 ≤ c g)
    (q : ℕ) (v : G → ℤ) :
    ∃ (t : ℝ) (x : G → ℝ) (a : I → ℝ) (y : G → ℝ),
      (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      (∀ i, t + ∑ g, B i g * x g ≤ d i) ∧
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i = q) ∧
      (∀ g, 0 ≤ y g ∧ (v g : ℝ) ≤ (∑ i, B i g * a i) + y g) ∧
      (q : ℝ) * t + (∑ g, (v g : ℝ) * x g) = (∑ i, d i * a i) + ∑ g, c g * y g := by
  classical
  let A : (I ⊕ G) → (Bool ⊕ G) → ℝ
    | .inl i, .inl true => 1
    | .inl i, .inl false => -1
    | .inl i, .inr g => B i g
    | .inr _, .inl _ => 0
    | .inr k, .inr g => if g = k then 1 else 0
  let rhs : I ⊕ G → ℝ := Sum.elim d c
  let score : Bool ⊕ G → ℝ := Sum.elim (fun b => if b then -(q : ℝ) else q) (fun g => -(v g : ℝ))
  let L := realLP A rhs score
  have row (u : Bool ⊕ G → NNeg ℝ) (i : I) :
      ∑ j, A (.inl i) j * (u j).val =
        (u (.inl true)).val - (u (.inl false)).val + ∑ g, B i g * (u (.inr g)).val := by
    simp [A, Fintype.sum_sum_type, sub_eq_add_neg, add_comm]
  have cap (u : Bool ⊕ G → NNeg ℝ) (g : G) :
      ∑ j, A (.inr g) j * (u j).val = (u (.inr g)).val := by
    simp [A, Fintype.sum_sum_type]
  have plus (w : I ⊕ G → NNeg ℝ) :
      ∑ k, -(A k (.inl true)) * (w k).val = -(∑ i, (w (.inl i)).val) := by
    simp [A, Fintype.sum_sum_type]
  have minus (w : I ⊕ G → NNeg ℝ) :
      ∑ k, -(A k (.inl false)) * (w k).val = ∑ i, (w (.inl i)).val := by
    simp [A, Fintype.sum_sum_type]
  have col (w : I ⊕ G → NNeg ℝ) (g : G) :
      ∑ k, -(A k (.inr g)) * (w k).val =
        -(∑ i, B i g * (w (.inl i)).val) - (w (.inr g)).val := by
    simp [A, Fintype.sum_sum_type, sub_eq_add_neg, add_comm]
  let S : ℝ := ∑ i, |d i|
  have Spos : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg (d i)
  let u₀ : Bool ⊕ G → NNeg ℝ := Sum.elim (fun b => if b then 0 else ⟨S, Spos⟩) (fun _ => 0)
  have u₀feas : L.IsSolution u₀ := by
    apply (real_solution A rhs score u₀).mpr
    rintro (i | g)
    · rw [row]
      simp only [u₀, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
        ↓reduceIte, rhs]
      change (0 : ℝ) - S + (∑ g, B i g * (0 : ℝ)) ≤ d i
      simp only [zero_sub, mul_zero, sum_const_zero, add_zero]
      have h : |d i| ≤ S := single_le_sum (fun j _ => abs_nonneg (d j)) (mem_univ i)
      linarith [neg_abs_le (d i)]
    · rw [cap]
      exact cpos g
  let m : I → NNeg ℝ := Pi.single i₀ ⟨q, Nat.cast_nonneg q⟩
  let w₀ : I ⊕ G → NNeg ℝ :=
    Sum.elim m (fun g => ⟨max 0 (v g : ℝ), le_max_left _ _⟩)
  have mass₀ : ∑ i, (w₀ (.inl i)).val = q := by
    simp only [w₀, Sum.elim_inl, m, Pi.single_apply]
    simp_rw [apply_ite Subtype.val]
    simp
  have w₀feas : L.dualize.IsSolution w₀ := by
    apply (real_dual_solution A rhs score w₀).mpr
    rintro (b | g)
    · cases b
      · rw [minus, mass₀]
        exact le_rfl
      · rw [plus, mass₀]
        exact le_rfl
    · rw [col]
      have nonnegative : 0 ≤ ∑ i, B i g * (w₀ (.inl i)).val := by
        exact sum_nonneg fun i _ => mul_nonneg (Bpos i g) (w₀ (.inl i)).property
      change -(∑ i, B i g * (w₀ (.inl i)).val) - max 0 (v g : ℝ) ≤ -(v g : ℝ)
      linarith [le_max_right (0 : ℝ) (v g : ℝ)]
  have hP : L.IsFeasible := by
    refine ⟨toE (∑ j, score j * (u₀ j).val), ⟨u₀, u₀feas, ?_⟩, e_ne_top _⟩
    exact e_dot score u₀
  have hQ : L.dualize.IsFeasible := by
    refine ⟨toE (∑ k, rhs k * (w₀ k).val), ⟨w₀, w₀feas, ?_⟩, e_ne_top _⟩
    exact e_dot rhs w₀
  obtain ⟨r, ⟨u, hu, huCost⟩, ⟨w, hw, hwCost⟩⟩ :=
    L.strong_duality_of_both_feasible hP hQ
  let t : ℝ := (u (.inl true)).val - (u (.inl false)).val
  let x : G → ℝ := fun g => (u (.inr g)).val
  let a : I → ℝ := fun i => (w (.inl i)).val
  let y : G → ℝ := fun g => (w (.inr g)).val
  have hpr := (real_solution A rhs score u).mp hu
  have hdr := (real_dual_solution A rhs score w).mp hw
  have low := hdr (.inl true)
  have high := hdr (.inl false)
  rw [plus] at low
  rw [minus] at high
  change -(∑ i, a i) ≤ -(q : ℝ) at low
  change (∑ i, a i) ≤ (q : ℝ) at high
  refine ⟨t, x, a, y, ?_, ?_, fun i => (w (.inl i)).property, by linarith, ?_, ?_⟩
  · intro g
    have h := hpr (.inr g)
    rw [cap] at h
    exact ⟨(u (.inr g)).property, h⟩
  · intro i
    have h := hpr (.inl i)
    rw [row] at h
    exact h
  · intro g
    have h := hdr (.inr g)
    rw [col] at h
    change -(∑ i, B i g * a i) - y g ≤ -(v g : ℝ) at h
    exact ⟨(w (.inr g)).property, by linarith⟩
  · change (fun j => toE (score j)) ᵥ⬝ u = toE (-r) at huCost
    change (fun k => toE (rhs k)) ᵥ⬝ w = toE r at hwCost
    rw [e_dot, e_inj] at huCost hwCost
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, score, rhs, Sum.elim_inl,
      Sum.elim_inr, ↓reduceIte, Bool.false_eq_true] at huCost hwCost
    simp only [t, x, a, y]
    simp only [neg_mul, Finset.sum_neg_distrib, mul_sub] at huCost ⊢
    linarith

end

section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem height_weak_dual (B : I → G → ℝ)
    (d : I → ℝ) (c : G → ℝ) (q : ℕ) (v : G → ℤ)
    (t : ℝ) (x : G → ℝ) (a : I → ℝ)
    (hx : ∀ g, 0 ≤ x g ∧ x g ≤ c g)
    (ht : ∀ i, t + ∑ g, B i g * x g ≤ d i)
    (ha : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = q) :
    (q : ℝ) * t + (∑ g, (v g : ℝ) * x g) ≤
      (∑ i, d i * a i) + ∑ g, c g * max 0 ((v g : ℝ) - ∑ i, B i g * a i) := by
  let w : G → ℝ := fun g => ∑ i, B i g * a i
  have pair : (∑ i, a i * (∑ g, B i g * x g)) = ∑ g, w g * x g := by
    simp_rw [Finset.mul_sum, w, Finset.sum_mul, mul_left_comm, ← mul_assoc]
    exact Finset.sum_comm
  have rows := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (ht i) (ha i))
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass, pair] at rows
  have box (g : G) : ((v g : ℝ) - w g) * x g ≤ c g * max 0 ((v g : ℝ) - w g) := by
    rcases le_total ((v g : ℝ) - w g) 0 with h | h
    · rw [max_eq_left h, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg h (hx g).1
    · rw [max_eq_right h, mul_comm (c g)]
      exact mul_le_mul_of_nonneg_left (hx g).2 h
  have groups := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset G)) => box g)
  simp only [sub_mul, Finset.sum_sub_distrib] at groups
  simp_rw [mul_comm (a _)] at rows
  linarith only [rows, groups]

omit [DecidableEq G] in
private theorem height_row_multiset (i₀ : I) (A : Matrix (Option G) I ℤ)
    (tu : A.IsTotallyUnimodular) (massRow : ∀ i, A none i = 1)
    (bit : ∀ g i, A (some g) i = 0 ∨ A (some g) i = 1)
    (d : I → ℝ) (c : G → ℝ) (pos : ∀ g, 0 ≤ c g)
    (q : ℕ) (v : G → ℤ) :
    ∃ (t : ℝ) (x : G → ℝ) (z : I → ℤ),
      (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      (∀ i, t + ∑ g, (A (some g) i : ℝ) * x g ≤ d i) ∧
      (∀ i, 0 ≤ z i) ∧ (∑ i, z i = q) ∧
      (q : ℝ) * t + (∑ g, (v g : ℝ) * x g) =
        (∑ i, d i * (z i : ℝ)) +
        ∑ g, c g * max 0 ((v g : ℝ) - ∑ i, (A (some g) i : ℝ) * (z i : ℝ)) := by
  classical
  let B : I → G → ℝ := fun i g => (A (some g) i : ℝ)
  have Bpos (i : I) (g : G) : 0 ≤ B i g := by
    rcases bit g i with h | h <;> simp [B, h]
  obtain ⟨t, x, a, y, hx, ht, ha, mass, hy, equality⟩ :=
    continuous_height_dual i₀ B Bpos d c pos q v
  obtain ⟨z, hz, intMass, best⟩ := integral_interval_dual A tu massRow bit d c pos q v a ha mass
  have slack (g : G) : max 0 ((v g : ℝ) - ∑ i, B i g * a i) ≤ y g :=
    max_le (hy g).1 (by linarith [(hy g).2])
  have clipped := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset G)) =>
    mul_le_mul_of_nonneg_left (slack g) (pos g))
  have zpos (i : I) : (0 : ℝ) ≤ z i := by exact_mod_cast hz i
  have zMass : (∑ i, (z i : ℝ)) = q := by exact_mod_cast intMass
  have weak := height_weak_dual B d c q v t x (fun i => (z i : ℝ)) hx ht zpos zMass
  change _ ≤ (∑ i, d i * (z i : ℝ)) +
    (∑ g, c g * max 0 ((v g : ℝ) - ∑ i, B i g * (z i : ℝ))) at weak
  refine ⟨t, x, z, hx, ht, hz, intMass, le_antisymm weak ?_⟩
  change (∑ i, d i * (z i : ℝ)) +
    (∑ g, c g * max 0 ((v g : ℝ) - ∑ i, B i g * (z i : ℝ))) ≤ _
  change _ ≤ (∑ i, d i * a i) + ∑ g, c g * max 0 ((v g : ℝ) - ∑ i, B i g * a i) at best
  linarith only [best, clipped, equality]

end

open private all_interval_cols_tu from D5.S3.Combinatorics.Polycubes.IntervalGroupedScore

private def augmented {I G : Type*} (B : Matrix I G ℤ) : Matrix I (Option G) ℤ :=
  fun i g => g.elim 1 (B i)

private theorem augmented_tu {m : ℕ} {G : Type*} (B : Matrix (Fin m) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1) :
    (augmented B).IsTotallyUnimodular := by
  apply all_interval_cols_tu
  · rintro i (_ | g)
    · exact Or.inr rfl
    · exact bit i g
  · rintro i j k (_ | g) hij hjk hi hk
    · rfl
    · exact interval i j k g hij hjk hi hk

private theorem height_row_multiset_of_intervals {m : ℕ} {G : Type*} [Fintype G]
    (B : Matrix (Fin (m + 1)) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (d : Fin (m + 1) → ℝ) (c : G → ℝ) (pos : ∀ g, 0 ≤ c g)
    (q : ℕ) (v : G → ℤ) :
    ∃ (t : ℝ) (x : G → ℝ) (z : Fin (m + 1) → ℤ),
      (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      (∀ i, t + ∑ g, (B i g : ℝ) * x g ≤ d i) ∧
      (∀ i, 0 ≤ z i) ∧ (∑ i, z i = q) ∧
      (q : ℝ) * t + (∑ g, (v g : ℝ) * x g) =
        (∑ i, d i * (z i : ℝ)) +
        ∑ g, c g * max 0 ((v g : ℝ) - ∑ i, (B i g : ℝ) * (z i : ℝ)) := by
  classical
  exact height_row_multiset 0 (augmented B)ᵀ (augmented_tu B bit interval).transpose
    (fun _ => rfl) (fun g i => bit i g) d c pos q v

section

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem remove_one (z : I → ℤ) (nz : ∀ i, 0 ≤ z i) (q : ℕ)
    (mass : ∑ i, z i = (q : ℤ) + 1) :
    ∃ i, (∀ j, 0 ≤ z j - Pi.single (M := fun _ => ℤ) i 1 j) ∧
      (∑ j, (z j - Pi.single (M := fun _ => ℤ) i 1 j)) = q := by
  have h : ∃ i, 0 < z i := by
    by_contra! none
    have nonpos : (∑ i, z i) ≤ 0 := sum_nonpos (fun i _ => none i)
    omega
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun j => ?_, ?_⟩
  · by_cases e : j = i
    · subst j
      simp only [Pi.single_eq_same]
      omega
    · simpa [Pi.single_eq_of_ne e] using nz j
  · rw [sum_sub_distrib, mass]
    simp [Pi.single_apply]

private theorem mass_two (z : I → ℤ) (nz : ∀ i, 0 ≤ z i) (mass : ∑ i, z i = 2) :
    ∃ i j, z = (Pi.single (M := fun _ => ℤ) i 1) + (Pi.single (M := fun _ => ℤ) j 1) := by
  obtain ⟨i, first, massFirst⟩ := remove_one z nz 1 (by norm_num; exact mass)
  let rest : I → ℤ := fun k => z k - (Pi.single (M := fun _ => ℤ) i 1) k
  obtain ⟨j, second, massSecond⟩ := remove_one rest first 0 (by norm_num; exact massFirst)
  refine ⟨i, j, funext fun k => ?_⟩
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => second k)).mp
    (by exact massSecond) k (Finset.mem_univ k)
  change z k - (Pi.single (M := fun _ => ℤ) i 1) k - (Pi.single (M := fun _ => ℤ) j 1) k = 0 at zero
  change z k = (Pi.single (M := fun _ => ℤ) i 1) k + (Pi.single (M := fun _ => ℤ) j 1) k
  omega

private theorem mul_single_sum (f : I → ℝ) (i : I) :
    (∑ k, f k * (((Pi.single (M := fun _ => ℤ) i 1) k : ℤ) : ℝ)) = f i := by
  simp [Pi.single_apply, mul_ite]

/-- The height optimum with coefficient two equals the cheapest row pair, with repeats allowed.
Each column contributes its capacity only when neither row contains it. -/
theorem height_pair_of_intervals {G : Type} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (d : Fin (m + 1) → ℝ) (c : G → ℝ) (pos : ∀ g, 0 ≤ c g) :
    ∃ (t : ℝ) (x : G → ℝ) (i j : Fin (m + 1)),
      (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
      (∀ k, t + ∑ g, (B k g : ℝ) * x g ≤ d k) ∧
      (2 * t + (∑ g, x g) = d i + d j +
        ∑ g, if B i g = 0 ∧ B j g = 0 then c g else 0) ∧
      ∀ k l, 2 * t + (∑ g, x g) ≤ d k + d l +
        ∑ g, if B k g = 0 ∧ B l g = 0 then c g else 0 := by
  classical
  obtain ⟨t, x, z, hx, ht, hz, mass, h⟩ :=
    height_row_multiset_of_intervals B bit interval d c pos 2 (fun _ => 1)
  obtain ⟨i, j, rfl⟩ := mass_two z hz mass
  let chosen (k l : Fin (m + 1)) : Fin (m + 1) → ℤ :=
    Pi.single k 1 + Pi.single l 1
  have sumValue (k l : Fin (m + 1)) (f : Fin (m + 1) → ℝ) :
      (∑ a, f a * (chosen k l a : ℝ)) = f k + f l := by
    simp only [chosen, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, mul_single_sum]
  have calcCost (k l : Fin (m + 1)) :
      (∑ a, d a * (chosen k l a : ℝ)) +
        (∑ g, c g * max 0 (1 - ∑ a, (B a g : ℝ) * (chosen k l a : ℝ))) =
      d k + d l + ∑ g, if B k g = 0 ∧ B l g = 0 then c g else 0 := by
    rw [sumValue]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [sumValue]
    rcases bit k g with hk | hk <;> rcases bit l g with hl | hl <;> simp [hk, hl]
  refine ⟨t, x, i, j, hx, ht, ?_, ?_⟩
  · have eq := calcCost i j
    simp only [Nat.cast_ofNat, Int.cast_one, one_mul] at h
    unfold chosen at eq
    exact h.trans eq
  · intro k l
    have hk (a : Fin (m + 1)) : 0 ≤ (chosen k l a : ℝ) := by
      simp only [chosen, Pi.add_apply, Pi.single_apply, Int.cast_add]
      split <;> split <;> positivity
    have total := sumValue k l (fun _ => 1)
    simp only [one_mul] at total
    have weak := height_weak_dual (fun a g => (B a g : ℝ)) d c 2 (fun _ => 1) t x
      (fun a => (chosen k l a : ℝ)) hx ht hk (by rw [total]; norm_num)
    simpa only [Nat.cast_ofNat, Int.cast_one, one_mul, calcCost] using weak

end

section

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Scores attained by feasible real heights and box coordinates. -/
def heightValues (B : Matrix I G ℤ) (d : I → ℝ) (c : G → ℝ) (q : ℕ) (v : G → ℤ) : Set ℝ :=
  {s | ∃ (t : ℝ) (x : G → ℝ), (∀ g, 0 ≤ x g ∧ x g ≤ c g) ∧
    (∀ i, t + ∑ g, (B i g : ℝ) * x g ≤ d i) ∧
    s = (q : ℝ) * t + ∑ g, (v g : ℝ) * x g}

/-- Costs attained by nonnegative integral row multiplicities of the prescribed mass. -/
def multisetCosts (B : Matrix I G ℤ) (d : I → ℝ) (c : G → ℝ) (q : ℕ) (v : G → ℤ) : Set ℝ :=
  {s | ∃ z : I → ℤ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i = q) ∧
    s = (∑ i, d i * (z i : ℝ)) + ∑ g, c g * max 0 ((v g : ℝ) - ∑ i, (B i g : ℝ) * (z i : ℝ))}

/-- A height program with interval columns attains a real optimum and a matching
dual optimum consisting of integral row multiplicities. -/
theorem interval_height_attained_duality {G : Type} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (d : Fin (m + 1) → ℝ) (c : G → ℝ) (pos : ∀ g, 0 ≤ c g)
    (q : ℕ) (v : G → ℤ) :
    ∃ p s, IsGreatest (heightValues B d c q v) p ∧
      IsLeast (multisetCosts B d c q v) s ∧ p = s := by
  obtain ⟨t, x, z, hx, ht, hz, mass, eq⟩ := height_row_multiset_of_intervals B bit interval d c pos q v
  let best := (q : ℝ) * t + ∑ g, (v g : ℝ) * x g
  refine ⟨best, best, ⟨⟨t, x, hx, ht, rfl⟩, ?_⟩, ⟨⟨z, hz, mass, eq⟩, ?_⟩, rfl⟩
  · rintro _ ⟨s, y, hy, hs, rfl⟩
    rw [show best = _ from eq]
    apply height_weak_dual (fun i g => (B i g : ℝ)) d c q v s y _ hy hs
    · intro i
      exact_mod_cast hz i
    · exact_mod_cast mass
  · rintro _ ⟨a, ha, am, rfl⟩
    apply height_weak_dual (fun i g => (B i g : ℝ)) d c q v t x _ hx ht
    · intro i
      exact_mod_cast ha i
    · exact_mod_cast am

end

end D5.S3.Combinatorics.Polycubes.IntervalHeightDual
