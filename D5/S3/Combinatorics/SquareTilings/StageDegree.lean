/- GID: D5/S3/Combinatorics/SquareTilings/StageDegree
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage degree for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.BernoulliDifferences

/-! Develop stage degree for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ}

noncomputable def survivingDegree (incident : Finset (Fin n)) (blocks : Fin n → Fin n → Prop)
    (marks : Fin n → Bool) : ℝ :=
  open Classical in
    ∑ edge ∈ incident, if ∀ f, blocks edge f → marks f = false then 1 else 0

noncomputable def affectedCount (incident : Finset (Fin n)) (blocks : Fin n → Fin n → Prop)
    (f : Fin n) : ℝ :=
  open Classical in ((incident.filter fun edge => blocks edge f).card : ℝ)

open Classical in
theorem survivingDegree_diff (incident : Finset (Fin n)) (blocks : Fin n → Fin n → Prop)
    (f : Fin n) (x y : Fin n → Bool) (h : ∀ j, j ≠ f → x j = y j) :
    |survivingDegree incident blocks x - survivingDegree incident blocks y| ≤
      affectedCount incident blocks f := by
  let indicator := fun (marks : Fin n → Bool) (edge : Fin n) =>
    if ∀ j, blocks edge j → marks j = false then (1 : ℝ) else 0
  change |(∑ edge ∈ incident, indicator x edge) - ∑ edge ∈ incident, indicator y edge| ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hPoint (edge : Fin n) :
      |indicator x edge - indicator y edge| ≤ if blocks edge f then 1 else 0 := by
    by_cases hb : blocks edge f
    · simp only [ite_eq_left hb, indicator]
      split_ifs <;> norm_num
    · have heq : (∀ j, blocks edge j → x j = false) ↔
          (∀ j, blocks edge j → y j = false) := by
        constructor
        · intro hx j hj
          have hjf : j ≠ f := by rintro rfl; exact hb hj
          rw [← h j hjf]
          exact hx j hj
        · intro hy j hj
          have hjf : j ≠ f := by rintro rfl; exact hb hj
          rw [h j hjf]
          exact hy j hj
      simp [indicator, heq, hb]
  apply (Finset.sum_le_sum fun edge _ => hPoint edge).trans_eq
  simp [affectedCount]

open Classical in
theorem affectedCount_sum (incident : Finset (Fin n)) (blocks : Fin n → Fin n → Prop) :
    ∑ f, affectedCount incident blocks f =
      ∑ edge ∈ incident, (((Finset.univ.filter fun f => blocks edge f).card : ℕ) : ℝ) := by
  unfold affectedCount
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_comm

open Classical in
theorem gkwBernoulliProb_noMark (p : ℝ) (active : Fin n → Prop) :
    gkwBernoulliProb p (fun x => ∀ j, active j → x j = false) =
      ∏ j, if active j then 1 - p else 1 := by
  induction n with
  | zero => simp [gkwBernoulliProb, gkwBernoulliMean]
  | succ n ih =>
    unfold gkwBernoulliProb at *
    simp only [gkwBernoulliMean, Fin.prod_univ_succ]
    let tail := fun x : Fin n → Bool =>
      @ite ℝ (∀ j, active j.succ → x j = false) (Classical.propDecidable _) 1 0
    have hTail : gkwBernoulliMean p tail = ∏ j : Fin n, if active j.succ then 1 - p else 1 :=
      ih (fun j => active j.succ)
    have hZero : gkwBernoulliMean p (fun _ : Fin n → Bool => 0) = 0 := by
      simpa using gkwBernoulliMean_affine p 0 0 (fun _ : Fin n → Bool => 0)
    have hFalse : (fun x : Fin n → Bool =>
        @ite ℝ (∀ i, active i → @Fin.cons n (fun _ => Bool) false x i = false)
          (Classical.propDecidable _) 1 0) = tail := by
      funext x
      dsimp [tail]
      split_ifs <;> simp_all [Fin.forall_fin_succ]
    rw [hFalse, hTail]
    by_cases h : active 0
    · have hTrue : (fun x : Fin n → Bool =>
          @ite ℝ (∀ i, active i → @Fin.cons n (fun _ => Bool) true x i = false)
            (Classical.propDecidable _) 1 0) = fun _ => 0 := by
        funext x
        simp [h, Fin.forall_fin_succ]
      rw [hTrue, hZero]
      simp [h]
    · have hTrue : (fun x : Fin n → Bool =>
          @ite ℝ (∀ i, active i → @Fin.cons n (fun _ => Bool) true x i = false)
            (Classical.propDecidable _) 1 0) = tail := by
        funext x
        dsimp [tail]
        split_ifs <;> simp_all [Fin.forall_fin_succ]
      rw [hTrue, hTail]
      simp [h]
      ring

theorem gkwBernoulliMean_sum (p : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → Bool) → ℝ) :
    gkwBernoulliMean p (fun x => ∑ j ∈ s, f j x) =
      ∑ j ∈ s, gkwBernoulliMean p (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => induction n <;> simp_all [gkwBernoulliMean]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, gkwBernoulliMean_add, ih]

open Classical in
theorem survivingDegree_mean (p : ℝ) (incident : Finset (Fin n))
    (blocks : Fin n → Fin n → Prop) :
    gkwBernoulliMean p (survivingDegree incident blocks) =
      ∑ edge ∈ incident, (1 - p) ^ (Finset.univ.filter (blocks edge)).card := by
  unfold survivingDegree
  rw [gkwBernoulliMean_sum]
  apply Finset.sum_congr rfl
  intro edge _
  trans gkwBernoulliProb p (fun marks => ∀ f, blocks edge f → marks f = false)
  · unfold gkwBernoulliProb
    congr 1
    funext marks
    split_ifs <;> rfl
  rw [gkwBernoulliProb_noMark, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

theorem survivingDegree_concentration {p a bound total : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (ha : 0 < a) (hb : 0 < bound)
    (incident : Finset (Fin n)) (blocks : Fin n → Fin n → Prop)
    (hbound : ∀ f, affectedCount incident blocks f ≤ bound)
    (htotal : ∑ f, affectedCount incident blocks f ≤ total) :
    gkwBernoulliProb p (fun x =>
        a ≤ |survivingDegree incident blocks x -
          gkwBernoulliMean p (survivingDegree incident blocks)|) ≤
      2 * Real.exp (-(a ^ 2 / (4 * (p * (bound * total)) + 2 * a * bound))) := by
  have hc (f : Fin n) : 0 ≤ affectedCount incident blocks f := by
    unfold affectedCount
    positivity
  apply gkw_bernoulli_concentration hp hp₁ ha hb _ _ hc hbound _
    (survivingDegree_diff incident blocks)
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    ∑ f, (affectedCount incident blocks f)^2 ≤ ∑ f, bound * affectedCount incident blocks f := by
      apply Finset.sum_le_sum
      intro f _
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hbound f) (hc f)
    _ = bound * ∑ f, affectedCount incident blocks f := (Finset.mul_sum ..).symm
    _ ≤ bound * total := mul_le_mul_of_nonneg_left htotal hb.le

end GKWSquareStage

end GKW
