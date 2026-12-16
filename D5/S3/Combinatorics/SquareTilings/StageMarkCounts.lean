/- GID: D5/S3/Combinatorics/SquareTilings/StageMarkCounts
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage mark counts for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageDegree
import D5.S3.Combinatorics.SquareTilings.BernoulliLocalLemma

/-! Develop stage mark counts for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ}

noncomputable def markIndicator (event : Prop) : ℝ :=
  @ite ℝ event (Classical.propDecidable _) 1 0

theorem markIndicator_mono {P Q : Prop} (h : P → Q) :
    markIndicator P ≤ markIndicator Q := by
  unfold markIndicator
  by_cases hP : P
  · simp [hP, h hP]
  · by_cases hQ : Q <;> simp [hP, hQ]

theorem markIndicator_diff (P Q R : Prop) (h : ¬ R → (P ↔ Q)) :
    |markIndicator P - markIndicator Q| ≤ markIndicator R := by
  unfold markIndicator
  by_cases hR : R
  · by_cases hP : P <;> by_cases hQ : Q <;> norm_num [hP, hQ, hR]
  · by_cases hP : P
    · simp [hP, (h hR).mp hP, hR]
    · have hQ : ¬ Q := fun hQ => hP ((h hR).mpr hQ)
      simp [hP, hQ, hR]

theorem markIndicator_exists_le_sum {ι : Type*} [Fintype ι] (P : ι → Prop) :
    markIndicator (∃ i, P i) ≤ ∑ i, markIndicator (P i) := by
  unfold markIndicator
  by_cases he : ∃ i, P i
  · obtain ⟨i, hi⟩ := he
    rw [ite_eq_left (show ∃ j, P j from ⟨i, hi⟩)]
    apply le_trans _ (Finset.single_le_sum (a := i) (fun j _ => ?_) (Finset.mem_univ i))
    · simp [hi]
    · split_ifs <;> norm_num
  · rw [ite_eq_right he]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem markedBit_mean (p : ℝ) (i : Fin n) :
    gkwBernoulliMean p (fun marks => markIndicator (marks i = true)) = p := by
  classical
  have hFalse := gkwBernoulliProb_noMark p (fun j => j = i)
  have hEvents :
      (fun marks : Fin n → Bool => ∀ j, j = i → marks j = false) =
        (fun marks => marks i = false) := by
    funext marks
    apply propext
    simp
  have hProd : (∏ j : Fin n, @ite ℝ (j = i) (Classical.propDecidable _) (1 - p) 1) =
      1 - p := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hEvents, hProd] at hFalse
  have hComp := gkwBernoulliSetProb_diff p (Set.univ : Set (Fin n → Bool))
    {marks | marks i = false}
  rw [gkwBernoulliSetProb_univ, Set.inter_univ] at hComp
  have hSet : (Set.univ : Set (Fin n → Bool)) \ {marks | marks i = false} =
      {marks | marks i = true} := by
    ext marks
    simp
  rw [hSet] at hComp
  change gkwBernoulliProb p (fun marks => marks i = true) = 1 - _ at hComp
  change gkwBernoulliProb p (fun marks => marks i = true) = p
  rw [hComp]
  change 1 - gkwBernoulliProb p (fun marks => marks i = false) = p
  linarith only [hFalse]

theorem markedPair_mean (p : ℝ) {i j : Fin n} (hij : i ≠ j) :
    gkwBernoulliMean p (fun marks => markIndicator (marks i = true ∧ marks j = true)) =
      p^2 := by
  have h := gkwBernoulliProb_and_of_disjoint p (fun k => k = i) (fun k => k = j)
    (fun marks => marks i = true) (fun marks => marks j = true)
    (fun _ _ he => by rw [he i rfl]) (fun _ _ he => by rw [he j rfl])
    (fun _ hi hj => hij (hi.symm.trans hj))
  change _ = _ * _ at h
  calc
    _ = gkwBernoulliMean p (fun marks => markIndicator (marks i = true)) *
        gkwBernoulliMean p (fun marks => markIndicator (marks j = true)) := h
    _ = p^2 := by rw [markedBit_mean, markedBit_mean, pow_two]

noncomputable def markedCount (marks : Fin n → Bool) : ℝ :=
  ∑ edge, markIndicator (marks edge = true)

theorem markedCount_mean (p : ℝ) :
    gkwBernoulliMean p (markedCount (n := n)) = n * p := by
  unfold markedCount
  rw [gkwBernoulliMean_sum]
  simp [markedBit_mean]

theorem markedCount_diff (f : Fin n) (x y : Fin n → Bool)
    (h : ∀ j, j ≠ f → x j = y j) : |markedCount x - markedCount y| ≤ 1 := by
  unfold markedCount
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (Finset.sum_le_sum (g := fun i => markIndicator (i = f)) fun i _ =>
    markIndicator_diff _ _ _ (fun hi => by rw [h i hi]))
  classical
  unfold markIndicator
  rw [Finset.sum_eq_single f]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

def collides (neighbors : Fin n → Finset (Fin n)) (marks : Fin n → Bool)
    (edge : Fin n) : Prop :=
  marks edge = true ∧ ∃ f ∈ neighbors edge, marks f = true

noncomputable def collisionCount (neighbors : Fin n → Finset (Fin n))
    (marks : Fin n → Bool) : ℝ :=
  ∑ edge, markIndicator (collides neighbors marks edge)

theorem collisionCount_mean_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (neighbors : Fin n → Finset (Fin n)) (hself : ∀ edge, edge ∉ neighbors edge)
    (bound : ℕ) (hbound : ∀ edge, (neighbors edge).card ≤ bound) :
    gkwBernoulliMean p (collisionCount neighbors) ≤ n * bound * p^2 := by
  have hPoint (edge : Fin n) (marks : Fin n → Bool) :
      markIndicator (collides neighbors marks edge) ≤
        ∑ f ∈ neighbors edge, markIndicator (marks edge = true ∧ marks f = true) := by
    unfold markIndicator
    by_cases he : collides neighbors marks edge
    · obtain ⟨hm, f, hf, hmf⟩ := he
      rw [ite_eq_left (show collides neighbors marks edge from ⟨hm, f, hf, hmf⟩)]
      apply le_trans _ (Finset.single_le_sum (a := f) (fun j _ => ?_) hf)
      · simp [hm, hmf]
      · split_ifs <;> norm_num
    · rw [ite_eq_right he]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  unfold collisionCount
  rw [gkwBernoulliMean_sum]
  have hEdge (edge : Fin n) :
      gkwBernoulliMean p (fun marks => markIndicator (collides neighbors marks edge)) ≤ bound*p^2 := by
    apply (gkwBernoulliMean_mono hp hp₁ _ _ (hPoint edge)).trans
    rw [gkwBernoulliMean_sum]
    calc
      _ = ∑ _ ∈ neighbors edge, p^2 := Finset.sum_congr rfl fun f hf =>
        markedPair_mean p (i := edge) (j := f) (fun he => hself edge (he ▸ hf))
      _ = ((neighbors edge).card : ℝ) * p^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbound edge) (sq_nonneg p)
  calc
    _ ≤ ∑ _ : Fin n, (bound : ℝ)*p^2 := Finset.sum_le_sum fun edge _ => hEdge edge
    _ = _ := by simp [mul_assoc]

theorem collisionCount_diff (neighbors : Fin n → Finset (Fin n))
    (hsymm : ∀ edge f, f ∈ neighbors edge ↔ edge ∈ neighbors f)
    (f : Fin n) (x y : Fin n → Bool) (h : ∀ j, j ≠ f → x j = y j) :
    |collisionCount neighbors x - collisionCount neighbors y| ≤ 1 + (neighbors f).card := by
  classical
  let affected := insert f (neighbors f)
  unfold collisionCount
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hPoint (edge : Fin n) :
      |markIndicator (collides neighbors x edge) - markIndicator (collides neighbors y edge)| ≤
        markIndicator (edge ∈ affected) := by
    apply markIndicator_diff
    intro he
    have hef : edge ≠ f := fun h => he (h ▸ Finset.mem_insert_self ..)
    have hne : ∀ j ∈ neighbors edge, j ≠ f := by
      intro j hj hjf
      apply he
      rw [hjf] at hj
      exact Finset.mem_insert_of_mem ((hsymm edge f).mp hj)
    unfold collides
    rw [h edge hef]
    exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj => by
      rw [h j (hne j hj)]
  apply (Finset.sum_le_sum fun edge _ => hPoint edge).trans
  have hSum : ∑ edge : Fin n, markIndicator (edge ∈ affected) = (affected.card : ℝ) := by
    classical
    have hEq : ∑ edge : Fin n, markIndicator (edge ∈ affected) =
        ∑ edge : Fin n, if edge ∈ affected then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro edge _
      unfold markIndicator
      by_cases he : edge ∈ affected <;> simp [he]
    rw [hEq, ← Finset.sum_filter]
    simp
  rw [hSum]
  exact_mod_cast (Finset.card_insert_le f (neighbors f)).trans_eq (Nat.add_comm ..)

theorem markedCount_concentration {p a : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (ha : 0 < a) :
    gkwBernoulliProb p (fun marks : Fin n → Bool => a ≤ |markedCount marks - n * p|) ≤
      2 * Real.exp (-(a ^ 2 / (4 * (p * n) + 2 * a))) := by
  have h := gkw_bernoulli_concentration hp hp₁ ha zero_lt_one (markedCount (n := n))
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (variance := p * n) (by simp) markedCount_diff
  simpa only [markedCount_mean, mul_one] using h

theorem collisionCount_concentration {p a : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (ha : 0 < a)
    (neighbors : Fin n → Finset (Fin n)) (hself : ∀ edge, edge ∉ neighbors edge)
    (hsymm : ∀ edge f, f ∈ neighbors edge ↔ edge ∈ neighbors f)
    (bound : ℕ) (hbound : ∀ edge, (neighbors edge).card ≤ bound) :
    gkwBernoulliSetProb p {marks | n * bound * p^2 + a ≤ collisionCount neighbors marks} ≤
      2 * Real.exp (-(a ^ 2 / (4 * (p * (n * (1 + bound)^2)) + 2 * a * (1 + bound)))) := by
  have hMean := collisionCount_mean_le hp hp₁ neighbors hself bound hbound
  apply (gkwBernoulliSetProb_mono hp hp₁
    (show {marks | n * bound * p^2 + a ≤ collisionCount neighbors marks} ⊆
        {marks | a ≤ |collisionCount neighbors marks -
          gkwBernoulliMean p (collisionCount neighbors)|} from ?_)).trans
  · change gkwBernoulliProb p _ ≤ _
    apply gkw_bernoulli_concentration hp hp₁ ha (by positivity) _ (fun _ => 1 + bound)
      (fun _ => by positivity) (fun _ => le_rfl) (by simp) _
    intro i x y hxy
    apply (collisionCount_diff neighbors hsymm i x y hxy).trans
    exact add_le_add_right (show ((neighbors i).card : ℝ) ≤ bound by exact_mod_cast hbound i) 1
  · intro marks h
    change n * bound * p^2 + a ≤ collisionCount neighbors marks at h
    change a ≤ |collisionCount neighbors marks - gkwBernoulliMean p (collisionCount neighbors)|
    apply le_trans _ (le_abs_self _)
    linarith only [h, hMean]

end GKWSquareStage

end GKW
