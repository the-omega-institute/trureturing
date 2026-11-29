/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The projected transition, harmonic kernel and weighted labelled moves. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.OneBoxPieri
import D5.S3.Combinatorics.Partitions.KPlancherel.FiniteKernel

/-! The projected transition, harmonic kernel and weighted labelled moves. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

/-- The projected probability adds every raw weak cover in the target fibre. -/
noncomputable def sourceTransition (m μ : Reduced k) : ℚ :=
  ∑ i ∈ projectedColumns m μ,
    sourceCoefficient (rawColumnTarget (liftReduced m) i) / sourceCoefficient (liftReduced m)

private abbrev createsRectangle (m : Reduced k) (i : Fin k) : Prop :=
  (m i).val + 1 = k - i.val

private theorem rawColumnTarget_eq (m : Reduced k) (i : Fin k) :
    rawColumnTarget (liftReduced m) i =
      fun j => liftReduced (reduce (rawColumnTarget (liftReduced m) i)) j +
        if createsRectangle m i then rectangle i j else 0 := by
  classical
  funext j
  by_cases hji : j = i
  · subst j
    have hm := (m i).isLt
    by_cases hwrap : createsRectangle m i
    · rw [ite_eq_left hwrap]
      simp [liftReduced, reduce, rawColumnTarget, rectangle, hwrap]
    · have hlt : (m i).val + 1 < k - i.val := by
        unfold createsRectangle at hwrap
        omega
      rw [ite_eq_right hwrap]
      simp [liftReduced, reduce, rawColumnTarget, Nat.mod_eq_of_lt hlt]
  · have hlt : rawColumnTarget (liftReduced m) i j < k - j.val := by
      have hm := (m j).isLt
      simp only [rawColumnTarget, ite_eq_right hji, liftReduced]
      split <;> omega
    simp only [liftReduced, reduce, Nat.mod_eq_of_lt hlt, rectangle, ite_eq_right hji]
    split <;> simp

def columnWeight (m : Reduced k) (i : Fin k) : ℚ :=
  if createsRectangle m i then sourceCoefficient (rectangle i) else 1

noncomputable def columnKernel (m μ : Reduced k) : ℚ :=
  ∑ i ∈ projectedColumns m μ, columnWeight m i

private theorem rawCoefficient_eq
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i))
    (m μ : Reduced k) (i : Fin k)
    (hμ : reduce (rawColumnTarget (liftReduced m) i) = μ) :
    sourceCoefficient (rawColumnTarget (liftReduced m) i) =
      columnWeight m i * sourceCoefficient (liftReduced μ) := by
  have heq := rawColumnTarget_eq m i
  rw [hμ] at heq
  conv_lhs => rw [heq]
  by_cases hwrap : createsRectangle m i
  · simp only [columnWeight, ite_eq_left hwrap, rectangleProduct,
      mul_comm (sourceCoefficient (liftReduced μ))]
  · simp [columnWeight, hwrap]

theorem sourceTransition_eq_doob (m μ : Reduced k)
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) :
    sourceTransition m μ = doob columnKernel (sourceCoefficient ∘ liftReduced) m μ := by
  classical
  simp only [sourceTransition, doob, columnKernel, Function.comp_apply,
    Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rawCoefficient_eq rectangleProduct m μ i (Finset.mem_filter.mp hi).2]

theorem columnKernel_harmonic (m : Reduced k)
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i))
    (pieri : ∑ i ∈ weakCoverColumns (liftReduced m),
      sourceCoefficient (rawColumnTarget (liftReduced m) i) = sourceCoefficient (liftReduced m)) :
    (∑ μ, columnKernel m μ * sourceCoefficient (liftReduced μ)) =
      sourceCoefficient (liftReduced m) := by
  classical
  calc
    (∑ μ, columnKernel m μ * sourceCoefficient (liftReduced μ)) =
        ∑ μ : Reduced k, ∑ i ∈ projectedColumns m μ,
          sourceCoefficient (rawColumnTarget (liftReduced m) i) := by
      apply Finset.sum_congr rfl
      intro μ _
      rw [columnKernel, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      exact (rawCoefficient_eq rectangleProduct m μ i (Finset.mem_filter.mp hi).2).symm
    _ = ∑ i ∈ weakCoverColumns (liftReduced m),
          sourceCoefficient (rawColumnTarget (liftReduced m) i) :=
      Finset.sum_fiberwise _ (fun i => reduce (rawColumnTarget (liftReduced m) i)) _
    _ = sourceCoefficient (liftReduced m) := pieri

private def rectangleLabelWeight (i j : Fin (k + 1)) : ℚ :=
  if hi : i.val < k then
    if j.val = i.val + 1 then sourceCoefficient (rectangle ⟨i.val, hi⟩) else 1
  else 1

theorem columnKernel_eq_labelledKernel (m μ : Reduced k) :
    columnKernel m μ =
      labelledKernel rectangleLabelWeight (reducedCycle m) (reducedCycle μ) := by
  classical
  unfold columnKernel labelledKernel
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (i.castSucc, (reducedCycle m).symm i.castSucc)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (projectedColumns_iff_labelledMove m μ i).mp hi⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun p : Fin (k + 1) × Fin (k + 1) => p.1.val) hij)
  · rintro ⟨i, j⟩ hij
    have hmove : LabelledMove (reducedCycle m) (reducedCycle μ) i j :=
      (Finset.mem_filter.mp hij).2
    have hi : i.val < k := by
      have hij' := Fin.lt_def.mp hmove.1
      have hj := j.isLt
      omega
    let col : Fin k := ⟨i.val, hi⟩
    have hcol : col.castSucc = i := Fin.ext rfl
    have hj := (reducedCycle m).symm_apply_eq.mpr hmove.2.1.symm
    refine ⟨col, (projectedColumns_iff_labelledMove m μ col).mpr ?_, ?_⟩
    · simpa only [hcol, hj] using hmove
    · rw [hcol, hj]
  · intro i hi
    have move := (projectedColumns_iff_labelledMove m μ i).mp hi
    have wrap := digit_max_iff_of_edge m i _ move.1 move.2.1
    simp only [columnWeight, rectangleLabelWeight, Fin.val_castSucc, dite_eq_left i.isLt,
      wrap, Fin.eta]

theorem sourceTransition_connected
    (rectangleProduct : ∀ (n : Reduced k) (i : Fin k),
      sourceCoefficient (fun j => liftReduced n j + rectangle i j) =
        sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i))
    (positive : ∀ m : Reduced k, 0 < sourceCoefficient (liftReduced m))
    (rectanglePositive : ∀ i : Fin k, 0 < sourceCoefficient (rectangle i))
    (m μ : Reduced k) :
    Relation.ReflTransGen (fun a b => 0 < sourceTransition a b) m μ := by
  classical
  have weightPositive (i j : Fin (k + 1)) : 0 < rectangleLabelWeight i j := by
    unfold rectangleLabelWeight
    split
    · split
      · exact rectanglePositive _
      · exact zero_lt_one
    · exact zero_lt_one
  refine Relation.ReflTransGen.mono ?_ m μ (labelledMove_connected m μ)
  rintro a b ⟨i, j, edge⟩
  rw [sourceTransition_eq_doob a b rectangleProduct, doob,
    columnKernel_eq_labelledKernel a b]
  apply div_pos _ (positive a)
  apply mul_pos _ (positive b)
  unfold labelledKernel
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun label : Fin (k + 1) × Fin (k + 1) =>
      if LabelledMove (reducedCycle a) (reducedCycle b) label.1 label.2
      then rectangleLabelWeight label.1 label.2 else 0)
    (fun label _ => by split; exacts [(weightPositive _ _).le, le_rfl])
    (Finset.mem_univ (i, j))
  rw [ite_eq_left edge] at hle
  exact (weightPositive i j).trans_le hle

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
