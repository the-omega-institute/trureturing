/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteSections/WrappedCrossings
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Wrapped block crossings differ from truncated crossings only in the wrapped rows. -/

import D5.S3.Quantum.Analysis.TraceClass.IsometricTransport
import D5.S3.Quantum.Analysis.TraceClass.FiniteBlocks
import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries

/-! Wrapped block crossings differ from truncated crossings only in the wrapped rows. -/

section

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
open TraceClassFiniteBlocks D5.S3.Quantum.Analysis.TraceClass

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype ι] [DecidableEq ι]

private theorem insertion_eq_single (i : ι) (x : E) :
    (insertion i x : Blocks ι E) = PiLp.single 2 i x := by
  apply ext_inner_right ℂ
  intro y
  rw [insertion, ContinuousLinearMap.adjoint_inner_left]
  rw [PiLp.inner_apply, Fintype.sum_eq_single i]
  · simp [coordinate]
  · intro j hji
    simp [hji]

def blockInsertion (i : ι) : E →ₗᵢ[ℂ] Blocks ι E where
  toLinearMap := (insertion i).toLinearMap
  norm_map' x := by
    change ‖insertion i x‖ = ‖x‖
    rw [insertion_eq_single, PiLp.norm_single]

def blockCorner (T : E →L[ℂ] E) (i j : ι) : Blocks ι E →L[ℂ] Blocks ι E :=
  (insertion i).comp (T.comp (coordinate j))

private theorem blockCorner_diagonal (T : E →L[ℂ] E) (i : ι) :
    blockCorner T i i = isometricSandwich (blockInsertion i) T := by
  have h₁ : (blockInsertion i).toContinuousLinearMap = (insertion i : E →L[ℂ] Blocks ι E) := by
    ext x
    rfl
  rw [isometricSandwich, h₁, insertion, adjoint_adjoint]
  rfl

private theorem blockCorner_move_right (T : E →L[ℂ] E) (i j : ι) :
    blockCorner T i j = blockCorner T i i *
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (Equiv.swap i j)).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext1 x
  have h (y : Blocks ι E) :
      coordinate i ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (Equiv.swap i j)) y) =
        coordinate j y := by
    change y ((Equiv.swap i j).symm i) = y j
    simp
  change insertion i (T (coordinate j x)) =
    insertion i (T (coordinate i ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (Equiv.swap i j)) x)))
  rw [h]

theorem blockCorner_trace_norm_le (T : E →L[ℂ] E) (hT : IsTraceClass T) (i j : ι) :
    ∃ h : IsTraceClass (blockCorner T i j), traceNorm (blockCorner T i j) h ≤ traceNorm T hT := by
  have hd := isometricSandwich_traceNorm (blockInsertion i) T hT
  rw [← blockCorner_diagonal] at hd
  obtain ⟨hd, heq⟩ := hd
  let U := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (Equiv.swap i j)).toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (Equiv.swap i j)) x‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
  have hC : blockCorner T i j = 1 * blockCorner T i i * U := by
    rw [one_mul, blockCorner_move_right]
  rw [hC]
  refine ⟨isTraceClass_mul_mul hd, ?_⟩
  calc
    _ ≤ ‖(1 : Blocks ι E →L[ℂ] Blocks ι E)‖ *
        traceNorm (blockCorner T i i) hd * ‖U‖ := traceNorm_mul_mul_le hd _
    _ ≤ 1 * traceNorm (blockCorner T i i) hd * 1 := by
      have hnonneg := traceNorm_nonneg (blockCorner T i i) hd
      exact mul_le_mul (mul_le_mul_of_nonneg_right norm_id_le hnonneg) hU (norm_nonneg _)
        (by simpa only [one_mul] using hnonneg)
    _ = _ := by rw [one_mul, mul_one, heq]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Finset
open TraceClassFiniteBlocks ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def wrappedRows (N m : ℕ) : Finset (Fin N) :=
  univ.filter fun i : Fin N => N ≤ i.val + m

private theorem wrappedRows_card_le (N m : ℕ) : (wrappedRows N m).card ≤ min N m := by
  apply le_min
  · simpa [wrappedRows] using card_le_card (filter_subset (fun i : Fin N => N ≤ i.val + m) univ)
  · let F (i : {j // j ∈ wrappedRows N m}) : Fin m :=
      ⟨N - 1 - i.val.val, by
        have h := (mem_filter.mp i.property).2
        have hi := i.val.isLt
        omega⟩
    have hF : Function.Injective F := by
      intro i j h
      have hval : N - 1 - i.val.val = N - 1 - j.val.val := congrArg Fin.val h
      have hi := i.val.isLt
      have hj := j.val.isLt
      apply Subtype.ext
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective F hF

private def cyclicColumn {N : ℕ} (i : Fin N) (m : ℕ) : Fin N :=
  ⟨(i.val + m) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def crossingCornerTrace (T : TraceClass E) {N : ℕ} (i j : Fin N) :
    TraceClass (Blocks (Fin N) E) :=
  TraceClass.ofOperator (blockCorner T.1 i j)
    (blockCorner_trace_norm_le T.1 (TraceClass.isTraceClass_coe T) i j).choose

def cyclicCellCrossing (T : TraceClass E) (N m : ℕ) : TraceClass (Blocks (Fin N) E) :=
  ∑ i : Fin N, crossingCornerTrace T i (cyclicColumn i m)

def truncatedCellCrossing (T : TraceClass E) (N m : ℕ) : TraceClass (Blocks (Fin N) E) :=
  ∑ i ∈ univ.filter (fun i : Fin N => i.val + m < N), crossingCornerTrace T i (cyclicColumn i m)

private theorem cell_crossing_split (T : TraceClass E) (N m : ℕ) :
    cyclicCellCrossing T N m - truncatedCellCrossing T N m =
      ∑ i ∈ wrappedRows N m, crossingCornerTrace T i (cyclicColumn i m) := by
  unfold cyclicCellCrossing truncatedCellCrossing wrappedRows
  have hsum := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin N)))
    (p := fun i : Fin N => i.val + m < N) (fun i => crossingCornerTrace T i (cyclicColumn i m))
  simp only [not_lt] at hsum
  rw [← hsum, add_sub_cancel_left]

theorem cyclicCellCrossing_sub_truncated_norm_le (T : TraceClass E) (N m : ℕ) :
    ‖cyclicCellCrossing T N m - truncatedCellCrossing T N m‖ ≤
      (min N m : ℕ) * ‖T‖ := by
  rw [cell_crossing_split]
  calc
    _ ≤ ∑ i ∈ wrappedRows N m, ‖crossingCornerTrace T i (cyclicColumn i m)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ wrappedRows N m, ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact (blockCorner_trace_norm_le T.1 (TraceClass.isTraceClass_coe T) i
        (cyclicColumn i m)).choose_spec
    _ = (wrappedRows N m).card * ‖T‖ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast wrappedRows_card_le N m) (norm_nonneg T)


private theorem coordinate_insertion_local {N : ℕ} (i j : Fin N) (x : E) :
    coordinate i (insertion j x) = if i = j then x else 0 := by
  have h : (insertion j x : Blocks (Fin N) E) = PiLp.single 2 j x := by
    apply ext_inner_right ℂ
    intro y
    rw [insertion, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fintype.sum_eq_single j]
    · simp [coordinate]
    · intro k hkj
      simp [hkj]
  rw [h]
  by_cases hij : i = j
  · subst j
    simp [coordinate]
  · simp [coordinate, hij]

theorem cyclicCellCrossing_apply (T : TraceClass E) (N m : ℕ)
    (x : Blocks (Fin N) E) (i : Fin N) :
    (cyclicCellCrossing T N m).val x i =
      T.val (x ⟨(i.val+m)%N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  let F := QuantumLogEnergy.operatorCLM (H := Blocks (Fin N) E)
  change coordinate i (F (cyclicCellCrossing T N m) x) = _
  unfold cyclicCellCrossing
  rw [map_sum, ContinuousLinearMap.sum_apply, map_sum]
  simp only [show ∀ j : Fin N, F (crossingCornerTrace T j (cyclicColumn j m)) x =
    insertion j (T.val (coordinate (cyclicColumn j m) x)) from fun _ => rfl,
    coordinate_insertion_local]
  rw [Fintype.sum_eq_single i]
  · simp only [if_pos rfl]
    rfl
  · intro j hj
    simp [Ne.symm hj]



private theorem blockCorner_entry {N : ℕ} (T : E →L[ℂ] E)
    (r c i j : Fin N) (v : E) :
    coordinate i (blockCorner T r c (insertion j v)) =
      if i = r ∧ c = j then T v else 0 := by
  unfold blockCorner
  simp only [ContinuousLinearMap.comp_apply, coordinate_insertion_local]
  by_cases hir : i = r <;> by_cases hcj : c = j <;> simp [hir,hcj]

/-- A truncated shift has just one nonzero block in each occupied row. -/
theorem truncatedCellCrossing_entry (T : TraceClass E) {N m : ℕ}
    (i j : Fin N) (v : E) :
    coordinate i ((truncatedCellCrossing T N m).val (insertion j v)) =
      if i.val + m = j.val then T.val v else 0 := by
  classical
  let C := QuantumLogEnergy.operatorCLM (H := Blocks (Fin N) E)
  let S := univ.filter (fun r : Fin N => r.val + m < N)
  let a (r : Fin N) := crossingCornerTrace T r (cyclicColumn r m)
  change coordinate i (C (∑ r ∈ S, a r) (insertion j v)) =
    if i.val + m = j.val then T.val v else 0
  rw [map_sum, _root_.sum_apply, map_sum]
  have hterm (r : Fin N) : coordinate i ((C (a r)) (insertion j v)) =
      if i = r ∧ cyclicColumn r m = j then T.val v else 0 :=
    blockCorner_entry T.val r (cyclicColumn r m) i j v
  simp_rw [hterm]
  by_cases hi : i.val + m < N
  · rw [Finset.sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
    · have hval : cyclicColumn i m = j ↔ i.val + m = j.val := by
        rw [Fin.ext_iff]
        change (i.val + m) % N = j.val ↔ _
        rw [Nat.mod_eq_of_lt hi]
      simp [hval]
    · intro r _ hr
      simp [Ne.symm hr]
  · have hm : ¬ i.val + m = j.val := fun h => hi (h ▸ j.isLt)
    rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro r hr
    have hn : i ≠ r := by
      intro he
      subst r
      exact hi (mem_filter.mp hr).2
    simp [hn]

end
end D5.S3.Quantum.Analysis.Hankel

end
