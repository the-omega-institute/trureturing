/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/SharedContrastCapacity
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/SharedContrastCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact shared-reference contrast at fixed original marginals and common independently masked histograms. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastTransport

open Matrix
open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastTransport
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
  (Interior Perturbation cellChange rectangle fixed_marginals parameterization readout_cellChange)


section SupportedKernel

variable {M N D : Type} [Fintype M] [Fintype N] [DecidableEq N] [Fintype D]

private theorem rank_on_support (A : Matrix M N ℝ) (f : D → N)
    (zeroOutside : ∀ j, j ∉ Set.range f → A.col j = 0) :
    (A.submatrix id f).rank = A.rank := by
  refine le_antisymm (A.rank_submatrix_le id f) ?_
  rw [A.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_cases h : j ∈ Set.range f
  · obtain ⟨d, rfl⟩ := h
    exact Submodule.subset_span ⟨d, rfl⟩
  · rw [zeroOutside j h]
    exact Submodule.zero_mem _

omit [Fintype M] in
private theorem mulVec_on_support (A : Matrix M N ℝ) (f : D → N) (injective : Function.Injective f)
    (zeroOutside : ∀ j, j ∉ Set.range f → A.col j = 0) (x : N → ℝ) :
    (A.submatrix id f).mulVec (x ∘ f) = A.mulVec x := by
  funext i
  change (∑ d, A i (f d) * x (f d)) = ∑ j, A i j * x j
  rw [← Finset.sum_image (s := Finset.univ) (g := f) (f := fun j => A i j * x j) injective.injOn]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ out
  have h : j ∉ Set.range f := by
    rintro ⟨d,rfl⟩
    exact out (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
  have value : A i j = 0 := congrFun (zeroOutside j h) i
  rw [value, zero_mul]

/-- Restrict a rank-deficient observation to its actually used coordinates. A
single missing rank leaves only the specified direction on that restriction. -/
private theorem supported_kernel_one_direction (A : Matrix M N ℝ) (f : D → N)
    (injective : Function.Injective f) (zeroOutside : ∀ j, j ∉ Set.range f → A.col j = 0)
    (oneDefect : A.rank + 1 = Fintype.card D) (w x : N → ℝ)
    (wNonzero : w ∘ f ≠ 0) (wInvisible : A.mulVec w = 0) (xInvisible : A.mulVec x = 0) :
    ∃ t : ℝ, ∀ d, x (f d) = t * w (f d) := by
  let B := (A.submatrix id f).mulVecLin
  have rankB : Module.finrank ℝ (LinearMap.range B) = A.rank := rank_on_support A f zeroOutside
  have ker_dim : Module.finrank ℝ (LinearMap.ker B) = 1 := by
    have totals := B.finrank_range_add_finrank_ker
    rw [rankB, Module.finrank_fintype_fun_eq_card] at totals
    omega
  have wmem : w ∘ f ∈ LinearMap.ker B := by
    change (A.submatrix id f).mulVec (w ∘ f) = 0
    rw [mulVec_on_support A f injective zeroOutside, wInvisible]
  have xmem : x ∘ f ∈ LinearMap.ker B := by
    change (A.submatrix id f).mulVec (x ∘ f) = 0
    rw [mulVec_on_support A f injective zeroOutside, xInvisible]
  have only : ℝ ∙ (w ∘ f) = LinearMap.ker B :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr wmem) (by
      rw [ker_dim, finrank_span_singleton wNonzero])
  rw [← only] at xmem
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp xmem
  exact ⟨t, fun d => (congrFun ht d).symm⟩

end SupportedKernel

private def signedCell (g : Row) (h : Column) : ℤ :=
  (if positiveCell g h then 1 else 0) - (if negativeCell g h then 1 else 0)

private def signedRectangle (j : Rectangle) : ℤ :=
  (if j = 150 then 1 else 0) - (if j = 151 then 1 else 0) +
    (if j = 163 then 1 else 0) - (if j = 174 then 1 else 0)

private theorem chart_coordinates (x : Perturbation) (r : Interior) :
    cellChange x r.1.succ r.2.succ = x r := by
  classical
  unfold cellChange
  have formula (u : Interior) :
      x u * rectangle u r.1.succ r.2.succ = if u = r then x r else 0 := by
    rcases r with ⟨a,b⟩
    rcases u with ⟨c,d⟩
    by_cases e : a = c <;> by_cases f : b = d <;> simp [rectangle,e,f,eq_comm]
  simp_rw [formula]
  simp

private theorem signed_rows (g : Row) : ∑ h : Column, (signedCell g h : ℝ) = 0 := by
  have z : ∑ h : Column, signedCell g h = 0 := by
    revert g
    decide +kernel
  exact_mod_cast z

private theorem signed_columns (h : Column) : ∑ g : Row, (signedCell g h : ℝ) = 0 := by
  have z : ∑ g : Row, signedCell g h = 0 := by
    revert h
    decide +kernel
  exact_mod_cast z

/-- The observed contrast witness is exactly the signed cyclic movement of six cells. -/
private theorem direction_is_cycle (g : Row) (h : Column) :
    cellChange (fun r => witnessedDirection (rectangleIndex r)) g h = signedCell g h := by
  obtain ⟨x, hx, _⟩ := parameterization (fun g h => (signedCell g h : ℝ)) signed_rows signed_columns
  have coords : x = fun r => witnessedDirection (rectangleIndex r) := by
    funext r
    rw [← chart_coordinates x r, hx]
    have values : signedCell r.1.succ r.2.succ = signedRectangle (rectangleIndex r) := by
      revert r
      decide +kernel
    rw [values]
    push_cast [signedRectangle]
    rfl
  rw [← coords, hx]

private theorem active_injective : Function.Injective rawColumns := by
  decide +kernel

private noncomputable def maskedMatrix : Matrix Cell Rectangle ℝ :=
  (incidence maskedSignature).map (Int.castRingHom ℝ)

private theorem witnessed_is_masked : maskedMatrix.mulVec witnessedDirection = 0 := by
  funext i
  change dotProduct (maskedMatrix.row i) witnessedDirection = 0
  rw [dotProduct_comm]
  exact masked_contrast_witness.1 i

private theorem witness_on_support_not_zero : witnessedDirection ∘ rawColumns ≠ 0 := by
  intro h
  have val := congrFun h (27 : Fin 66)
  change witnessedDirection 150 = 0 at val
  norm_num [witnessedDirection] at val

private theorem zero_outside_support (j : Rectangle) (h : j ∉ Set.range rawColumns) :
    maskedMatrix.col j = 0 := by
  funext i
  change (↑((incidence maskedSignature) i j) : ℝ) = 0
  have notIn : j ∉ activeColumns := by
    intro mem
    obtain ⟨k, _, eq⟩ := Finset.mem_image.mp mem
    exact h ⟨k, eq⟩
  rw [masked_inactive_column_zero i j notIn, Int.cast_zero]

/-- On the rawColumns rectangle coordinates, indistinguishability leaves only one variation. -/
private theorem exact_masked_kernel (x : Rectangle → ℝ) (invisible : maskedMatrix.mulVec x = 0) :
    ∃ t : ℝ, ∀ j ∈ Set.range rawColumns, x j = t * witnessedDirection j := by
  have defect : maskedMatrix.rank + 1 = Fintype.card (Fin 66) := by
    change ((incidence maskedSignature).map (Int.castRingHom ℝ)).rank + 1 = _
    rw [masked_joint_rank, Fintype.card_fin]
  obtain ⟨t, ht⟩ := supported_kernel_one_direction maskedMatrix rawColumns
    active_injective zero_outside_support defect witnessedDirection x witness_on_support_not_zero
    witnessed_is_masked invisible
  exact ⟨t, fun k hk => by
    obtain ⟨d,rfl⟩ := hk
    exact ht d⟩

/-- All unobserved changes have the same signed contrast as their rawColumns cycle. -/
private theorem exact_contrast_change (x : Rectangle → ℝ) (invisible : maskedMatrix.mulVec x = 0) :
    ∃ t : ℝ, (∀ j ∈ Set.range rawColumns, x j = t * witnessedDirection j) ∧
      dotProduct x (fun j => (contrastCoefficient j : ℝ)) = t * (16/5 : ℝ) := by
  obtain ⟨t, active_values⟩ := exact_masked_kernel x invisible
  refine ⟨t, active_values, ?_⟩
  calc
    dotProduct x (fun j => (contrastCoefficient j : ℝ)) =
        dotProduct (fun j => t * witnessedDirection j) (fun j => (contrastCoefficient j : ℝ)) := by
      unfold dotProduct
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases h : j ∈ Set.range rawColumns
      · rw [active_values j h]
      · have notIn : j ∉ activeColumns := by
          intro mem
          obtain ⟨k, _, eq⟩ := Finset.mem_image.mp mem
          exact h ⟨k, eq⟩
        change x j * (contrastCoefficient j : ℝ) = (t * witnessedDirection j) * (contrastCoefficient j : ℝ)
        rw [(zero_on_inactive j).resolve_left notIn, Rat.cast_zero, mul_zero, mul_zero]
    _ = t * dotProduct witnessedDirection (fun j => (contrastCoefficient j : ℝ)) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_assoc _ _ _
    _ = t * (16/5 : ℝ) := by rw [masked_contrast_witness.2]

private def weightRead (w : Table) (P : Table) : ℝ :=
  ∑ g, ∑ h, w g h * P g h

/-- Equal original marginals place the table difference on the existing rectangle chart. -/
private theorem fixed_marginal_difference (P Q : Table)
    (rows : ∀ g, ∑ h, P g h = ∑ h, Q g h)
    (cols : ∀ h, ∑ g, P g h = ∑ g, Q g h) :
    ∃ x, ∀ g h, P g h - Q g h = cellChange x g h := by
  obtain ⟨x, hx, _⟩ := parameterization (fun g h => P g h - Q g h)
    (fun g => by rw [Finset.sum_sub_distrib, rows g, sub_self])
    (fun h => by rw [Finset.sum_sub_distrib, cols h, sub_self])
  exact ⟨x, fun g h => (hx g h).symm⟩

/-- A weight evaluates the table difference on the same chart as the masked histograms. -/
private theorem evaluate_difference (w P Q : Table) (x : Perturbation)
    (chart : ∀ g h, P g h - Q g h = cellChange x g h) :
    weightRead w P - weightRead w Q = ∑ r : Interior,
      (w r.1.succ r.2.succ - w 0 r.2.succ - w r.1.succ 0 + w 0 0) * x r := by
  rw [readout_cellChange]
  unfold weightRead
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_sub, chart g h]

/-- On a row of zero total mass, the three interior values determine the fourth cell. -/
private theorem row_reconstruct (P Q : Column → ℝ)
    (rowP : ∑ h, P h = 0) (rowQ : ∑ h, Q h = 0)
    (inner : ∀ h : Fin 3, P h.succ = Q h.succ) : P = Q := by
  funext h
  refine Fin.cases ?_ inner h
  rw [Fin.sum_univ_succ] at rowP rowQ
  simp_rw [inner] at rowP
  linarith

private def phaseWeight (g : Row) (h : Column) : ℚ :=
  phaseContrast (cellIndex (g,h))

private theorem coefficient_at (g : Fin 63) (h : Fin 3) :
    contrastCoefficient (rectangleIndex (g,h)) =
      phaseWeight g.succ h.succ - phaseWeight 0 h.succ - phaseWeight g.succ 0 + phaseWeight 0 0 := by
  have r : (rectangleIndex (g,h)).val / 3 = g.val := rectangleRow g h
  have c : (rectangleIndex (g,h)).val % 3 = h.val := rectangleColumn g h
  let j := rectangleIndex (g,h)
  have a : (columnCells j).1 = cellIndex (g.succ,h.succ) := by
    apply Fin.ext
    change 4*(j.val/3+1)+(j.val%3+1) = h.val+1+4*(g.val+1)
    rw [r,c]
    omega
  have b : (columnCells j).2.1 = cellIndex (0,h.succ) := by
    apply Fin.ext
    change j.val%3+1 = h.val+1+4*0
    rw [c]
  have d : (columnCells j).2.2 = cellIndex (g.succ,0) := by
    apply Fin.ext
    change 4*(j.val/3+1) = 0+4*(g.val+1)
    rw [r,zero_add]
  change phaseContrast (columnCells j).1 -
    phaseContrast (columnCells j).2.1 -
    phaseContrast (columnCells j).2.2 + phaseContrast 0 = _
  rw [a,b,d]
  rfl

/-- The physical shared-reference mean evaluates through the same rectangle coordinates. -/
private theorem weighted_contrast (x : Perturbation) :
    (∑ g : Row, ∑ h : Column, (phaseWeight g h : ℝ) * cellChange x g h) =
    dotProduct (fun j => x (rectangleIndex.symm j)) (fun j => (contrastCoefficient j : ℝ)) := by
  rw [← readout_cellChange x (fun g h => (phaseWeight g h : ℝ))]
  unfold dotProduct
  let term (j : Rectangle) : ℝ := x (rectangleIndex.symm j) * (contrastCoefficient j : ℝ)
  change _ = ∑ j, term j
  rw [← Equiv.sum_comp rectangleIndex term]
  refine Finset.sum_congr rfl ?_
  rintro ⟨g,h⟩ _
  unfold term
  rw [Equiv.symm_apply_apply, coefficient_at, Rat.cast_add, Rat.cast_sub, Rat.cast_sub, mul_comm]

private noncomputable def classIndicator (i : Cell) : Table := fun g h =>
  if maskedSignature (cellIndex (g,h)) = maskedSignature i
    then 1 else 0

/-- The chart of a same-histogram pair lies in the actual independently masked kernel. -/
private theorem masked_chart_zero (P Q : Table) (x : Perturbation)
    (chart : ∀ g h, P g h - Q g h = cellChange x g h)
    (same : ∀ i, weightRead (classIndicator i) P = weightRead (classIndicator i) Q) :
    maskedMatrix.mulVec (fun j => x (rectangleIndex.symm j)) = 0 := by
  funext i
  have computes := incidence_is_readout maskedSignature x i
  change maskedMatrix.mulVec (fun j => x (rectangleIndex.symm j)) i =
    (∑ g : Row, ∑ h : Column, classIndicator i g h * cellChange x g h) at computes
  have delta := evaluate_difference (classIndicator i) P Q x chart
  rw [readout_cellChange] at delta
  rw [same i, sub_self] at delta
  exact computes.trans delta.symm

private def varyingRows : Fin 3 → Fin 63 := ![50,54,58]

private def activeIndex : Fin 3 → Fin 3 → Fin 66 :=
  ![![27,28,29], ![39,40,41], ![51,52,53]]

private theorem named_rows_present (i j : Fin 3) :
    rawColumns (activeIndex i j) =
      rectangleIndex (varyingRows i,j) := by
  revert i j
  decide +kernel

private noncomputable def W : Table :=
  cellChange (fun r => witnessedDirection (rectangleIndex r))

/-- Equal masked histograms leave only one signed movement on the three relevant rows,
and their shared-reference contrast is 16/5 times its coefficient. -/
private theorem common_histogram_difference (P Q : Table)
    (rows : ∀ g, ∑ h, P g h = ∑ h, Q g h)
    (cols : ∀ h, ∑ g, P g h = ∑ g, Q g h)
    (same : ∀ i, weightRead (classIndicator i) P = weightRead (classIndicator i) Q) :
    ∃ t : ℝ, (∀ (i : Fin 3) (h : Column),
      P (varyingRows i).succ h - Q (varyingRows i).succ h = t * W (varyingRows i).succ h) ∧
    weightRead (fun g h => (phaseWeight g h : ℝ)) P -
      weightRead (fun g h => (phaseWeight g h : ℝ)) Q = t * (16/5 : ℝ) := by
  obtain ⟨x, chart⟩ := fixed_marginal_difference P Q rows cols
  have invisible := masked_chart_zero P Q x chart same
  obtain ⟨t, support, contrast⟩ := exact_contrast_change
    (fun j => x (rectangleIndex.symm j)) invisible
  refine ⟨t, ?_, ?_⟩
  · intro i h
    have inner (j : Fin 3) : cellChange x (varyingRows i).succ j.succ =
        t * W (varyingRows i).succ j.succ := by
      let r := (varyingRows i,j)
      change cellChange x r.1.succ r.2.succ = t * cellChange
        (fun r => witnessedDirection (rectangleIndex r)) r.1.succ r.2.succ
      rw [chart_coordinates x r,
        chart_coordinates _ r]
      have restricted := support (rectangleIndex r) ⟨activeIndex i j, named_rows_present i j⟩
      simpa only [Equiv.symm_apply_apply] using restricted
    have rowL := (fixed_marginals x).1 (varyingRows i).succ
    have rowR : ∑ h : Column, t * W (varyingRows i).succ h = 0 := by
      rw [← Finset.mul_sum]
      exact mul_eq_zero.mpr (Or.inr ((fixed_marginals _).1 _))
    exact (chart _ h).trans (congrFun (row_reconstruct _ _ rowL rowR inner) h)
  · have delta := evaluate_difference
      (fun g h => (phaseWeight g h : ℝ)) P Q x chart
    rw [readout_cellChange x (fun g h => (phaseWeight g h : ℝ))] at delta
    exact delta.trans ((weighted_contrast x).trans contrast)

private noncomputable def direction (t : ℝ) : Perturbation :=
  fun r => t * witnessedDirection (rectangleIndex r)

private theorem direction_one : direction 1 = (fun r => witnessedDirection (rectangleIndex r)) := by
  funext r
  simp [direction]

private theorem cellChange_direction (t : ℝ) (g : Row) (h : Column) :
    cellChange (direction t) g h = t * cellChange (direction 1) g h := by
  unfold cellChange direction
  simp only [one_mul, Finset.mul_sum, mul_assoc]

/-- The constructed pair has exactly the required signed physical difference. -/
private theorem step_chart (P : Table) (t : ℝ) (g : Row) (h : Column) :
    step P t g h - P g h = cellChange (direction t) g h := by
  rw [cellChange_direction, direction_one, direction_is_cycle]
  change P g h + (if positiveCell g h then t else if negativeCell g h then -t else 0) - P g h =
    t * (↑((if positiveCell g h then (1 : ℤ) else 0) - (if negativeCell g h then 1 else 0)) : ℝ)
  by_cases hp : positiveCell g h
  · have hm : ¬ negativeCell g h := fun bad =>
      supports_disjoint g h ⟨hp,bad⟩
    simp [hp, hm]
  · by_cases hm : negativeCell g h <;> simp [hp, hm]

private theorem step_keeps_marginals (P : Table) (t : ℝ) :
    (∀ g : Row, ∑ h, step P t g h = ∑ h, P g h) ∧
    (∀ h : Column, ∑ g, step P t g h = ∑ g, P g h) := by
  refine ⟨?_,?_⟩
  · intro g
    have zero := (fixed_marginals (direction t)).1 g
    simp_rw [← step_chart P t g] at zero
    rw [Finset.sum_sub_distrib] at zero
    exact sub_eq_zero.mp zero
  · intro h
    have zero := (fixed_marginals (direction t)).2 h
    simp_rw [← step_chart P t _ h] at zero
    rw [Finset.sum_sub_distrib] at zero
    exact sub_eq_zero.mp zero

private theorem step_same_histograms (P : Table) (t : ℝ) :
    ∀ i : Cell, weightRead (classIndicator i) (step P t) = weightRead (classIndicator i) P := by
  intro i
  apply sub_eq_zero.mp
  have delta := evaluate_difference (classIndicator i)
    (step P t) P (direction t) (step_chart P t)
  rw [readout_cellChange] at delta
  have masked0 := (witnessed_is_masked)
  have maskedScaled : maskedMatrix.mulVec (fun j => direction t (rectangleIndex.symm j)) = 0 := by
    have coords : (fun j => direction t (rectangleIndex.symm j)) = t • witnessedDirection := by
      funext j
      simp [direction, Pi.smul_apply, smul_eq_mul]
    rw [coords, Matrix.mulVec_smul, masked0]
    exact smul_zero _
  have kernelRead := congrFun maskedScaled i
  have bridge := incidence_is_readout maskedSignature (direction t) i
  change maskedMatrix.mulVec (fun j => direction t (rectangleIndex.symm j)) i =
    (∑ g : Row, ∑ h : Column, classIndicator i g h * cellChange (direction t) g h) at bridge
  exact delta.trans (bridge.symm.trans kernelRead)


private theorem step_contrast (P : Table) (t : ℝ) :
    weightRead (fun g h => (phaseWeight g h : ℝ)) (step P t) -
      weightRead (fun g h => (phaseWeight g h : ℝ)) P = t * (16/5 : ℝ) := by
  let localWeight : Table := fun g h => phaseWeight g h
  have delta := evaluate_difference localWeight
    (step P t) P (direction t) (step_chart P t)
  rw [readout_cellChange (direction t) localWeight] at delta
  have coefficient := weighted_contrast (direction t)
  change (∑ g : Row, ∑ h : Column, localWeight g h * cellChange (direction t) g h) =
    dotProduct (fun j => direction t (rectangleIndex.symm j))
      (fun j => (contrastCoefficient j : ℝ)) at coefficient
  rw [delta, coefficient]
  have scaled : (fun j => direction t (rectangleIndex.symm j)) =
      fun j => t * witnessedDirection j := by
    funext j
    simp only [direction, Equiv.apply_symm_apply]
  rw [scaled, ← masked_contrast_witness.2]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _


abbrev phaseMean (P : Table) : ℝ := weightRead (fun g h => (phaseWeight g h : ℝ)) P
abbrev sameMasked (P Q : Table) : Prop :=
  ∀ i : Cell, weightRead (classIndicator i) P = weightRead (classIndicator i) Q

private theorem step_on_named_rows (P Q : Table) (t : ℝ)
    (delta : ∀ (i : Fin 3) (h : Column),
      Q (varyingRows i).succ h - P (varyingRows i).succ h =
        t * cellChange (direction 1) (varyingRows i).succ h) :
    ∀ (i : Fin 3) (h : Column), step P t (varyingRows i).succ h = Q (varyingRows i).succ h := by
  intro i h
  have actual := step_chart P t (varyingRows i).succ h
  rw [cellChange_direction] at actual
  exact sub_left_injective (actual.trans (delta i h).symm)

private theorem on_reservations (g : Row) (h : Column) :
    positiveCell g h ∨ negativeCell g h → ∃ i : Fin 3, (varyingRows i).succ = g := by
  rintro (plusCell | minusCell)
  · rcases plusCell with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rcases minusCell with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

private theorem exact_anchored_step (P Q : Table) (t : ℝ)
    (rows : ∀ g : Row, ∑ h, Q g h = ∑ h, P g h)
    (cols : ∀ h : Column, ∑ g, Q g h = ∑ g, P g h)
    (same : sameMasked Q P) (read : phaseMean Q - phaseMean P = t * (16/5 : ℝ)) :
    ∀ (i : Fin 3) (h : Column), step P t (varyingRows i).succ h = Q (varyingRows i).succ h := by
  obtain ⟨z, move, contrast⟩ := common_histogram_difference Q P rows cols same
  have same_t : z = t := by
    change phaseMean Q - phaseMean P = z * (16/5 : ℝ) at contrast
    linarith only [read,contrast]
  subst z
  apply step_on_named_rows P Q t
  intro i h
  rw [direction_one]
  exact move i h

set_option maxRecDepth 12000 in
/-- With a fixed starting table, the shared-reference range includes both permitted endpoints. -/
theorem anchored_contrast_closed (p : Row → ℝ) (q : Column → ℝ) (P : Table) (t : ℝ)
    (start : admissible p q P) :
    (∃ Q, admissible p q Q ∧ sameMasked Q P ∧ phaseMean Q - phaseMean P = t * (16/5 : ℝ)) ↔
      -plusMin P ≤ t ∧ t ≤ minusMin P := by
  constructor
  · rintro ⟨Q, finish, same, read⟩
    have agrees := exact_anchored_step P Q t
      (fun g => (finish.2.1 g).trans (start.2.1 g).symm)
      (fun h => (finish.2.2 h).trans (start.2.2 h).symm) same read
    apply (step_nonneg_iff P start.1 t).mp
    intro g h
    by_cases used : positiveCell g h ∨ negativeCell g h
    · obtain ⟨i, rfl⟩ := on_reservations g h used
      rw [agrees i h]
      exact finish.1 _ _
    · have hp : ¬ positiveCell g h := fun c => used (Or.inl c)
      have hm : ¬ negativeCell g h := fun c => used (Or.inr c)
      simpa only [step, ite_eq_right hp, ite_eq_right hm, add_zero] using start.1 g h
  · intro interval
    have move := step_keeps_marginals P t
    exact ⟨step P t,
      ⟨(step_nonneg_iff P start.1 t).mpr interval,
        fun g => (move.1 g).trans (start.2.1 g), fun h => (move.2 h).trans (start.2.2 h)⟩,
      step_same_histograms P t, step_contrast P t⟩


set_option maxRecDepth 12000 in
/-- A strict starting table gives an open interval for strict comparisons. -/
theorem anchored_contrast_open (p : Row → ℝ) (q : Column → ℝ) (P : Table) (t : ℝ)
    (start : admissible p q P) (P_pos : ∀ g h, 0 < P g h) :
    (∃ Q, admissible p q Q ∧ (∀ g h, 0 < Q g h) ∧ sameMasked Q P ∧
      phaseMean Q - phaseMean P = t * (16/5 : ℝ)) ↔ -plusMin P < t ∧ t < minusMin P := by
  constructor
  · rintro ⟨Q, finish, Q_pos, same, read⟩
    have agrees := exact_anchored_step P Q t
      (fun g => (finish.2.1 g).trans (start.2.1 g).symm)
      (fun h => (finish.2.2 h).trans (start.2.2 h).symm) same read
    apply (step_pos_iff P P_pos t).mp
    intro g h
    by_cases used : positiveCell g h ∨ negativeCell g h
    · obtain ⟨i, rfl⟩ := on_reservations g h used
      rw [agrees i h]
      exact Q_pos _ _
    · have hp : ¬ positiveCell g h := fun c => used (Or.inl c)
      have hm : ¬ negativeCell g h := fun c => used (Or.inr c)
      simpa only [step, ite_eq_right hp, ite_eq_right hm, add_zero] using P_pos g h
  · intro interval
    have stepPos := (step_pos_iff P P_pos t).mpr interval
    have move := step_keeps_marginals P t
    exact ⟨step P t, ⟨fun g h => (stepPos g h).le,
      fun g => (move.1 g).trans (start.2.1 g), fun h => (move.2 h).trans (start.2.2 h)⟩,
      stepPos, step_same_histograms P t, step_contrast P t⟩

set_option maxRecDepth 12000 in
/-- In either order, the possible nonnegative gains are exactly the range ending at the marginal bound. -/
private theorem free_contrast_closed (p : Row → ℝ) (q : Column → ℝ) (t : ℝ) (t_nonneg : 0 ≤ t)
    (p_nonneg : ∀ g, 0 ≤ p g) (q_nonneg : ∀ h, 0 ≤ q h)
    (p_total : ∑ g, p g = 1) (q_total : ∑ h, q h = 1) :
    (∃ P Q, admissible p q P ∧ admissible p q Q ∧ sameMasked Q P ∧
      phaseMean Q - phaseMean P = t * (16/5 : ℝ)) ↔ t ≤ budget p q := by
  rw [← movement_attainable p q t t_nonneg p_nonneg q_nonneg p_total q_total]
  constructor
  · rintro ⟨P,Q,start,finish,mask,read⟩
    have interval := (anchored_contrast_closed p q P t start).mp ⟨Q,finish,mask,read⟩
    have move := step_keeps_marginals P t
    exact ⟨P,start,⟨(step_nonneg_iff P start.1 t).mpr interval,
      fun g => (move.1 g).trans (start.2.1 g), fun h => (move.2 h).trans (start.2.2 h)⟩⟩
  · rintro ⟨P,start,finish⟩
    exact ⟨P,step P t,start,finish,step_same_histograms P t,step_contrast P t⟩

set_option maxRecDepth 12000 in
/-- Strictly positive pairs realize all gains below the marginal bound, with a strict endpoint. -/
private theorem free_contrast_open (p : Row → ℝ) (q : Column → ℝ) (t : ℝ) (t_nonneg : 0 ≤ t)
    (p_pos : ∀ g, 0 < p g) (q_pos : ∀ h, 0 < q h)
    (p_total : ∑ g, p g = 1) (q_total : ∑ h, q h = 1) :
    (∃ P Q, admissible p q P ∧ admissible p q Q ∧ (∀ g h, 0 < P g h) ∧
      (∀ g h, 0 < Q g h) ∧ sameMasked Q P ∧ phaseMean Q - phaseMean P = t * (16/5 : ℝ)) ↔
      t < budget p q := by
  rw [← strict_movement_attainable p q t t_nonneg p_pos q_pos p_total q_total]
  constructor
  · rintro ⟨P,Q,start,finish,P_pos,Q_pos,mask,read⟩
    have interval := (anchored_contrast_open p q P t start P_pos).mp ⟨Q,finish,Q_pos,mask,read⟩
    have move := step_keeps_marginals P t
    have stepPos := (step_pos_iff P P_pos t).mpr interval
    exact ⟨P,start,⟨fun g h => (stepPos g h).le,
      fun g => (move.1 g).trans (start.2.1 g), fun h => (move.2 h).trans (start.2.2 h)⟩,P_pos,stepPos⟩
  · rintro ⟨P,start,finish,P_pos,stepPos⟩
    exact ⟨P,step P t,start,finish,P_pos,stepPos,step_same_histograms P t,step_contrast P t⟩


def absoluteGainSet (p : Row → ℝ) (q : Column → ℝ) : Set ℝ :=
  {value | ∃ P Q, admissible p q P ∧ admissible p q Q ∧ sameMasked Q P ∧
    value = |phaseMean Q - phaseMean P|}

def strictAbsoluteGainSet (p : Row → ℝ) (q : Column → ℝ) : Set ℝ :=
  {value | ∃ P Q, admissible p q P ∧ admissible p q Q ∧ (∀ g h, 0 < P g h) ∧
    (∀ g h, 0 < Q g h) ∧ sameMasked Q P ∧ value = |phaseMean Q - phaseMean P|}

set_option maxRecDepth 12000 in
/-- The absolute gain set for nonnegative tables has both endpoints. -/
private theorem absolute_gain_closed (p : Row → ℝ) (q : Column → ℝ)
    (p_nonneg : ∀ g, 0 ≤ p g) (q_nonneg : ∀ h, 0 ≤ q h)
    (p_total : ∑ g, p g = 1) (q_total : ∑ h, q h = 1) :
    absoluteGainSet p q = Set.Icc 0 (budget p q * (16/5 : ℝ)) := by
  ext value
  let t := value / (16/5 : ℝ)
  have scale : t * (16/5 : ℝ) = value := by dsimp [t]; ring
  constructor
  · rintro ⟨P,Q,start,finish,mask,read⟩
    have value_nonneg : 0 ≤ value := read ▸ abs_nonneg _
    have t_nonneg : 0 ≤ t := div_nonneg value_nonneg (by norm_num)
    have witnesses : ∃ P Q, admissible p q P ∧ admissible p q Q ∧ sameMasked Q P ∧
        phaseMean Q - phaseMean P = t * (16/5 : ℝ) := by
      rw [scale,read]
      by_cases sign : 0 ≤ phaseMean Q - phaseMean P
      · exact ⟨P,Q,start,finish,mask,(abs_of_nonneg sign).symm⟩
      · refine ⟨Q,P,finish,start,fun i => (mask i).symm,?_⟩
        rw [abs_of_neg (lt_of_not_ge sign)]
        ring
    have upper := (free_contrast_closed p q t t_nonneg p_nonneg q_nonneg p_total q_total).mp witnesses
    exact ⟨value_nonneg, by rw [← scale]; exact mul_le_mul_of_nonneg_right upper (by norm_num)⟩
  · intro range
    have t_nonneg : 0 ≤ t := div_nonneg range.1 (by norm_num)
    have bound : t ≤ budget p q := by
      apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 16/5)
      rw [scale]
      exact range.2
    obtain ⟨P,Q,start,finish,mask,read⟩ :=
      (free_contrast_closed p q t t_nonneg p_nonneg q_nonneg p_total q_total).mpr bound
    exact ⟨P,Q,start,finish,mask,by rw [read,scale,abs_of_nonneg range.1]⟩

set_option maxRecDepth 12000 in
/-- Positive tables attain every nonnegative absolute gain strictly below the boundary. -/
private theorem absolute_gain_open (p : Row → ℝ) (q : Column → ℝ)
    (p_pos : ∀ g, 0 < p g) (q_pos : ∀ h, 0 < q h)
    (p_total : ∑ g, p g = 1) (q_total : ∑ h, q h = 1) :
    strictAbsoluteGainSet p q = Set.Ico 0 (budget p q * (16/5 : ℝ)) := by
  ext value
  let t := value / (16/5 : ℝ)
  have scale : t * (16/5 : ℝ) = value := by dsimp [t]; ring
  constructor
  · rintro ⟨P,Q,start,finish,P_pos,Q_pos,mask,read⟩
    have value_nonneg : 0 ≤ value := read ▸ abs_nonneg _
    have t_nonneg : 0 ≤ t := div_nonneg value_nonneg (by norm_num)
    have witnesses : ∃ P Q, admissible p q P ∧ admissible p q Q ∧ (∀ g h, 0 < P g h) ∧
        (∀ g h, 0 < Q g h) ∧ sameMasked Q P ∧ phaseMean Q - phaseMean P = t * (16/5 : ℝ) := by
      rw [scale,read]
      by_cases sign : 0 ≤ phaseMean Q - phaseMean P
      · exact ⟨P,Q,start,finish,P_pos,Q_pos,mask,(abs_of_nonneg sign).symm⟩
      · refine ⟨Q,P,finish,start,Q_pos,P_pos,fun i => (mask i).symm,?_⟩
        rw [abs_of_neg (lt_of_not_ge sign)]
        ring
    have upper := (free_contrast_open p q t t_nonneg p_pos q_pos p_total q_total).mp witnesses
    exact ⟨value_nonneg, by rw [← scale]; exact mul_lt_mul_of_pos_right upper (by norm_num)⟩
  · intro range
    have t_nonneg : 0 ≤ t := div_nonneg range.1 (by norm_num)
    have bound : t < budget p q := by
      apply lt_of_mul_lt_mul_right _ (by norm_num : (0:ℝ) ≤ 16/5)
      rw [scale]
      exact range.2
    obtain ⟨P,Q,start,finish,P_pos,Q_pos,mask,read⟩ :=
      (free_contrast_open p q t t_nonneg p_pos q_pos p_total q_total).mpr bound
    exact ⟨P,Q,start,finish,P_pos,Q_pos,mask,by rw [read,scale,abs_of_nonneg range.1]⟩

/-- The common endpoint is the actual attained maximum in the closed experiment. -/
theorem contrast_maximum (p : Row → ℝ) (q : Column → ℝ)
    (p_nonneg : ∀ g, 0 ≤ p g) (q_nonneg : ∀ h, 0 ≤ q h)
    (p_total : ∑ g, p g = 1) (q_total : ∑ h, q h = 1) :
    IsGreatest (absoluteGainSet p q) (budget p q * (16/5 : ℝ)) := by
  rw [absolute_gain_closed p q p_nonneg q_nonneg p_total q_total]
  apply isGreatest_Icc
  apply mul_nonneg _ (by norm_num)
  unfold budget
  simp only [le_min_iff]
  exact ⟨p_nonneg _,p_nonneg _,p_nonneg _,q_nonneg _,q_nonneg _,q_nonneg _⟩

/-- For strict tables the same value is an unattained supremum. -/
theorem contrast_strict_supremum (p : Row → ℝ) (q : Column → ℝ)
    (p_pos : ∀ g, 0 < p g) (q_pos : ∀ h, 0 < q h)
    (p_total : ∑ g, p g = 1) (q_total : ∑ h, q h = 1) :
    IsLUB (strictAbsoluteGainSet p q) (budget p q * (16/5 : ℝ)) ∧
      budget p q * (16/5 : ℝ) ∉ strictAbsoluteGainSet p q := by
  rw [absolute_gain_open p q p_pos q_pos p_total q_total]
  have capacityPositive : 0 < budget p q := by
    unfold budget
    simp only [lt_min_iff]
    exact ⟨p_pos _,p_pos _,p_pos _,q_pos _,q_pos _,q_pos _⟩
  refine ⟨isLUB_Ico (mul_pos capacityPositive (by norm_num)), ?_⟩
  simp

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity
