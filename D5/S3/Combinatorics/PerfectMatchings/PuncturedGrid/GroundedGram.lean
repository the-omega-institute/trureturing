/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Squared grounded incidence minors sum to a punctured-grid determinant. -/

import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.GridEncoding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Dist
import D5.S3.Quantum.Schatten.CompoundMatrices
import Mathlib.Data.Fintype.EquivFin

namespace ByunGroundedGram

open ByunGridEncoding
open scoped BigOperators Matrix

variable {p q : ℕ}

abbrev LiveFace (z : FaceCell p q) := {f : FaceCell p q // f ≠ z}

/-- The first and second dual endpoints have signs +1 and −1.
The exterior and the deleted face have no columns. -/
def groundedIncidence (z : FaceCell p q) : Matrix (Black p q) (LiveFace z) ℤ :=
  Matrix.of fun b f =>
    (if (dualEnds b).1 = some f.val then 1 else 0) -
    (if (dualEnds b).2 = some f.val then 1 else 0)

/-- Manhattan distance one in the p × q face coordinates. -/
def FaceAdjacent (f g : FaceCell p q) : Prop :=
  Nat.dist f.1.val g.1.val + Nat.dist f.2.val g.2.val = 1

instance (f g : FaceCell p q) : Decidable (FaceAdjacent f g) := by
  unfold FaceAdjacent
  infer_instance

def puncturedGrid (z : FaceCell p q) : SimpleGraph (LiveFace z) where
  Adj f g := FaceAdjacent f.val g.val
  symm.symm f g h := by
    change FaceAdjacent f.val g.val at h
    simpa only [FaceAdjacent, Nat.dist_comm g.val.1.val f.val.1.val,
      Nat.dist_comm g.val.2.val f.val.2.val] using h
  loopless.irrefl f := by
    simp [FaceAdjacent]

instance (z : FaceCell p q) : DecidableRel (puncturedGrid z).Adj :=
  fun f g => inferInstanceAs (Decidable (FaceAdjacent f.val g.val))

variable {z : FaceCell p q}

private def SideIncident (b : Black p q) (f : LiveFace z) : Prop :=
  (dualEnds b).1 = some f.val ∨ (dualEnds b).2 = some f.val

private instance (b : Black p q) (f : LiveFace z) : Decidable (SideIncident b f) := by
  unfold SideIncident
  infer_instance

private theorem side_inl_iff (i : Fin (p + 1)) (j : Fin q) (f : LiveFace z) :
    SideIncident (.inl (i, j)) f ↔
      j.val = f.val.2.val ∧ (i.val = f.val.1.val ∨ i.val = f.val.1.val + 1) := by
  have h := adjacent_iff_tailIncident (z := z) (Sum.inl (i, j)) (Sum.inr f)
  change Adjacent (blackCoord (Sum.inl (i, j))) (faceCell f.val) ↔
    SideIncident (.inl (i, j)) f at h
  rw [← h]
  change
    ((2 * i.val = 2 * f.val.1.val + 1 ∧
        ((2 * j.val + 1) + 1 = 2 * f.val.2.val + 1 ∨
          (2 * f.val.2.val + 1) + 1 = 2 * j.val + 1)) ∨
      (2 * j.val + 1 = 2 * f.val.2.val + 1 ∧
        (2 * i.val + 1 = 2 * f.val.1.val + 1 ∨
          (2 * f.val.1.val + 1) + 1 = 2 * i.val))) ↔ _
  omega

private theorem side_inr_iff (i : Fin p) (j : Fin (q + 1)) (f : LiveFace z) :
    SideIncident (.inr (i, j)) f ↔
      i.val = f.val.1.val ∧ (j.val = f.val.2.val ∨ j.val = f.val.2.val + 1) := by
  have h := adjacent_iff_tailIncident (z := z) (Sum.inr (i, j)) (Sum.inr f)
  change Adjacent (blackCoord (Sum.inr (i, j))) (faceCell f.val) ↔
    SideIncident (.inr (i, j)) f at h
  rw [← h]
  change
    ((2 * i.val + 1 = 2 * f.val.1.val + 1 ∧
        (2 * j.val + 1 = 2 * f.val.2.val + 1 ∨
          (2 * f.val.2.val + 1) + 1 = 2 * j.val)) ∨
      (2 * j.val = 2 * f.val.2.val + 1 ∧
        ((2 * i.val + 1) + 1 = 2 * f.val.1.val + 1 ∨
          (2 * f.val.1.val + 1) + 1 = 2 * i.val + 1))) ↔ _
  omega

/-- The four physical labels use the two bounding rows and the two bounding
columns, even when both edges in a direction meet the exterior. -/
private def physicalSides (f : FaceCell p q) : Finset (Black p q) :=
  {Sum.inl (f.1.castSucc, f.2), Sum.inl (f.1.succ, f.2),
    Sum.inr (f.1, f.2.castSucc), Sum.inr (f.1, f.2.succ)}

private theorem mem_physicalSides_iff (b : Black p q) (f : LiveFace z) :
    b ∈ physicalSides f.val ↔ SideIncident b f := by
  rcases b with ⟨i, j⟩ | ⟨i, j⟩
  · simp only [physicalSides, Finset.mem_insert, Finset.mem_singleton,
      Sum.inl.injEq, reduceCtorEq, or_false, Prod.ext_iff, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, side_inl_iff]; omega
  · simp only [physicalSides, Finset.mem_insert, Finset.mem_singleton,
      Sum.inr.injEq, reduceCtorEq, false_or, Prod.ext_iff, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, side_inr_iff]; omega

private theorem physicalSides_card (f : FaceCell p q) : (physicalSides f).card = 4 := by
  have hr : f.1.castSucc ≠ f.1.succ := by
    intro h
    have hv : f.1.val = f.1.val + 1 := congrArg Fin.val h
    omega
  have hc : f.2.castSucc ≠ f.2.succ := by
    intro h
    have hv : f.2.val = f.2.val + 1 := congrArg Fin.val h
    omega
  have h₁ : (Sum.inl (f.1.castSucc, f.2) : Black p q) ∉
      ({Sum.inl (f.1.succ, f.2), Sum.inr (f.1, f.2.castSucc),
        Sum.inr (f.1, f.2.succ)} : Finset (Black p q)) := by
    simp [hr]
  have h₂ : (Sum.inl (f.1.succ, f.2) : Black p q) ∉
      ({Sum.inr (f.1, f.2.castSucc), Sum.inr (f.1, f.2.succ)} : Finset (Black p q)) := by
    simp
  have h₃ : (Sum.inr (f.1, f.2.castSucc) : Black p q) ∉
      ({Sum.inr (f.1, f.2.succ)} : Finset (Black p q)) := by
    simp [hc]
  rw [physicalSides, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₃, Finset.card_singleton]

private theorem incidence_square (b : Black p q) (f : LiveFace z) :
    groundedIncidence z b f * groundedIncidence z b f =
      if SideIncident b f then 1 else 0 := by
  by_cases hl : (dualEnds b).1 = some f.val <;> by_cases hr : (dualEnds b).2 = some f.val
  · exact (dualEnds_ne z b (hl.trans hr.symm)).elim
  all_goals simp [groundedIncidence, SideIncident, hl, hr]

private theorem groundedGram_diagonal (f : LiveFace z) :
    ((groundedIncidence z)ᵀ * groundedIncidence z) f f = 4 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence_square]
  rw [← Finset.natCast_card_filter]
  have h : Finset.univ.filter (fun b => SideIncident b f) = physicalSides f.val := by
    refine Finset.ext fun b => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_physicalSides_iff]
  simp [h, physicalSides_card]

private theorem faceAdjacent_iff (f g : FaceCell p q) :
    FaceAdjacent f g ↔
      (f.1.val = g.1.val ∧ (f.2.val + 1 = g.2.val ∨ g.2.val + 1 = f.2.val)) ∨
      (f.2.val = g.2.val ∧ (f.1.val + 1 = g.1.val ∨ g.1.val + 1 = f.1.val)) := by
  unfold FaceAdjacent Nat.dist
  omega

private theorem adjacent_of_sharedSide {f g : LiveFace z} (hne : f ≠ g)
    (b : Black p q) (hf : SideIncident b f) (hg : SideIncident b g) :
    FaceAdjacent f.val g.val := by
  have hneCoords : ¬ (f.val.1.val = g.val.1.val ∧ f.val.2.val = g.val.2.val) :=
    fun h => hne (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
  rw [faceAdjacent_iff]
  rcases b with ⟨i, j⟩ | ⟨i, j⟩
  · rw [side_inl_iff] at hf hg
    omega
  · rw [side_inr_iff] at hf hg
    omega

private theorem sharedSide_of_rowStep {f g : LiveFace z}
    (hr : f.val.1.val + 1 = g.val.1.val) (hc : f.val.2.val = g.val.2.val) :
    ∃! b : Black p q, SideIncident b f ∧ SideIncident b g := by
  refine ⟨Sum.inl (g.val.1.castSucc, g.val.2), ⟨?_, ?_⟩, ?_⟩
  · exact (side_inl_iff _ _ _).mpr ⟨hc.symm, Or.inr hr.symm⟩
  · exact (side_inl_iff _ _ _).mpr ⟨rfl, Or.inl rfl⟩
  · rintro (⟨i, j⟩ | ⟨i, j⟩) ⟨hf, hg⟩
    · rw [side_inl_iff] at hf hg
      have hi : i.val = g.val.1.val := by omega
      exact congrArg Sum.inl (Prod.ext (Fin.ext hi) (Fin.ext hg.1))
    · rw [side_inr_iff] at hf hg
      exfalso
      omega

private theorem sharedSide_of_colStep {f g : LiveFace z}
    (hc : f.val.2.val + 1 = g.val.2.val) (hr : f.val.1.val = g.val.1.val) :
    ∃! b : Black p q, SideIncident b f ∧ SideIncident b g := by
  refine ⟨Sum.inr (g.val.1, g.val.2.castSucc), ⟨?_, ?_⟩, ?_⟩
  · exact (side_inr_iff _ _ _).mpr ⟨hr.symm, Or.inr hc.symm⟩
  · exact (side_inr_iff _ _ _).mpr ⟨rfl, Or.inl rfl⟩
  · rintro (⟨i, j⟩ | ⟨i, j⟩) ⟨hf, hg⟩
    · rw [side_inl_iff] at hf hg
      exfalso
      omega
    · rw [side_inr_iff] at hf hg
      have hj : j.val = g.val.2.val := by omega
      exact congrArg Sum.inr (Prod.ext (Fin.ext hg.1) (Fin.ext hj))

private theorem sharedSide_symm {f g : LiveFace z}
    (h : ∃! b : Black p q, SideIncident b f ∧ SideIncident b g) :
    ∃! b : Black p q, SideIncident b g ∧ SideIncident b f := by
  obtain ⟨b, hb, huniq⟩ := h
  exact ⟨b, ⟨hb.2, hb.1⟩, fun b' hb' => huniq b' ⟨hb'.2, hb'.1⟩⟩

/-- Two distinct bounded faces share exactly one label when they are adjacent. -/
private theorem existsUnique_sharedSide_iff {f g : LiveFace z} (hne : f ≠ g) :
    (∃! b : Black p q, SideIncident b f ∧ SideIncident b g) ↔ FaceAdjacent f.val g.val := by
  constructor
  · rintro ⟨b, ⟨hf, hg⟩, _⟩
    exact adjacent_of_sharedSide hne b hf hg
  · rw [faceAdjacent_iff]
    rintro (⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩)
    · exact sharedSide_of_colStep hc hr
    · exact sharedSide_symm (sharedSide_of_colStep hc hr.symm)
    · exact sharedSide_of_rowStep hr hc
    · exact sharedSide_symm (sharedSide_of_rowStep hr hc.symm)

private theorem incidence_mul_of_sharedSide {b : Black p q} {f g : LiveFace z}
    (hne : f ≠ g) (hf : SideIncident b f) (hg : SideIncident b g) :
    groundedIncidence z b f * groundedIncidence z b g = -1 := by
  have hval : f.val ≠ g.val := fun h => hne (Subtype.ext h)
  have hfaces : some f.val ≠ some g.val := fun h => hval (Option.some.inj h)
  unfold SideIncident at hf hg
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact (hfaces (hf.symm.trans hg)).elim
  · simp [groundedIncidence, hf, hg, hval, Ne.symm hval]
  · simp [groundedIncidence, hf, hg, hval, Ne.symm hval]
  · exact (hfaces (hf.symm.trans hg)).elim

private theorem incidence_eq_zero_of_not_side {b : Black p q} {f : LiveFace z}
    (h : ¬ SideIncident b f) : groundedIncidence z b f = 0 := by
  have hl : (dualEnds b).1 ≠ some f.val := fun he => h (Or.inl he)
  have hr : (dualEnds b).2 ≠ some f.val := fun he => h (Or.inr he)
  simp [groundedIncidence, hl, hr]

private theorem incidence_mul_of_not_sharedSide {b : Black p q} {f g : LiveFace z}
    (h : ¬ (SideIncident b f ∧ SideIncident b g)) :
    groundedIncidence z b f * groundedIncidence z b g = 0 := by
  by_cases hf : SideIncident b f
  · have hg : ¬ SideIncident b g := fun hg => h ⟨hf, hg⟩
    rw [incidence_eq_zero_of_not_side hg, mul_zero]
  · rw [incidence_eq_zero_of_not_side hf, zero_mul]

private theorem groundedGram_offDiagonal {f g : LiveFace z} (hne : f ≠ g) :
    ((groundedIncidence z)ᵀ * groundedIncidence z) f g =
      if FaceAdjacent f.val g.val then -1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases ha : FaceAdjacent f.val g.val
  · rw [ite_eq_left ha]
    obtain ⟨b, ⟨hf, hg⟩, huniq⟩ := (existsUnique_sharedSide_iff hne).mpr ha
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · exact incidence_mul_of_sharedSide hne hf hg
    · intro b' _ hne'
      exact incidence_mul_of_not_sharedSide (fun hb' => hne' (huniq b' hb'))
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro b _
    exact incidence_mul_of_not_sharedSide (fun h => ha (adjacent_of_sharedSide hne b h.1 h.2))

private theorem groundedGram_eq (z : FaceCell p q) :
    (groundedIncidence z)ᵀ * groundedIncidence z =
      (4 : ℤ) • (1 : Matrix (LiveFace z) (LiveFace z) ℤ) - (puncturedGrid z).adjMatrix ℤ := by
  refine Matrix.ext fun f g => ?_
  have hAdj (f g : LiveFace z) :
      (puncturedGrid z).adjMatrix ℤ f g = if FaceAdjacent f.val g.val then 1 else 0 := rfl
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hAdj]
  by_cases h : f = g
  · subst g
    rw [groundedGram_diagonal]
    simp [FaceAdjacent]
  · rw [groundedGram_offDiagonal h]
    by_cases ha : FaceAdjacent f.val g.val <;> simp [h, ha]

end ByunGroundedGram

namespace ByunGramCauchyBinet

open ByunGridEncoding ByunGroundedGram
open scoped BigOperators Matrix

variable {p q : ℕ}

/-- The black label sets with one row per surviving face. -/
abbrev SquareLabels (z : FaceCell p q) :=
  {S : Finset (Black p q) // S.card = Fintype.card (LiveFace z)}

/-- The grounded incidence minor with the given row and face enumerations. -/
def groundedMinor {z : FaceCell p q} (S : SquareLabels z)
    (rows : Fin (Fintype.card (LiveFace z)) ≃ ↥S.val)
    (faces : Fin (Fintype.card (LiveFace z)) ≃ LiveFace z) :
    Matrix (Fin (Fintype.card (LiveFace z))) (Fin (Fintype.card (LiveFace z))) ℤ :=
  (groundedIncidence z).submatrix (fun i => (rows i).val) faces

/-- The squared determinant of the grounded incidence minor on these labels. -/
noncomputable def groundedMinorWeight {z : FaceCell p q} (S : SquareLabels z) : ℤ :=
  (groundedMinor S (Finset.equivFinOfCardEq (s := S.val) S.property).symm
    (Fintype.equivFin (LiveFace z)).symm).det ^ 2

/-- Any row and face enumerations give the same weight. -/
theorem groundedMinor_det_sq_eq_weight {z : FaceCell p q} (S : SquareLabels z)
    (rows : Fin (Fintype.card (LiveFace z)) ≃ ↥S.val)
    (faces : Fin (Fintype.card (LiveFace z)) ≃ LiveFace z) :
    (groundedMinor S rows faces).det ^ 2 = groundedMinorWeight S := by
  let chosenRows := (Finset.equivFinOfCardEq (s := S.val) S.property).symm
  let chosenFaces := (Fintype.equivFin (LiveFace z)).symm
  let rowPerm := rows.trans chosenRows.symm
  let facePerm := faces.trans chosenFaces.symm
  have hminor :
      (groundedMinor S chosenRows chosenFaces).submatrix rowPerm facePerm =
        groundedMinor S rows faces := by
    refine Matrix.ext fun i j => ?_
    change groundedIncidence z (chosenRows (rowPerm i)).val (chosenFaces (facePerm j)) =
      groundedIncidence z (rows i).val (faces j)
    simp only [rowPerm, facePerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hdet := Matrix.abs_det_submatrix_equiv_equiv rowPerm facePerm
    (groundedMinor S chosenRows chosenFaces)
  rw [hminor] at hdet
  change (groundedMinor S rows faces).det ^ 2 =
    (groundedMinor S chosenRows chosenFaces).det ^ 2
  simpa only [pow_two] using (_root_.abs_eq_iff_mul_self_eq.mp hdet)

/-- The sum of the squared square row minors is the punctured grid determinant. -/
theorem sum_groundedMinorWeight_eq_det (z : FaceCell p q) :
    (∑ S : SquareLabels z, groundedMinorWeight S) =
      ((4 : ℤ) • (1 : Matrix (LiveFace z) (LiveFace z) ℤ) -
        (puncturedGrid z).adjMatrix ℤ).det := by
  let _ : LinearOrder (Black p q) := AllOrdered.fintypeLinearOrderClassical _
  let D := groundedIncidence z
  let faces := (Fintype.equivFin (LiveFace z)).symm
  let B := D.submatrix id faces
  have hGram : Bᵀ * B = (Dᵀ * D).submatrix faces faces := by
    change Dᵀ.submatrix faces id * D.submatrix id faces = _
    exact Matrix.submatrix_mul_equiv Dᵀ D faces (Equiv.refl _) faces
  have hCB : (Bᵀ * B).det =
      ∑ S : SquareLabels z, (B.submatrix (S.val.orderEmbOfFin S.property) id).det ^ 2 := by
    simpa only [← Matrix.transpose_submatrix, Matrix.det_transpose, pow_two] using
      (cauchyBinet Bᵀ B)
  calc
    (∑ S : SquareLabels z, groundedMinorWeight S) =
        ∑ S : SquareLabels z, (B.submatrix (S.val.orderEmbOfFin S.property) id).det ^ 2 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      let rows := (S.val.orderIsoOfFin S.property).toEquiv
      exact (groundedMinor_det_sq_eq_weight S rows faces).symm
    _ = (Bᵀ * B).det := hCB.symm
    _ = (Dᵀ * D).det := by rw [hGram, Matrix.det_submatrix_equiv_self]
    _ = _ := congrArg Matrix.det (groundedGram_eq z)

end ByunGramCauchyBinet
