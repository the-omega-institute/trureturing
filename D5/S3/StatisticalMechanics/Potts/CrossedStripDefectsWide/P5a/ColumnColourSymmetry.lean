/- GID: D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Colour renaming and vertical reflection transport projected successor lists between orbit representatives. -/

/-
admission_basis: open-problem-resolution (#32224; Proved)
escape_witness: none (consumed in the proof of HardinA229641Strip.vector_polynomial)
recolor: proof_shape=bind-only; consumers=recolor_row, recolor_filter
recolor_row: proof_shape=bind-only; consumers=recolor_cost, recolor_class, has_color_representative
recolor_cost: proof_shape=content; consumers=recolor_filter
filter_perm: proof_shape=content; consumers=recolor_filter, check_reflection_representatives
recolor_filter: proof_shape=content; consumers=recolor_classes
recolor_classes: proof_shape=content; consumers=check_representatives, check_reflection_representatives
colorRepresentative: proof_shape=bind-only; consumers=color_representative_eq, check_representatives
color_representative_eq: proof_shape=content; consumers=has_color_representative
has_color_representative: proof_shape=content; consumers=check_representatives
check_representatives: proof_shape=content; consumers=check_reflection_representatives
reflectColumn: proof_shape=definition; consumers=reflect_cost, check_reflection_representatives
reflect_cost: proof_shape=content; consumers=check_reflection_representatives
check_reflection_representatives: proof_shape=content; consumers=HardinA229641Strip.moves_two_classes
-/

import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip

namespace D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry

open D5.S3.Combinatorics.TraceAvoidingArrays
open HardinA233178Chromatic (Column)
open HardinA233178Recurrence (columnEquiv)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip (cost countCut cost_countCut)
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects)
private def recolor (e : Equiv.Perm (Fin 3)) : Column ≃ Column :=
  (columnEquiv.trans (Equiv.piCongrRight fun _ => e)).trans columnEquiv.symm

private theorem recolor_row (e : Equiv.Perm (Fin 3)) (p : Column) (i : Fin 5) :
    columnEquiv (recolor e p) i = e (columnEquiv p i) := by
  simp [recolor, Equiv.piCongrRight_apply]

private theorem recolor_cost (e : Equiv.Perm (Fin 3)) (p q : Column) :
    cost (recolor e p) (recolor e q) = cost p q := by
  simp only [cost, bondDefects, recolor_row, e.injective.eq_iff]

private theorem filter_perm (e : Column ≃ Column) (p : Column) (d : ℕ)
    (preserves : ∀ q, cost (e p) (e q) = cost p q) :
    (((List.finRange 243).filter (fun q => decide (cost p q = d))).map e).Perm
      ((List.finRange 243).filter (fun q => decide (cost (e p) q = d))) := by
  simpa only [List.filter_map, Function.comp_def, preserves] using
    ((Equiv.Perm.map_finRange_perm e).filter (fun q => decide (cost (e p) q = d)))

private theorem recolor_filter (e : Equiv.Perm (Fin 3)) (p : Column) (d : ℕ) :
    (((List.finRange 243).filter (fun q => decide (cost p q = d))).map (recolor e)).Perm
      ((List.finRange 243).filter (fun q => decide (cost (recolor e p) q = d))) :=
  filter_perm (recolor e) p d (recolor_cost e p)

private theorem recolor_classes (label : Column → Fin 25)
    (invariant : ∀ e p, label (recolor e p) = label p)
    (e : Equiv.Perm (Fin 3)) (p : Column) (d : Nat) :
    (((List.finRange 243).filter (fun q => decide (cost p q = d))).map label).Perm
      (((List.finRange 243).filter (fun q => decide (cost (recolor e p) q = d))).map label) := by
  simpa only [List.map_map, Function.comp_def, invariant] using (recolor_filter e p d).map label

def colorRepresentative : Fin 41 → Column :=
  ![0, 81, 27, 108, 189, 9, 90, 171, 36, 117, 198, 63, 144, 225, 3, 84, 165, 30, 111, 192, 57, 138, 219, 12, 93, 174, 39, 120, 201, 66, 147, 228, 21, 102, 183, 48, 129, 210, 75, 156, 237]

private theorem color_representative_eq (c : Fin 41) :
    colorRepresentative c = columnEquiv.symm
      (HardinA233260Literal.column (HardinA233260Literal.representatives c)) := by
  fin_cases c <;> decide +kernel

private theorem has_color_representative (p : Column) :
    ∃ (c : Fin 41) (e : Equiv.Perm (Fin 3)), recolor e p = colorRepresentative c := by
  let a : HardinA233260Literal.Col :=
    (columnEquiv p 0, columnEquiv p 1, columnEquiv p 2, columnEquiv p 3, columnEquiv p 4)
  obtain ⟨e, he⟩ := HardinA233260Literal.class_rep a
  refine ⟨HardinA233260Literal.cls a, e, columnEquiv.injective ?_⟩
  funext i
  rw [recolor_row, color_representative_eq, Equiv.apply_symm_apply, ← he,
    HardinA233260Literal.column_relabel]
  fin_cases i <;> rfl

theorem check_representatives {next : Column → List Column} {d : ℕ} {label : Column → Fin 25}
    (invariant : ∀ (e : Equiv.Perm (Fin 3)) (p : Column),
      label (columnEquiv.symm (e ∘ columnEquiv p)) = label p)
    (next_filter : ∀ p, next p = (List.finRange 243).filter (fun q => decide (cost p q = d)))
    (classes : Fin 25 → List (Fin 25))
    (checked : ∀ c : Fin 41,
      ((next (colorRepresentative c)).map label).Perm (classes (label (colorRepresentative c))))
    (p : Column) : ((next p).map label).Perm (classes (label p)) := by
  obtain ⟨c, e, he⟩ := has_color_representative p
  have sameClass : label (colorRepresentative c) = label p := by
    rw [← he]
    exact invariant e p
  have perm := recolor_classes label invariant e p d
  simp only [← next_filter, he] at perm
  exact perm.trans (by simpa only [sameClass] using checked c)

/-- Reverse the positions in a column. -/
def reflectColumn : Column ≃ Column :=
  (columnEquiv.trans
    (Equiv.arrowCongr (Fin.revPerm : Equiv.Perm (Fin 5)) (Equiv.refl (Fin 3)))).trans
    columnEquiv.symm

private theorem reflect_cost (p q : Column) :
    cost (reflectColumn p) (reflectColumn q) = cost p q := by
  have color (a : Column) (i : Fin 5) :
      HardinA233178Chromatic.colour (reflectColumn a) i =
      HardinA233178Chromatic.colour a i.rev := by
    change columnEquiv (reflectColumn a) i =
      columnEquiv a i.rev
    simp [reflectColumn, Equiv.arrowCongr_apply]
  simp only [cost_countCut, countCut, color]
  norm_num [Fin.rev, Fin.val_natCast]
  omega

/-- A colour orbit representative reaches its class representative by recolouring after an optional reflection. -/
theorem check_reflection_representatives {next : Column → List Column} {d : ℕ}
    {label : Column → Fin 25}
    (invariant : ∀ (e : Equiv.Perm (Fin 3)) (p : Column),
      label (columnEquiv.symm (e ∘ columnEquiv p)) = label p)
    (next_filter : ∀ p, next p = (List.finRange 243).filter (fun q => decide (cost p q = d)))
    (reflect_label : ∀ a, label (reflectColumn a) = label a)
    (representative : Fin 25 → Column)
    (covered : ∀ c : Fin 41, ∃ e : Equiv.Perm (Fin 3),
      let p := colorRepresentative c
      columnEquiv.symm (e ∘ columnEquiv p) = representative (label p) ∨
      columnEquiv.symm (e ∘ columnEquiv (reflectColumn p)) = representative (label p))
    (p : Column) : ((next p).map label).Perm ((next (representative (label p))).map label) := by
  refine check_representatives invariant next_filter
    (fun c => (next (representative c)).map label) ?_ p
  intro c
  let a := colorRepresentative c
  obtain ⟨e, he | he⟩ := covered c
  · have perm := recolor_classes label invariant e a d
    change recolor e a = representative (label a) at he
    simpa only [← next_filter, he] using perm
  · have reflected := filter_perm reflectColumn a d (reflect_cost a)
    have mapped : ((next a).map label).Perm ((next (reflectColumn a)).map label) := by
      simpa only [← next_filter, List.map_map, Function.comp_def, reflect_label] using reflected.map label
    have perm := recolor_classes label invariant e (reflectColumn a) d
    change recolor e (reflectColumn a) = representative (label a) at he
    exact mapped.trans (by simpa only [← next_filter, he] using perm)

end D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry
