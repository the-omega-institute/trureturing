/- GID: D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Colour renaming reduces projected successor checks to orbit representatives. -/

/-
admission_basis: open-problem-resolution (#32224; Proved)
escape_witness: none (consumed in the proof of HardinA229641Strip.vector_polynomial)
recolor: proof_shape=bind-only; consumers=recolor_row, recolor_filter
recolor_row: proof_shape=bind-only; consumers=recolor_cost, recolor_class, has_color_representative
recolor_cost: proof_shape=content; consumers=recolor_filter
recolor_filter: proof_shape=content; consumers=recolor_classes
recolor_classes: proof_shape=content; consumers=check_representatives
colorRepresentative: proof_shape=bind-only; consumers=color_representative_eq, check_representatives
color_representative_eq: proof_shape=content; consumers=has_color_representative
has_color_representative: proof_shape=content; consumers=check_representatives
check_representatives: proof_shape=content; consumers=HardinA229641Strip.moves_two_classes
-/

import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip

namespace D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry

open D5.S3.Combinatorics.TraceAvoidingArrays
open HardinA233178Chromatic (Column)
open HardinA233178Recurrence (columnEquiv)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip (cost)
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects)
private def recolor (e : Equiv.Perm (Fin 3)) : Column ≃ Column :=
  (columnEquiv.trans (Equiv.piCongrRight fun _ => e)).trans columnEquiv.symm

private theorem recolor_row (e : Equiv.Perm (Fin 3)) (p : Column) (i : Fin 5) :
    columnEquiv (recolor e p) i = e (columnEquiv p i) := by
  simp [recolor, Equiv.piCongrRight_apply]

private theorem recolor_cost (e : Equiv.Perm (Fin 3)) (p q : Column) :
    cost (recolor e p) (recolor e q) = cost p q := by
  simp only [cost, bondDefects, recolor_row, e.injective.eq_iff]

private theorem recolor_filter (e : Equiv.Perm (Fin 3)) (p : Column) (d : ℕ) :
    (((List.finRange 243).filter (fun q => decide (cost p q = d))).map (recolor e)).Perm
      ((List.finRange 243).filter (fun q => decide (cost (recolor e p) q = d))) := by
  simpa only [List.filter_map, Function.comp_def, recolor_cost] using
    ((Equiv.Perm.map_finRange_perm (recolor e)).filter (fun q => decide (cost (recolor e p) q = d)))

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

end D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry
