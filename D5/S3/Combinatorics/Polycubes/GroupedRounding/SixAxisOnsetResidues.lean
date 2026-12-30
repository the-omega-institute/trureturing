/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetResidues
   generality: I
   mirror-B: none(waiver:covered-by-six-axis-sharp-onset-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetResidues.groups
   digest: The checked short residues give step 120 for the listed covers. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetIntegerA
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetIntegerB
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetIntegerC

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate

open Finset FiniteOddRadiusOnset SixAxisStationaryGap SixAxisOnset

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def capIndices := capIndicesA ++ capIndicesB ++ capIndicesC

private def data := checkedCertificates.toArray

private def hasCap (i : ℕ) : Bool :=
  match data[i]? with
  | none => false
  | some c => (c.gap == 0) || capIndices.contains i

private theorem cap_at (i : ℕ) (ok : hasCap i = true) (c : Certificate)
    (entry : data[i]? = some c) : c.IntegerCap := by
  have check : (c.gap == 0) || capIndices.contains i = true := by simpa [hasCap, entry] using ok
  rcases Bool.or_eq_true_iff.mp check with zero | listed
  · intro one
    have h : c.gap = 0 := beq_iff_eq.mp zero
    omega
  · have get : checkedCertificates[i]? = some c := by simpa [data] using entry
    obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp get
    subst c
    have selected : i ∈ capIndices := List.contains_iff_mem.mp listed
    simp only [capIndices, List.mem_append] at selected
    rcases selected with (a | b) | c
    · exact checkedCapsA i a bound
    · exact checkedCapsB i b bound
    · exact checkedCapsC i c bound

private structure Group where
  masks : List ℕ
  step : ℕ
  offset : ℕ

private def fits (group : Group) (residue : ℕ) : Bool :=
  let i := group.offset + residue
  match data[i]? with
  | none => false
  | some c => (c.masks == group.masks) && (c.step == group.step) &&
      (c.start == 3 + residue) && hasCap i

private def validGroup (group : Group) : Bool :=
  decide (0 < group.step ∧ group.step ∣ 60) &&
    (List.range group.step).all (fits group)

private theorem group_sound (group : Group) (valid : validGroup group = true) :
    HasStep120 (maskCover group.masks) := by
  have base := Bool.and_eq_true_iff.mp valid
  obtain ⟨pos, divides⟩ := (of_decide_eq_true base.1)
  intro m rows complete
  apply period_from_residue_starts (fun n => floorGap (maskCover group.masks) rows (2*n+1))
    group.step pos divides
  intro a
  have checked := List.all_eq_true.mp base.2 a.val (List.mem_range.mpr a.isLt)
  let i := group.offset + a.val
  cases entry : data[i]? with
  | none => simp [fits, i, entry] at checked
  | some c =>
    have values : c.masks = group.masks ∧ c.step = group.step ∧ c.start = 3 + a.val ∧
        hasCap i = true := by
      simpa only [fits, i, entry, Bool.and_eq_true, beq_iff_eq, and_assoc] using checked
    obtain ⟨masks, step, start, cap⟩ := values
    have get : checkedCertificates[i]? = some c := by simpa [data] using entry
    obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp get
    have member : c ∈ checkedCertificates := same ▸ List.getElem_mem bound
    have integer := cap_at i cap c entry
    have proof := @gap_on_certificate c (all_certificates_valid c member) integer m
    have proof' : ∀ (order : Fin (m+1) → ↥(maskCover c.masks)), Function.Surjective order →
        ∀ t, floorGap (maskCover c.masks) order (2*(c.start+c.step*t)+1) = (c.gap : ℤ) := proof
    rw [masks, step, start] at proof'
    exact ⟨c.gap, proof' rows complete⟩

private def groupBatch0 : List Group := [
  ⟨[14, 9, 5, 3], 2, 0⟩,
  ⟨[30, 17, 9, 5, 3], 3, 2⟩,
  ⟨[62, 33, 17, 9, 5, 3], 4, 5⟩,
  ⟨[62, 17, 9, 5, 3], 3, 9⟩,
  ⟨[49, 46, 30, 9, 5, 3], 5, 12⟩,
  ⟨[46, 30, 9, 5, 3], 2, 17⟩,
  ⟨[49, 30, 9, 5, 3], 3, 19⟩,
  ⟨[30, 9, 5, 3], 2, 22⟩,
  ⟨[62, 49, 9, 5, 3], 3, 24⟩,
  ⟨[62, 9, 5, 3], 2, 27⟩,
  ⟨[25, 22, 14, 5, 3], 3, 29⟩,
  ⟨[57, 38, 22, 14, 5, 3], 4, 32⟩,
  ⟨[57, 22, 14, 5, 3], 3, 36⟩,
  ⟨[54, 41, 25, 14, 5, 3], 5, 39⟩,
  ⟨[41, 25, 14, 5, 3], 2, 44⟩,
  ⟨[54, 25, 14, 5, 3], 3, 46⟩,
  ⟨[25, 14, 5, 3], 2, 49⟩,
  ⟨[57, 54, 14, 5, 3], 3, 51⟩,
  ⟨[57, 14, 5, 3], 2, 54⟩,
  ⟨[54, 49, 46, 41, 30, 25, 5, 3], 4, 56⟩,
  ⟨[49, 46, 41, 30, 25, 5, 3], 4, 60⟩,
  ⟨[54, 46, 41, 30, 25, 5, 3], 4, 64⟩,
  ⟨[46, 41, 30, 25, 5, 3], 2, 68⟩,
  ⟨[49, 41, 30, 25, 5, 3], 3, 70⟩,
]
private theorem valid0 : groupBatch0.all validGroup = true := by
  decide +kernel

private def groupBatch1 : List Group := [
  ⟨[41, 30, 25, 5, 3], 2, 73⟩,
  ⟨[54, 46, 30, 25, 5, 3], 3, 75⟩,
  ⟨[46, 30, 25, 5, 3], 2, 78⟩,
  ⟨[30, 25, 5, 3], 2, 80⟩,
  ⟨[62, 49, 41, 25, 5, 3], 5, 82⟩,
  ⟨[62, 41, 25, 5, 3], 2, 87⟩,
  ⟨[62, 25, 5, 3], 2, 89⟩,
  ⟨[57, 54, 46, 30, 5, 3], 5, 91⟩,
  ⟨[57, 46, 30, 5, 3], 2, 96⟩,
  ⟨[57, 30, 5, 3], 2, 98⟩,
  ⟨[62, 57, 5, 3], 2, 100⟩,
  ⟨[26, 25, 22, 21, 14, 13, 3], 2, 102⟩,
  ⟨[58, 37, 25, 22, 21, 14, 13, 3], 5, 104⟩,
  ⟨[37, 25, 22, 21, 14, 13, 3], 3, 109⟩,
  ⟨[58, 25, 22, 21, 14, 13, 3], 2, 112⟩,
  ⟨[25, 22, 21, 14, 13, 3], 2, 114⟩,
  ⟨[58, 57, 38, 37, 22, 21, 14, 13, 3], 3, 116⟩,
  ⟨[57, 38, 37, 22, 21, 14, 13, 3], 3, 119⟩,
  ⟨[58, 57, 37, 22, 21, 14, 13, 3], 3, 122⟩,
  ⟨[57, 37, 22, 21, 14, 13, 3], 3, 125⟩,
  ⟨[58, 57, 22, 21, 14, 13, 3], 2, 128⟩,
  ⟨[57, 22, 21, 14, 13, 3], 2, 130⟩,
  ⟨[58, 54, 41, 37, 25, 21, 14, 13, 3], 4, 132⟩,
  ⟨[54, 41, 37, 25, 21, 14, 13, 3], 4, 136⟩,
]
private theorem valid1 : groupBatch1.all validGroup = true := by
  decide +kernel

private def groupBatch2 : List Group := [
  ⟨[41, 37, 25, 21, 14, 13, 3], 2, 140⟩,
  ⟨[58, 54, 37, 25, 21, 14, 13, 3], 4, 142⟩,
  ⟨[54, 37, 25, 21, 14, 13, 3], 3, 146⟩,
  ⟨[37, 25, 21, 14, 13, 3], 2, 149⟩,
  ⟨[58, 54, 25, 21, 14, 13, 3], 2, 151⟩,
  ⟨[54, 25, 21, 14, 13, 3], 2, 153⟩,
  ⟨[25, 21, 14, 13, 3], 2, 155⟩,
  ⟨[58, 57, 54, 37, 21, 14, 13, 3], 3, 157⟩,
  ⟨[57, 54, 37, 21, 14, 13, 3], 5, 160⟩,
  ⟨[57, 37, 21, 14, 13, 3], 2, 165⟩,
  ⟨[58, 57, 54, 21, 14, 13, 3], 2, 167⟩,
  ⟨[57, 54, 21, 14, 13, 3], 2, 169⟩,
  ⟨[57, 21, 14, 13, 3], 2, 171⟩,
  ⟨[58, 57, 54, 53, 14, 13, 3], 2, 173⟩,
  ⟨[57, 54, 53, 14, 13, 3], 2, 175⟩,
  ⟨[57, 53, 14, 13, 3], 2, 177⟩,
  ⟨[58, 54, 49, 46, 41, 37, 30, 25, 21, 13, 3], 3, 179⟩,
  ⟨[54, 49, 46, 41, 37, 30, 25, 21, 13, 3], 3, 182⟩,
  ⟨[49, 46, 41, 37, 30, 25, 21, 13, 3], 3, 185⟩,
  ⟨[58, 54, 46, 41, 37, 30, 25, 21, 13, 3], 3, 188⟩,
  ⟨[54, 46, 41, 37, 30, 25, 21, 13, 3], 3, 191⟩,
  ⟨[46, 41, 37, 30, 25, 21, 13, 3], 2, 194⟩,
  ⟨[49, 41, 37, 30, 25, 21, 13, 3], 3, 196⟩,
  ⟨[41, 37, 30, 25, 21, 13, 3], 2, 199⟩,
]
private theorem valid2 : groupBatch2.all validGroup = true := by
  decide +kernel

private def groupBatch3 : List Group := [
  ⟨[58, 54, 46, 37, 30, 25, 21, 13, 3], 3, 201⟩,
  ⟨[54, 46, 37, 30, 25, 21, 13, 3], 3, 204⟩,
  ⟨[46, 37, 30, 25, 21, 13, 3], 2, 207⟩,
  ⟨[37, 30, 25, 21, 13, 3], 2, 209⟩,
  ⟨[58, 54, 46, 30, 25, 21, 13, 3], 2, 211⟩,
  ⟨[54, 46, 30, 25, 21, 13, 3], 2, 213⟩,
  ⟨[46, 30, 25, 21, 13, 3], 2, 215⟩,
  ⟨[30, 25, 21, 13, 3], 3, 217⟩,
  ⟨[62, 49, 41, 37, 25, 21, 13, 3], 4, 220⟩,
  ⟨[62, 41, 37, 25, 21, 13, 3], 2, 224⟩,
  ⟨[62, 37, 25, 21, 13, 3], 2, 226⟩,
  ⟨[62, 25, 21, 13, 3], 3, 228⟩,
  ⟨[58, 57, 54, 46, 37, 30, 21, 13, 3], 3, 231⟩,
  ⟨[57, 54, 46, 37, 30, 21, 13, 3], 4, 234⟩,
  ⟨[57, 46, 37, 30, 21, 13, 3], 2, 238⟩,
  ⟨[57, 37, 30, 21, 13, 3], 2, 240⟩,
  ⟨[58, 57, 54, 46, 30, 21, 13, 3], 2, 242⟩,
  ⟨[57, 54, 46, 30, 21, 13, 3], 2, 244⟩,
  ⟨[57, 46, 30, 21, 13, 3], 2, 246⟩,
  ⟨[57, 30, 21, 13, 3], 3, 248⟩,
  ⟨[62, 57, 37, 21, 13, 3], 5, 251⟩,
  ⟨[62, 57, 21, 13, 3], 3, 256⟩,
  ⟨[58, 57, 54, 53, 46, 30, 13, 3], 2, 259⟩,
  ⟨[57, 54, 53, 46, 30, 13, 3], 2, 261⟩,
]
private theorem valid3 : groupBatch3.all validGroup = true := by
  decide +kernel

private def groupBatch4 : List Group := [
  ⟨[57, 53, 46, 30, 13, 3], 5, 263⟩,
  ⟨[57, 53, 30, 13, 3], 3, 268⟩,
  ⟨[62, 57, 53, 13, 3], 3, 271⟩,
  ⟨[58, 57, 54, 53, 46, 45, 30, 29, 3], 3, 274⟩,
  ⟨[57, 54, 53, 46, 45, 30, 29, 3], 3, 277⟩,
  ⟨[54, 53, 46, 45, 30, 29, 3], 1, 280⟩,
  ⟨[57, 53, 46, 45, 30, 29, 3], 3, 281⟩,
  ⟨[53, 46, 45, 30, 29, 3], 1, 284⟩,
  ⟨[46, 45, 30, 29, 3], 1, 285⟩,
  ⟨[57, 53, 45, 30, 29, 3], 3, 286⟩,
  ⟨[53, 45, 30, 29, 3], 1, 289⟩,
  ⟨[45, 30, 29, 3], 1, 290⟩,
  ⟨[30, 29, 3], 1, 291⟩,
  ⟨[62, 57, 53, 45, 29, 3], 4, 292⟩,
  ⟨[57, 53, 45, 29, 3], 1, 296⟩,
  ⟨[62, 53, 45, 29, 3], 1, 297⟩,
  ⟨[53, 45, 29, 3], 1, 298⟩,
  ⟨[62, 45, 29, 3], 1, 299⟩,
  ⟨[45, 29, 3], 1, 300⟩,
  ⟨[62, 29, 3], 1, 301⟩,
  ⟨[29, 3], 1, 302⟩,
  ⟨[62, 61, 3], 1, 303⟩,
  ⟨[61, 3], 1, 304⟩,
  ⟨[60, 35, 26, 25, 22, 21, 19, 14, 13, 11, 7], 3, 305⟩,
]
private theorem valid4 : groupBatch4.all validGroup = true := by
  decide +kernel

private def groupBatch5 : List Group := [
  ⟨[35, 26, 25, 22, 21, 19, 14, 13, 11, 7], 2, 308⟩,
  ⟨[60, 58, 37, 35, 25, 22, 21, 19, 14, 13, 11, 7], 4, 310⟩,
  ⟨[58, 37, 35, 25, 22, 21, 19, 14, 13, 11, 7], 4, 314⟩,
  ⟨[37, 35, 25, 22, 21, 19, 14, 13, 11, 7], 3, 318⟩,
  ⟨[60, 58, 35, 25, 22, 21, 19, 14, 13, 11, 7], 3, 321⟩,
  ⟨[58, 35, 25, 22, 21, 19, 14, 13, 11, 7], 2, 324⟩,
  ⟨[35, 25, 22, 21, 19, 14, 13, 11, 7], 2, 326⟩,
  ⟨[60, 58, 57, 38, 37, 35, 22, 21, 19, 14, 13, 11, 7], 2, 328⟩,
  ⟨[58, 57, 38, 37, 35, 22, 21, 19, 14, 13, 11, 7], 2, 330⟩,
  ⟨[57, 38, 37, 35, 22, 21, 19, 14, 13, 11, 7], 2, 332⟩,
  ⟨[60, 58, 57, 37, 35, 22, 21, 19, 14, 13, 11, 7], 2, 334⟩,
  ⟨[58, 57, 37, 35, 22, 21, 19, 14, 13, 11, 7], 2, 336⟩,
  ⟨[57, 37, 35, 22, 21, 19, 14, 13, 11, 7], 2, 338⟩,
  ⟨[60, 58, 57, 35, 22, 21, 19, 14, 13, 11, 7], 2, 340⟩,
  ⟨[58, 57, 35, 22, 21, 19, 14, 13, 11, 7], 2, 342⟩,
  ⟨[57, 35, 22, 21, 19, 14, 13, 11, 7], 2, 344⟩,
  ⟨[60, 58, 54, 41, 37, 35, 25, 21, 19, 14, 13, 11, 7], 3, 346⟩,
  ⟨[58, 54, 41, 37, 35, 25, 21, 19, 14, 13, 11, 7], 3, 349⟩,
  ⟨[54, 41, 37, 35, 25, 21, 19, 14, 13, 11, 7], 3, 352⟩,
  ⟨[41, 37, 35, 25, 21, 19, 14, 13, 11, 7], 2, 355⟩,
  ⟨[60, 58, 54, 37, 35, 25, 21, 19, 14, 13, 11, 7], 3, 357⟩,
  ⟨[58, 54, 37, 35, 25, 21, 19, 14, 13, 11, 7], 3, 360⟩,
  ⟨[54, 37, 35, 25, 21, 19, 14, 13, 11, 7], 3, 363⟩,
  ⟨[37, 35, 25, 21, 19, 14, 13, 11, 7], 2, 366⟩,
]
private theorem valid5 : groupBatch5.all validGroup = true := by
  decide +kernel

private def groupBatch6 : List Group := [
  ⟨[60, 58, 54, 35, 25, 21, 19, 14, 13, 11, 7], 3, 368⟩,
  ⟨[58, 54, 35, 25, 21, 19, 14, 13, 11, 7], 2, 371⟩,
  ⟨[54, 35, 25, 21, 19, 14, 13, 11, 7], 2, 373⟩,
  ⟨[35, 25, 21, 19, 14, 13, 11, 7], 2, 375⟩,
  ⟨[60, 58, 57, 54, 37, 35, 21, 19, 14, 13, 11, 7], 2, 377⟩,
  ⟨[58, 57, 54, 37, 35, 21, 19, 14, 13, 11, 7], 2, 379⟩,
  ⟨[57, 54, 37, 35, 21, 19, 14, 13, 11, 7], 2, 381⟩,
  ⟨[57, 37, 35, 21, 19, 14, 13, 11, 7], 2, 383⟩,
  ⟨[60, 58, 57, 54, 35, 21, 19, 14, 13, 11, 7], 2, 385⟩,
  ⟨[58, 57, 54, 35, 21, 19, 14, 13, 11, 7], 2, 387⟩,
  ⟨[57, 54, 35, 21, 19, 14, 13, 11, 7], 2, 389⟩,
  ⟨[57, 35, 21, 19, 14, 13, 11, 7], 2, 391⟩,
  ⟨[60, 58, 57, 54, 53, 35, 19, 14, 13, 11, 7], 2, 393⟩,
  ⟨[58, 57, 54, 53, 35, 19, 14, 13, 11, 7], 3, 395⟩,
  ⟨[57, 54, 53, 35, 19, 14, 13, 11, 7], 3, 398⟩,
  ⟨[57, 53, 35, 19, 14, 13, 11, 7], 3, 401⟩,
  ⟨[60, 58, 54, 49, 46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 404⟩,
  ⟨[58, 54, 49, 46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 406⟩,
  ⟨[54, 49, 46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 408⟩,
  ⟨[49, 46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 410⟩,
  ⟨[60, 58, 54, 46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 412⟩,
  ⟨[58, 54, 46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 414⟩,
  ⟨[54, 46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 416⟩,
  ⟨[46, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 418⟩,
]
private theorem valid6 : groupBatch6.all validGroup = true := by
  decide +kernel

private def groupBatch7 : List Group := [
  ⟨[49, 41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 420⟩,
  ⟨[41, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 422⟩,
  ⟨[60, 58, 54, 46, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 424⟩,
  ⟨[58, 54, 46, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 426⟩,
  ⟨[54, 46, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 428⟩,
  ⟨[46, 37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 430⟩,
  ⟨[37, 35, 30, 25, 21, 19, 13, 11, 7], 2, 432⟩,
  ⟨[60, 58, 54, 46, 35, 30, 25, 21, 19, 13, 11, 7], 2, 434⟩,
  ⟨[58, 54, 46, 35, 30, 25, 21, 19, 13, 11, 7], 2, 436⟩,
  ⟨[54, 46, 35, 30, 25, 21, 19, 13, 11, 7], 2, 438⟩,
  ⟨[46, 35, 30, 25, 21, 19, 13, 11, 7], 2, 440⟩,
  ⟨[35, 30, 25, 21, 19, 13, 11, 7], 3, 442⟩,
  ⟨[62, 49, 41, 37, 35, 25, 21, 19, 13, 11, 7], 3, 445⟩,
  ⟨[62, 41, 37, 35, 25, 21, 19, 13, 11, 7], 3, 448⟩,
  ⟨[62, 37, 35, 25, 21, 19, 13, 11, 7], 3, 451⟩,
  ⟨[62, 35, 25, 21, 19, 13, 11, 7], 3, 454⟩,
  ⟨[60, 58, 57, 54, 46, 37, 35, 30, 21, 19, 13, 11, 7], 2, 457⟩,
  ⟨[58, 57, 54, 46, 37, 35, 30, 21, 19, 13, 11, 7], 2, 459⟩,
  ⟨[57, 54, 46, 37, 35, 30, 21, 19, 13, 11, 7], 3, 461⟩,
  ⟨[57, 46, 37, 35, 30, 21, 19, 13, 11, 7], 3, 464⟩,
  ⟨[57, 37, 35, 30, 21, 19, 13, 11, 7], 3, 467⟩,
  ⟨[60, 58, 57, 54, 46, 35, 30, 21, 19, 13, 11, 7], 2, 470⟩,
  ⟨[58, 57, 54, 46, 35, 30, 21, 19, 13, 11, 7], 2, 472⟩,
  ⟨[57, 54, 46, 35, 30, 21, 19, 13, 11, 7], 3, 474⟩,
]
private theorem valid7 : groupBatch7.all validGroup = true := by
  decide +kernel

private def groupBatch8 : List Group := [
  ⟨[57, 46, 35, 30, 21, 19, 13, 11, 7], 3, 477⟩,
  ⟨[57, 35, 30, 21, 19, 13, 11, 7], 3, 480⟩,
  ⟨[62, 57, 37, 35, 21, 19, 13, 11, 7], 4, 483⟩,
  ⟨[62, 57, 35, 21, 19, 13, 11, 7], 4, 487⟩,
  ⟨[60, 58, 57, 54, 53, 46, 35, 30, 19, 13, 11, 7], 2, 491⟩,
  ⟨[58, 57, 54, 53, 46, 35, 30, 19, 13, 11, 7], 3, 493⟩,
  ⟨[57, 54, 53, 46, 35, 30, 19, 13, 11, 7], 3, 496⟩,
  ⟨[57, 53, 46, 35, 30, 19, 13, 11, 7], 4, 499⟩,
  ⟨[57, 53, 35, 30, 19, 13, 11, 7], 4, 503⟩,
  ⟨[62, 57, 53, 35, 19, 13, 11, 7], 5, 507⟩,
  ⟨[60, 58, 57, 54, 53, 46, 45, 35, 30, 29, 19, 11, 7], 3, 512⟩,
  ⟨[58, 57, 54, 53, 46, 45, 35, 30, 29, 19, 11, 7], 2, 515⟩,
  ⟨[57, 54, 53, 46, 45, 35, 30, 29, 19, 11, 7], 2, 517⟩,
  ⟨[57, 53, 46, 45, 35, 30, 29, 19, 11, 7], 2, 519⟩,
  ⟨[57, 53, 45, 35, 30, 29, 19, 11, 7], 2, 521⟩,
  ⟨[30, 29, 19, 11, 7], 2, 523⟩,
  ⟨[62, 57, 53, 45, 35, 29, 19, 11, 7], 2, 525⟩,
  ⟨[62, 29, 19, 11, 7], 2, 527⟩,
  ⟨[29, 19, 11, 7], 2, 529⟩,
  ⟨[62, 61, 35, 19, 11, 7], 3, 531⟩,
  ⟨[61, 35, 19, 11, 7], 3, 534⟩,
  ⟨[62, 61, 19, 11, 7], 2, 537⟩,
  ⟨[61, 19, 11, 7], 2, 539⟩,
  ⟨[51, 46, 45, 30, 29, 11, 7], 3, 541⟩,
]
private theorem valid8 : groupBatch8.all validGroup = true := by
  decide +kernel

private def groupBatch9 : List Group := [
  ⟨[51, 45, 30, 29, 11, 7], 3, 544⟩,
  ⟨[51, 30, 29, 11, 7], 2, 547⟩,
  ⟨[62, 51, 45, 29, 11, 7], 3, 549⟩,
  ⟨[51, 45, 29, 11, 7], 3, 552⟩,
  ⟨[62, 51, 29, 11, 7], 2, 555⟩,
  ⟨[51, 29, 11, 7], 2, 557⟩,
  ⟨[62, 61, 51, 11, 7], 2, 559⟩,
  ⟨[61, 51, 11, 7], 2, 561⟩,
  ⟨[54, 53, 51, 46, 45, 43, 30, 29, 27, 7], 2, 563⟩,
  ⟨[53, 51, 46, 45, 43, 30, 29, 27, 7], 2, 565⟩,
  ⟨[51, 46, 45, 43, 30, 29, 27, 7], 2, 567⟩,
  ⟨[53, 51, 45, 43, 30, 29, 27, 7], 2, 569⟩,
  ⟨[51, 45, 43, 30, 29, 27, 7], 2, 571⟩,
  ⟨[51, 43, 30, 29, 27, 7], 2, 573⟩,
  ⟨[62, 53, 51, 45, 43, 29, 27, 7], 2, 575⟩,
  ⟨[53, 51, 45, 43, 29, 27, 7], 2, 577⟩,
  ⟨[62, 51, 45, 43, 29, 27, 7], 2, 579⟩,
  ⟨[51, 45, 43, 29, 27, 7], 2, 581⟩,
  ⟨[62, 51, 43, 29, 27, 7], 2, 583⟩,
  ⟨[51, 43, 29, 27, 7], 2, 585⟩,
  ⟨[62, 61, 51, 43, 27, 7], 3, 587⟩,
  ⟨[61, 51, 43, 27, 7], 3, 590⟩,
  ⟨[62, 61, 59, 7], 1, 593⟩,
  ⟨[61, 59, 7], 1, 594⟩,
]
private theorem valid9 : groupBatch9.all validGroup = true := by
  decide +kernel

private def groupBatch10 : List Group := [
  ⟨[59, 7], 1, 595⟩,
  ⟨[62, 61, 59, 39, 23, 15], 2, 596⟩,
  ⟨[61, 59, 39, 23, 15], 2, 598⟩,
  ⟨[59, 39, 23, 15], 2, 600⟩,
]
private theorem valid10 : groupBatch10.all validGroup = true := by
  decide +kernel

private def groups : List Group :=
  groupBatch0 ++
  groupBatch1 ++
  groupBatch2 ++
  groupBatch3 ++
  groupBatch4 ++
  groupBatch5 ++
  groupBatch6 ++
  groupBatch7 ++
  groupBatch8 ++
  groupBatch9 ++
  groupBatch10

private theorem all_groups_valid : groups.all validGroup = true := by
  simp only [groups, List.all_append, valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7, valid8, valid9, valid10, Bool.and_self]

def masks := groups.map Group.masks

theorem certifiedMasks : CertifiedMasks masks := by
  intro ms member
  obtain ⟨group, inGroups, rfl⟩ := List.mem_map.mp member
  exact group_sound group (List.all_eq_true.mp all_groups_valid group inGroups)

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate
