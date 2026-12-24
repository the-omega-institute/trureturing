/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B00
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Witnesses/B00
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact checks for a batch of normalized cores. -/

import D5.S3.Quantum.Schatten.NikiforovS6.Catalog

/-! Integer witnesses for normalized sign cores. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

set_option linter.style.longLine false

private def row0 : CatalogRow := ⟨0, .singular ![-1, 1, 0, 0, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row0_evidence : row0.evidence.check row0.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row0_checked : row0.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row0_evidence⟩

private def row1 : CatalogRow := ⟨1, .singular ![-1, 0, 0, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row1_evidence : row1.evidence.check row1.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row1_checked : row1.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row1_evidence⟩

private def row3 : CatalogRow := ⟨3, .singular ![0, 0, -1, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row3_evidence : row3.evidence.check row3.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row3_checked : row3.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row3_evidence⟩

private def row7 : CatalogRow := ⟨7, .singular ![0, 0, -1, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row7_evidence : row7.evidence.check row7.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row7_checked : row7.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row7_evidence⟩

private def row15 : CatalogRow := ⟨15, .singular ![0, 0, -1, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row15_evidence : row15.evidence.check row15.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row15_checked : row15.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row15_evidence⟩

private def row19 : CatalogRow := ⟨19, .singular ![-1, 0, 0, 0, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row19_evidence : row19.evidence.check row19.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row19_checked : row19.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row19_evidence⟩

private def row20 : CatalogRow := ⟨20, .singular ![-1, 0, 0, 0, 0, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row20_evidence : row20.evidence.check row20.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row20_checked : row20.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row20_evidence⟩

private def row21 : CatalogRow := ⟨21, .singular ![-1, 0, 0, 0, 0, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row21_evidence : row21.evidence.check row21.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row21_checked : row21.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row21_evidence⟩

private def row23 : CatalogRow := ⟨23, .singular ![-1, 0, 0, 0, 0, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row23_evidence : row23.evidence.check row23.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row23_checked : row23.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row23_evidence⟩

private def row28 : CatalogRow := ⟨28, .singular ![0, 0, 0, 0, -1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row28_evidence : row28.evidence.check row28.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row28_checked : row28.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row28_evidence⟩

private def row29 : CatalogRow := ⟨29, .singular ![0, 0, 0, 0, -1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row29_evidence : row29.evidence.check row29.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row29_checked : row29.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row29_evidence⟩

private def row31 : CatalogRow := ⟨31, .singular ![0, 0, 0, 0, -1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row31_evidence : row31.evidence.check row31.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row31_checked : row31.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row31_evidence⟩

private def row54 : CatalogRow := ⟨54, .singular ![0, -1, 1, 0, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row54_evidence : row54.evidence.check row54.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row54_checked : row54.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row54_evidence⟩

private def row55 : CatalogRow := ⟨55, .singular ![0, 0, 0, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row55_evidence : row55.evidence.check row55.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row55_checked : row55.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row55_evidence⟩

private def row58 : CatalogRow := ⟨58, .singular ![-1, 0, 0, -1, 1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row58_evidence : row58.evidence.check row58.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row58_checked : row58.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row58_evidence⟩

private def row59 : CatalogRow := ⟨59, .singular ![-1, 0, 0, -1, 1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row59_evidence : row59.evidence.check row59.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row59_checked : row59.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row59_evidence⟩

private def row62 : CatalogRow := ⟨62, .singular ![0, 0, 0, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row62_evidence : row62.evidence.check row62.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row62_checked : row62.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row62_evidence⟩

private def row63 : CatalogRow := ⟨63, .singular ![0, 0, 0, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row63_evidence : row63.evidence.check row63.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row63_checked : row63.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row63_evidence⟩

def rowsB00 : List CatalogRow := [row0, row1, row3, row7, row15, row19, row20, row21, row23, row28, row29, row31, row54, row55, row58, row59, row62, row63]

theorem rowsB00_checked : (rowsB00.all CatalogRow.check) = true := by
  simp only [rowsB00, List.all_cons, List.all_nil, Bool.true_and,
    row0_checked, row1_checked, row3_checked, row7_checked,
    row15_checked, row19_checked, row20_checked, row21_checked,
    row23_checked, row28_checked, row29_checked, row31_checked,
    row54_checked, row55_checked, row58_checked, row59_checked,
    row62_checked, row63_checked]

theorem rowsB00_evidence : (rowsB00.all (fun r => r.evidence.check r.code)) = true := by
  simp only [rowsB00, List.all_cons, List.all_nil, Bool.true_and,
    row0_evidence, row1_evidence, row3_evidence, row7_evidence,
    row15_evidence, row19_evidence, row20_evidence, row21_evidence,
    row23_evidence, row28_evidence, row29_evidence, row31_evidence,
    row54_evidence, row55_evidence, row58_evidence, row59_evidence,
    row62_evidence, row63_evidence]

def maskB00 : Nat := 0x1110105151500151155055515550103131307077f7f011713570757ffff0013113301171537007777ff0577ffff033313330737ffff0377ffff0777ffff00070117050f151f005f115f5fffffff030f131f070fffff035f135fffffffff003f113f053f153f007fffffffffffff3fffffffffffffffffffffffffffffff

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
theorem rowsB00_mask : codeMask (orbitCodes (rowsB00.map CatalogRow.code)) = maskB00 := by
  decide

end D5.S3.Quantum.Schatten.NikiforovS6
