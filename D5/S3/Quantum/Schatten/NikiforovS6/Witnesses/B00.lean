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
private theorem row0_checked : row0.check = true := by
  decide

private def row1 : CatalogRow := ⟨1, .singular ![-1, 0, 0, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row1_checked : row1.check = true := by
  decide

private def row3 : CatalogRow := ⟨3, .singular ![0, 0, -1, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row3_checked : row3.check = true := by
  decide

private def row7 : CatalogRow := ⟨7, .singular ![0, 0, -1, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row7_checked : row7.check = true := by
  decide

private def row15 : CatalogRow := ⟨15, .singular ![0, 0, -1, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row15_checked : row15.check = true := by
  decide

private def row19 : CatalogRow := ⟨19, .singular ![-1, 0, 0, 0, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row19_checked : row19.check = true := by
  decide

private def row20 : CatalogRow := ⟨20, .singular ![-1, 0, 0, 0, 0, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row20_checked : row20.check = true := by
  decide

private def row21 : CatalogRow := ⟨21, .singular ![-1, 0, 0, 0, 0, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row21_checked : row21.check = true := by
  decide

private def row23 : CatalogRow := ⟨23, .singular ![-1, 0, 0, 0, 0, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row23_checked : row23.check = true := by
  decide

private def row28 : CatalogRow := ⟨28, .singular ![0, 0, 0, 0, -1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row28_checked : row28.check = true := by
  decide

private def row29 : CatalogRow := ⟨29, .singular ![0, 0, 0, 0, -1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row29_checked : row29.check = true := by
  decide

private def row31 : CatalogRow := ⟨31, .singular ![0, 0, 0, 0, -1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row31_checked : row31.check = true := by
  decide

private def row54 : CatalogRow := ⟨54, .singular ![0, -1, 1, 0, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row54_checked : row54.check = true := by
  decide

private def row55 : CatalogRow := ⟨55, .singular ![0, 0, 0, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row55_checked : row55.check = true := by
  decide

private def row58 : CatalogRow := ⟨58, .singular ![-1, 0, 0, -1, 1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row58_checked : row58.check = true := by
  decide

private def row59 : CatalogRow := ⟨59, .singular ![-1, 0, 0, -1, 1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row59_checked : row59.check = true := by
  decide

private def row62 : CatalogRow := ⟨62, .singular ![0, 0, 0, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row62_checked : row62.check = true := by
  decide

private def row63 : CatalogRow := ⟨63, .singular ![0, 0, 0, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row63_checked : row63.check = true := by
  decide

def rowsB00 : List CatalogRow := [row0, row1, row3, row7, row15, row19, row20, row21, row23, row28, row29, row31, row54, row55, row58, row59, row62, row63]

theorem rowsB00_checked : (rowsB00.all CatalogRow.check) = true := by
  simp only [rowsB00, List.all_cons, List.all_nil, Bool.true_and,
    row0_checked, row1_checked, row3_checked, row7_checked,
    row15_checked, row19_checked, row20_checked, row21_checked,
    row23_checked, row28_checked, row29_checked, row31_checked,
    row54_checked, row55_checked, row58_checked, row59_checked,
    row62_checked, row63_checked]

def maskB00 : Nat := 0x1110105151500151155055515550103131307077f7f011713570757ffff0013113301171537007777ff0577ffff033313330737ffff0377ffff0777ffff00070117050f151f005f115f5fffffff030f131f070fffff035f135fffffffff003f113f053f153f007fffffffffffff3fffffffffffffffffffffffffffffff

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
theorem rowsB00_mask : codeMask (orbitCodes (rowsB00.map CatalogRow.code)) = maskB00 := by
  decide

end D5.S3.Quantum.Schatten.NikiforovS6
