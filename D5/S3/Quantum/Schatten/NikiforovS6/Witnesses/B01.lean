/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Witnesses/B01
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Witnesses/B01
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact checks for a batch of normalized cores. -/

import D5.S3.Quantum.Schatten.NikiforovS6.Catalog

/-! Integer witnesses for normalized sign cores. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

set_option linter.style.longLine false

private def row126 : CatalogRow := ⟨126, .singular ![0, -1, 1, 0, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row126_evidence : row126.evidence.check row126.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row126_checked : row126.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row126_evidence⟩

private def row127 : CatalogRow := ⟨127, .singular ![0, 0, 0, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row127_evidence : row127.evidence.check row127.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row127_checked : row127.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row127_evidence⟩

private def row183 : CatalogRow := ⟨183, .singular ![-1, 0, 0, 0, 0, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row183_evidence : row183.evidence.check row183.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row183_checked : row183.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row183_evidence⟩

private def row184 : CatalogRow := ⟨184, .signature (2) [.one 0, .two 0 3, .two 0 0, .one 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row184_evidence : row184.evidence.check row184.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row184_checked : row184.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row184_evidence⟩

private def row185 : CatalogRow := ⟨185, .signature (2) [.one 0, .two 0 0, .two 0 0, .one 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row185_evidence : row185.evidence.check row185.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row185_checked : row185.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row185_evidence⟩

private def row187 : CatalogRow := ⟨187, .signature (2) [.one 0, .two 0 0, .one 0, .one 1, .one 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row187_evidence : row187.evidence.check row187.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row187_checked : row187.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row187_evidence⟩

private def row191 : CatalogRow := ⟨191, .signature (2) [.one 0, .two 0 0, .one 0, .one 0, .one 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row191_evidence : row191.evidence.check row191.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row191_checked : row191.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row191_evidence⟩

private def row207 : CatalogRow := ⟨207, .signature (2) [.one 0, .two 0 0, .one 2, .one 0, .one 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row207_evidence : row207.evidence.check row207.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row207_checked : row207.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row207_evidence⟩

private def row220 : CatalogRow := ⟨220, .eligible [.one 0, .two 0 2, .two 0 0, .one 0] ⟨4, ![![-1, 1, 1, 1, 1, 1], ![1, -1, 1, 1, -1, -1], ![1, 1, -1, -1, 1, -1], ![1, 1, -1, -1, -1, 1], ![1, -1, 1, -1, -1, 1], ![1, -1, -1, 1, 1, -1]]⟩ [
  ⟨[0, 24, 20, 10, 5, 3], [], 0, 0⟩
]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row220_evidence : row220.evidence.check row220.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row220_checked : row220.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row220_evidence⟩

private def row221 : CatalogRow := ⟨221, .singular ![0, 1, -1, -1, 1, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row221_evidence : row221.evidence.check row221.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row221_checked : row221.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row221_evidence⟩

private def row223 : CatalogRow := ⟨223, .signature (2) [.one 0, .two 0 0, .one 0, .two 0 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row223_evidence : row223.evidence.check row223.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row223_checked : row223.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row223_evidence⟩

private def row254 : CatalogRow := ⟨254, .singular ![0, -1, 1, 0, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row254_evidence : row254.evidence.check row254.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row254_checked : row254.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row254_evidence⟩

private def row255 : CatalogRow := ⟨255, .signature (2) [.one 0, .two 0 0, .one 0, .one 0, .one 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row255_evidence : row255.evidence.check row255.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row255_checked : row255.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row255_evidence⟩

private def row495 : CatalogRow := ⟨495, .singular ![0, 0, -1, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row495_evidence : row495.evidence.check row495.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row495_checked : row495.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row495_evidence⟩

private def row511 : CatalogRow := ⟨511, .singular ![0, 0, 0, 0, -1, 1]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row511_evidence : row511.evidence.check row511.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row511_checked : row511.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row511_evidence⟩

private def row1023 : CatalogRow := ⟨1023, .signature (4) [.one 0, .two 0 0, .one 0, .one 0, .one 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row1023_evidence : row1023.evidence.check row1023.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row1023_checked : row1023.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row1023_evidence⟩

private def row1024 : CatalogRow := ⟨1024, .singular ![-1, 0, 1, 0, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row1024_evidence : row1024.evidence.check row1024.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row1024_checked : row1024.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row1024_evidence⟩

private def row1025 : CatalogRow := ⟨1025, .singular ![-1, 0, 0, 1, 0, 0]⟩

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
private theorem row1025_evidence : row1025.evidence.check row1025.code = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem row1025_checked : row1025.check = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide, row1025_evidence⟩

def rowsB01 : List CatalogRow := [row126, row127, row183, row184, row185, row187, row191, row207, row220, row221, row223, row254, row255, row495, row511, row1023, row1024, row1025]

theorem rowsB01_checked : (rowsB01.all CatalogRow.check) = true := by
  simp only [rowsB01, List.all_cons, List.all_nil, Bool.true_and,
    row126_checked, row127_checked, row183_checked, row184_checked,
    row185_checked, row187_checked, row191_checked, row207_checked,
    row220_checked, row221_checked, row223_checked, row254_checked,
    row255_checked, row495_checked, row511_checked, row1023_checked,
    row1024_checked, row1025_checked]

theorem rowsB01_evidence : (rowsB01.all (fun r => r.evidence.check r.code)) = true := by
  simp only [rowsB01, List.all_cons, List.all_nil, Bool.true_and,
    row126_evidence, row127_evidence, row183_evidence, row184_evidence,
    row185_evidence, row187_evidence, row191_evidence, row207_evidence,
    row220_evidence, row221_evidence, row223_evidence, row254_evidence,
    row255_evidence, row495_evidence, row511_evidence, row1023_evidence,
    row1024_evidence, row1025_evidence]

def maskB01 : Nat := 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000001000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000010005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000100030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117fffffeeefefaeaeaffeaeeaafaaaeaaafefcececf8f88080fee8eca8f8a80000ffeceeccfee8eac8ff888800fa880000fcccecccf8c80000fc880000f8880000fff8fee8faf0eae0ffa0eea0a0000000fcf0ece0f8f00000fca0eca000000000ffc0eec0fac0eac0ff80000000000000c0000000000000000000000000000000

set_option maxHeartbeats 0 in
-- Replay the finite integer calculation in the proof term.
set_option maxRecDepth 10000 in
theorem rowsB01_mask : codeMask (orbitCodes (rowsB01.map CatalogRow.code)) = maskB01 := by
  decide

end D5.S3.Quantum.Schatten.NikiforovS6
