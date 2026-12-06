/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder07
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder07
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeCensusComplete; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder07.order07
   digest: Checked extension and terminal certificates exhaust the six-edge case at order 7. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusWitnessLabels

namespace AndresRezan.Census

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def k0level1 : List (Labels 7) := [

]

private def k0level1Rows : Array (Array (StepRow 7)) := #[
  #[

  ]
]

private theorem k0level1Checked :
    checkStep 7 0 [[]] k0level1 k0level1Rows = true := by
  decide +kernel

private def k0level2 : List (Labels 7) := [

]

private def k0level2Rows : Array (Array (StepRow 7)) := #[

]

private theorem k0level2Checked :
    checkStep 7 0 k0level1 k0level2 k0level2Rows = true := by
  decide +kernel

private def k0level3 : List (Labels 7) := [

]

private def k0level3Rows : Array (Array (StepRow 7)) := #[

]

private theorem k0level3Checked :
    checkStep 7 0 k0level2 k0level3 k0level3Rows = true := by
  decide +kernel

private def k0TerminalRows : Array (TerminalRow 7) := #[

]

private theorem k0TerminalChecked :
    checkTerminals targets k0level3 k0TerminalRows = true := by
  decide +kernel

private theorem k0Certified : Certified targets 7 0 :=
  assemble (checkStep_sound k0level1Checked)
    (checkStep_sound k0level2Checked) (checkStep_sound k0level3Checked)
    (checkTerminals_sound k0TerminalChecked)

private def k1level1 : List (Labels 7) := [
  [(0, 2), (1, 2)]
]

private def k1level1Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩),
    (0, ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩),
    (0, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩)
  ]
]

private theorem k1level1Checked :
    checkStep 7 1 [[]] k1level1 k1level1Rows = true := by
  decide +kernel

private def k1level2 : List (Labels 7) := [
  [(0, 2), (0, 3), (1, 2), (1, 3)]
]

private def k1level2Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩),
    (0, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩),
    (0, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩)
  ]
]

private theorem k1level2Checked :
    checkStep 7 1 k1level1 k1level2 k1level2Rows = true := by
  decide +kernel

private def k1level3 : List (Labels 7) := [
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
]

private def k1level3Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩)
  ]
]

private theorem k1level3Checked :
    checkStep 7 1 k1level2 k1level3 k1level3Rows = true := by
  decide +kernel

private def k1TerminalRows : Array (TerminalRow 7) := #[
  .isolated 5
]

private theorem k1TerminalChecked :
    checkTerminals targets k1level3 k1TerminalRows = true := by
  decide +kernel

private theorem k1Certified : Certified targets 7 1 :=
  assemble (checkStep_sound k1level1Checked)
    (checkStep_sound k1level2Checked) (checkStep_sound k1level3Checked)
    (checkTerminals_sound k1TerminalChecked)

private def k2level1 : List (Labels 7) := [
  [(0, 2), (1, 3)],
  [(0, 4), (1, 4)]
]

private def k2level1Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 4, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5]⟩)
  ]
]

private theorem k2level1Checked :
    checkStep 7 2 [[]] k2level1 k2level1Rows = true := by
  decide +kernel

private def k2level2 : List (Labels 7) := [
  [(0, 2), (0, 3), (1, 2), (1, 3)],
  [(0, 2), (0, 4), (1, 3), (1, 4)],
  [(0, 4), (0, 5), (1, 4), (1, 5)],
  [(0, 4), (1, 4), (2, 4), (3, 4)],
  [(0, 4), (1, 4), (2, 5), (3, 5)]
]

private def k2level2Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 4, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5]⟩)
  ],
  #[
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩)
  ]
]

private theorem k2level2Checked :
    checkStep 7 2 k2level1 k2level2 k2level2Rows = true := by
  decide +kernel

private def k2level3 : List (Labels 7) := [
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
  [(0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5)],
  [(0, 2), (0, 4), (1, 3), (1, 4), (2, 4), (3, 4)],
  [(0, 2), (0, 4), (1, 3), (1, 4), (2, 5), (3, 5)],
  [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6)],
  [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (3, 4)],
  [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (3, 6)]
]

private def k2level3Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩),
    (0, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (0, ⟨#[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 4, 6]⟩),
    (0, ⟨#[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5]⟩)
  ],
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩)
  ],
  #[
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (5, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (5, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (6, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩)
  ],
  #[
    (2, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (2, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (5, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (5, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (5, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (5, ⟨#[2, 3, 0, 1, 4, 6, 5], #[2, 3, 0, 1, 4, 6, 5]⟩)
  ],
  #[
    (3, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (3, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (5, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (6, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩),
    (5, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (6, ⟨#[2, 3, 0, 1, 6, 4, 5], #[2, 3, 0, 1, 5, 6, 4]⟩)
  ]
]

private theorem k2level3Checked :
    checkStep 7 2 k2level2 k2level3 k2level3Rows = true := by
  decide +kernel

private def k2TerminalRows : Array (TerminalRow 7) := #[
  .isolated 5,
  .isolated 6,
  .isolated 5,
  .isolated 6,
  .isolated 2,
  .isolated 6,
  .witness 6 ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

private theorem k2TerminalChecked :
    checkTerminals targets k2level3 k2TerminalRows = true := by
  decide +kernel

private theorem k2Certified : Certified targets 7 2 :=
  assemble (checkStep_sound k2level1Checked)
    (checkStep_sound k2level2Checked) (checkStep_sound k2level3Checked)
    (checkTerminals_sound k2TerminalChecked)

private def k3level1 : List (Labels 7) := [
  [(0, 2), (1, 3)],
  [(0, 6), (1, 6)]
]

private def k3level1Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩),
    (0, ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩),
    (0, ⟨#[4, 5, 0, 1, 3, 2, 6], #[2, 3, 5, 4, 0, 1, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (1, ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩)
  ]
]

private theorem k3level1Checked :
    checkStep 7 3 [[]] k3level1 k3level1Rows = true := by
  decide +kernel

private def k3level2 : List (Labels 7) := [
  [(0, 2), (0, 3), (1, 2), (1, 3)],
  [(0, 2), (0, 4), (1, 3), (1, 5)],
  [(0, 2), (0, 6), (1, 3), (1, 6)],
  [(0, 2), (1, 3), (4, 6), (5, 6)],
  [(0, 6), (1, 6), (2, 6), (3, 6)]
]

private def k3level2Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 4, 6]⟩),
    (2, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩)
  ],
  #[
    (2, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (2, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (2, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩),
    (2, ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (3, ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩),
    (3, ⟨#[4, 5, 0, 1, 3, 2, 6], #[2, 3, 5, 4, 0, 1, 6]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (4, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩)
  ]
]

private theorem k3level2Checked :
    checkStep 7 3 k3level1 k3level2 k3level2Rows = true := by
  decide +kernel

private def k3level3 : List (Labels 7) := [
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5)],
  [(0, 2), (0, 3), (0, 6), (1, 2), (1, 3), (1, 6)],
  [(0, 2), (0, 3), (1, 2), (1, 3), (4, 6), (5, 6)],
  [(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6)],
  [(0, 2), (0, 4), (1, 3), (1, 5), (2, 4), (3, 5)],
  [(0, 2), (0, 4), (1, 3), (1, 5), (2, 5), (3, 4)],
  [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 6)],
  [(0, 2), (0, 6), (1, 3), (1, 6), (2, 6), (3, 6)],
  [(0, 2), (0, 6), (1, 3), (1, 6), (4, 6), (5, 6)],
  [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]
]

private def k3level3Rows : Array (Array (StepRow 7)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (0, ⟨#[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 4, 6]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩)
  ],
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (5, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (6, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (6, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩)
  ],
  #[
    (0, ⟨#[], #[]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (3, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (6, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (6, ⟨#[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 4, 6]⟩),
    (7, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (8, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩)
  ],
  #[
    (0, ⟨#[], #[]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (6, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩),
    (6, ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩),
    (8, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (6, ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩),
    (6, ⟨#[4, 5, 0, 1, 3, 2, 6], #[2, 3, 5, 4, 0, 1, 6]⟩),
    (8, ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩),
    (0, ⟨#[], #[]⟩)
  ],
  #[
    (7, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩),
    (7, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩),
    (8, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩),
    (8, ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (8, ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩),
    (8, ⟨#[4, 5, 0, 1, 3, 2, 6], #[2, 3, 5, 4, 0, 1, 6]⟩),
    (0, ⟨#[], #[]⟩),
    (9, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩)
  ]
]

private theorem k3level3Checked :
    checkStep 7 3 k3level2 k3level3 k3level3Rows = true := by
  decide +kernel

private def k3TerminalRows : Array (TerminalRow 7) := #[
  .isolated 6,
  .isolated 4,
  .witness 6 ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩,
  .witness 10 ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩,
  .isolated 6,
  .isolated 6,
  .witness 8 ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩,
  .isolated 4,
  .witness 9 ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩,
  .witness 7 ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

private theorem k3TerminalChecked :
    checkTerminals targets k3level3 k3TerminalRows = true := by
  decide +kernel

private theorem k3Certified : Certified targets 7 3 :=
  assemble (checkStep_sound k3level1Checked)
    (checkStep_sound k3level2Checked) (checkStep_sound k3level3Checked)
    (checkTerminals_sound k3TerminalChecked)

theorem order07 (k : ℕ) (hk : 2 * k ≤ 7) : Certified targets 7 k := by
  have hk' : k ≤ 3 := by omega
  interval_cases k
  · exact k0Certified
  · exact k1Certified
  · exact k2Certified
  · exact k3Certified

end AndresRezan.Census
