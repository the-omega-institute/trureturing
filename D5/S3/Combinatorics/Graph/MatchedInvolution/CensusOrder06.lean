/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder06
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder06
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeCensusComplete; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder06.order06
   digest: Checked extension and terminal certificates exhaust the six-edge case at order 6. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusWitnessLabels

namespace AndresRezan.Census

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def k0level1 : List (Labels 6) := [

]

private def k0level1Rows : Array (Array (StepRow 6)) := #[
  #[

  ]
]

private theorem k0level1Checked :
    checkStep 6 0 [[]] k0level1 k0level1Rows = true := by
  decide +kernel

private def k0level2 : List (Labels 6) := [

]

private def k0level2Rows : Array (Array (StepRow 6)) := #[

]

private theorem k0level2Checked :
    checkStep 6 0 k0level1 k0level2 k0level2Rows = true := by
  decide +kernel

private def k0level3 : List (Labels 6) := [

]

private def k0level3Rows : Array (Array (StepRow 6)) := #[

]

private theorem k0level3Checked :
    checkStep 6 0 k0level2 k0level3 k0level3Rows = true := by
  decide +kernel

private def k0TerminalRows : Array (TerminalRow 6) := #[

]

private theorem k0TerminalChecked :
    checkTerminals targets k0level3 k0TerminalRows = true := by
  decide +kernel

private theorem k0Certified : Certified targets 6 0 :=
  assemble (checkStep_sound k0level1Checked)
    (checkStep_sound k0level2Checked) (checkStep_sound k0level3Checked)
    (checkTerminals_sound k0TerminalChecked)

private def k1level1 : List (Labels 6) := [
  [(0, 2), (1, 2)]
]

private def k1level1Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩),
    (0, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩),
    (0, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)
  ]
]

private theorem k1level1Checked :
    checkStep 6 1 [[]] k1level1 k1level1Rows = true := by
  decide +kernel

private def k1level2 : List (Labels 6) := [
  [(0, 2), (0, 3), (1, 2), (1, 3)]
]

private def k1level2Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩),
    (0, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩)
  ]
]

private theorem k1level2Checked :
    checkStep 6 1 k1level1 k1level2 k1level2Rows = true := by
  decide +kernel

private def k1level3 : List (Labels 6) := [
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
]

private def k1level3Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩)
  ]
]

private theorem k1level3Checked :
    checkStep 6 1 k1level2 k1level3 k1level3Rows = true := by
  decide +kernel

private def k1TerminalRows : Array (TerminalRow 6) := #[
  .isolated 5
]

private theorem k1TerminalChecked :
    checkTerminals targets k1level3 k1TerminalRows = true := by
  decide +kernel

private theorem k1Certified : Certified targets 6 1 :=
  assemble (checkStep_sound k1level1Checked)
    (checkStep_sound k1level2Checked) (checkStep_sound k1level3Checked)
    (checkTerminals_sound k1TerminalChecked)

private def k2level1 : List (Labels 6) := [
  [(0, 2), (1, 3)],
  [(0, 4), (1, 4)]
]

private def k2level1Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩)
  ]
]

private theorem k2level1Checked :
    checkStep 6 2 [[]] k2level1 k2level1Rows = true := by
  decide +kernel

private def k2level2 : List (Labels 6) := [
  [(0, 2), (0, 3), (1, 2), (1, 3)],
  [(0, 2), (0, 4), (1, 3), (1, 4)],
  [(0, 4), (0, 5), (1, 4), (1, 5)],
  [(0, 4), (1, 4), (2, 4), (3, 4)],
  [(0, 4), (1, 4), (2, 5), (3, 5)]
]

private def k2level2Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩)
  ],
  #[
    (1, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (1, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)
  ]
]

private theorem k2level2Checked :
    checkStep 6 2 k2level1 k2level2 k2level2Rows = true := by
  decide +kernel

private def k2level3 : List (Labels 6) := [
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
  [(0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5)],
  [(0, 2), (0, 4), (1, 3), (1, 4), (2, 4), (3, 4)],
  [(0, 2), (0, 4), (1, 3), (1, 4), (2, 5), (3, 5)],
  [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (3, 4)]
]

private def k2level3Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩),
    (0, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩),
    (0, ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩)
  ],
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (3, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)
  ],
  #[
    (1, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (1, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (4, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩)
  ],
  #[
    (2, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (2, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (4, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (4, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩)
  ],
  #[
    (3, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (3, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (4, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩),
    (4, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩),
    (0, ⟨#[], #[]⟩)
  ]
]

private theorem k2level3Checked :
    checkStep 6 2 k2level2 k2level3 k2level3Rows = true := by
  decide +kernel

private def k2TerminalRows : Array (TerminalRow 6) := #[
  .isolated 5,
  .witness 2 ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  .isolated 5,
  .witness 4 ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  .witness 3 ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

private theorem k2TerminalChecked :
    checkTerminals targets k2level3 k2TerminalRows = true := by
  decide +kernel

private theorem k2Certified : Certified targets 6 2 :=
  assemble (checkStep_sound k2level1Checked)
    (checkStep_sound k2level2Checked) (checkStep_sound k2level3Checked)
    (checkTerminals_sound k2TerminalChecked)

private def k3level1 : List (Labels 6) := [
  [(0, 2), (1, 3)]
]

private def k3level1Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩),
    (0, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩),
    (0, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩),
    (0, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩),
    (0, ⟨#[4, 5, 0, 1, 3, 2], #[2, 3, 5, 4, 0, 1]⟩)
  ]
]

private theorem k3level1Checked :
    checkStep 6 3 [[]] k3level1 k3level1Rows = true := by
  decide +kernel

private def k3level2 : List (Labels 6) := [
  [(0, 2), (0, 3), (1, 2), (1, 3)],
  [(0, 2), (0, 4), (1, 3), (1, 5)]
]

private def k3level2Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (1, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩),
    (1, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩),
    (1, ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩)
  ]
]

private theorem k3level2Checked :
    checkStep 6 3 k3level1 k3level2 k3level2Rows = true := by
  decide +kernel

private def k3level3 : List (Labels 6) := [
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5)],
  [(0, 2), (0, 4), (1, 3), (1, 5), (2, 4), (3, 5)],
  [(0, 2), (0, 4), (1, 3), (1, 5), (2, 5), (3, 4)]
]

private def k3level3Rows : Array (Array (StepRow 6)) := #[
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩),
    (0, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩),
    (0, ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩)
  ],
  #[
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (0, ⟨#[], #[]⟩),
    (0, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩),
    (1, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩),
    (2, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)
  ]
]

private theorem k3level3Checked :
    checkStep 6 3 k3level2 k3level3 k3level3Rows = true := by
  decide +kernel

private def k3TerminalRows : Array (TerminalRow 6) := #[
  .witness 2 ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩,
  .witness 5 ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  .witness 4 ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
]

private theorem k3TerminalChecked :
    checkTerminals targets k3level3 k3TerminalRows = true := by
  decide +kernel

private theorem k3Certified : Certified targets 6 3 :=
  assemble (checkStep_sound k3level1Checked)
    (checkStep_sound k3level2Checked) (checkStep_sound k3level3Checked)
    (checkTerminals_sound k3TerminalChecked)

theorem order06 (k : ℕ) (hk : 2 * k ≤ 6) : Certified targets 6 k := by
  have hk' : k ≤ 3 := by omega
  interval_cases k
  · exact k0Certified
  · exact k1Certified
  · exact k2Certified
  · exact k3Certified

end AndresRezan.Census
