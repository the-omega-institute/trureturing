/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite block_maps_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/All.block_maps_checked
   digest: Exact block_maps_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.MapShapes
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.MapRows
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Covers

/- Closed certificate source only. No Lean elaboration or kernel acceptance is claimed. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly

theorem raw_shape : RawShape directData := by
  exact ⟨
    array_extents.1,
    array_extents.2.1,
    array_extents.2.2.1,
    array_extents.2.2.2.1,
    array_extents.2.2.2.2.1,
    array_extents.2.2.2.2.2.1,
    array_extents.2.2.2.2.2.2.1,
    gram_shapes, holo_map_shapes, mixed_map_shapes⟩

theorem block_maps_checked : checkBlockMaps directData = true :=
  checkBlockMaps_of_shards directData raw_shape holo_rows mixed_rows
    holo_cover_checked mixed_cover_checked

theorem block_maps_sound : SoundBlockMaps directData :=
  checkBlockMaps_sound directData block_maps_checked

end PauliDirectGramDraft.FiniteBlockCertificates
