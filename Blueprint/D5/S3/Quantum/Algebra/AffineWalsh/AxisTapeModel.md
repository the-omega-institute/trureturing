# Axis locality with moving heads

## Abstract

Local registers and private heads preserve axis agreement through any number of ticks.

Each axis owns a pair of register digits and a tape split at its head. A fixed word term sees the register word and the scanned word. Its outputs supply the next register, write digit, direction, fault and halting signals. Legal terms use variables, fixed constants, composition and halfword exchange, with no packed XOR. Forked wires keep their axis. A common fuel value fixes the number of steps in advance. Each axis has its own terminal latch, which freezes its register, head and tape on later steps. Missing cells are blank. Continuing writes happen before movement.

**Theorem 1.1 (Private heads preserve agreement).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.run_axis_congr`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.run_axis_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any controller, common fuel and axis, two initial configurations with the same register, split tape and terminal latch on that axis agree there after the given number of steps. At each step the local inputs and term outputs agree, so both commits act on the same data. Induction gives equality of the whole local configuration, including its explicit blanks. The theorem covers arbitrary tapes and the larger term language with packed XOR, so it applies in particular to legal controllers.

The scanned digit is the tape word modulo four. On a valid four-symbol tape, every stored word is below four, so the digit agrees with the reference scanned word, including the implicit blank. At state zero with a right list containing just the word four, the projected digit is zero and the reference tick reports a symbol fault. Matching reference transitions and the complete terminal tape requires a separate simulation argument.

**Theorem 1.2 (The two register conversions still need cross-axis information).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.run_codec_requires_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.run_codec_requires_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any controller, elapsed tick count and common initial auxiliary state. If input and output are on the specified register wires, neither conversion between the raw four-bit word and the same-axis code works for all sixteen inputs. Forward inputs zero and four agree on axis zero, while the target registers zero and sixty-four differ there. For the reverse conversion those target registers are the inputs and agree on axis one, while raw zero and four differ there.

**Theorem 1.3 (A shared head can carry information to another track).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.shared_head_breaks_locality`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.shared_head_breaks_locality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both runs start with the same observing track and head position, with just the word one in the left list and an empty right list. The driver scans blank. The reference table sends state zero left and state one right. The one-step operation writes zero at the current cell of the observing track, moves its head in the driver's direction and scans the new cell. The scan reads one after moving left and implicit blank zero after moving right. This isolates one transfer through the shared head address.

**Theorem 1.4 (Another axis's stop event can change a tape reading).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.other_axis_stop_breaks_sampling_locality`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.other_axis_stop_breaks_sampling_locality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both runs start with empty tapes and latches and the same axis-one lane. One fixed legal controller uses the local register for the stop and write signals, sets the next shifts to one, two and zero, and keeps every head in place. Only axis zero's initial shift changes, from one to zero. The driver first latches true at tick one in the first run and tick two in the second. Axis one writes zero and then two in both runs. The external observer searches positive ticks through its horizon and reads the axis-one scan at the first true latch on axis zero. It returns zero and two for these runs. The whole axis-one lane agrees at every common tick. The observation time carries the difference.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.other_axis_stop_breaks_sampling_locality`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.run_axis_congr`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.run_codec_requires_crossing`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel.shared_head_breaks_locality`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisRecoding](AxisRecoding.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition](XorFromComposition.md)
