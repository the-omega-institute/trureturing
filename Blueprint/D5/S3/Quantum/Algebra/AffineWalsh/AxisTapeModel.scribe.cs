using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisTapeModelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local registers and private heads preserve axis agreement through any number of ticks.",
        H("Axis locality with moving heads"),
        Blocks(
            Paragraph(Text(
                "Each axis owns a pair of register digits and a tape split at its head. "
                + "A fixed word term sees the register word and the scanned word. Its outputs "
                + "supply the next register, write digit, direction, fault and halting signals. "
                + "Composition, halfword exchange and fixed constants suffice for the allowed "
                + "terms. Forked wires keep their axis. The clock advances at a fixed rate. "
                + "A terminal signal freezes the register, head and tape of its own axis. "
                + "Missing cells are blank. Continuing writes happen before movement.")),
            Describe.Lean(
                DescribeId.Create("run-axis-congr"),
                DeclarationHandle.Create($"{Module}.run_axis_congr"),
                H("Private heads preserve agreement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any controller, tick count and axis, two initial configurations with "
                    + "the same register, split tape and terminal latch on that axis agree there "
                    + "after all those ticks. The corresponding input digits and term outputs "
                    + "agree at each step. Both commits therefore act on the same local data. "
                    + "Induction yields equality of the whole local configuration, including "
                    + "its explicit blanks. The argument also admits packed XOR."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("run-codec-requires-crossing"),
                DeclarationHandle.Create($"{Module}.run_codec_requires_crossing"),
                H("The two register conversions still need cross-axis information"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix any controller, elapsed tick count and common initial auxiliary state. "
                    + "If input and output are on the specified register wires, neither conversion "
                    + "between the raw four-bit word and the same-axis code works for all sixteen "
                    + "inputs. Forward inputs zero and four agree on axis zero, while the target "
                    + "registers zero and sixty-four differ there. For the reverse conversion those "
                    + "target registers are the inputs and agree on axis one, while raw zero and "
                    + "four differ there."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-head-breaks-locality"),
                DeclarationHandle.Create($"{Module}.shared_head_breaks_locality"),
                H("A shared head can carry information to another track"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A second track starts with the same head and a one immediately to its left. "
                    + "Its current and right cells are implicit blanks. The driver scans blank. "
                    + "State zero of the reference table moves left, whereas state one moves right. "
                    + "With a fixed zero write on the second track, its next scan distinguishes "
                    + "the driver states by reading one or zero at the selected address."))),
                DescribeRole.Theorem))));
}
