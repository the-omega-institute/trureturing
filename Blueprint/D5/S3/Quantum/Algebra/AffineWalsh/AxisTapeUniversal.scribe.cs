using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisTapeUniversalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeUniversal";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A private tape with natural recoded control runs the fixed six-state table at the same pace.",
        H("Same-axis execution of the six-state word machine"),
        Blocks(
            Paragraph(Text(
                "The host supplies the frozen two-sided input layout. At a synchronization point "
                + "both lists of stored words agree with the reference configuration. The local "
                + "register holds the recoding of the reference state, and the local latch is clear. "
                + "An absent cell is blank. Explicit blank cells and the head split are preserved "
                + "by the representation relation.")),
            Describe.Lean(
                DescribeId.Create("advance-lane-aligned"),
                DeclarationHandle.Create($"{Module}.advance_lane_aligned"),
                H("Continuing paths preserve the entire private tape"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every finite reference path of continuing transitions and every legal "
                    + "aligned initial configuration, there is a synchronized private path of the "
                    + "same length. Its final reference configuration is legal, and its physical "
                    + "tape has the same head split and lists. The increase in stored words is "
                    + "bounded by the number of continuing transitions, plus one if the initial "
                    + "tape is empty and the path is nonempty. A halt contributes no continuing edge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("run-lane-eq-run"),
                DeclarationHandle.Create($"{Module}.run_lane_eq_run"),
                H("All common budgets give the same complete observation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A positive fuel unit evaluates the actual composition and swap circuit and "
                    + "its private-head commit. The runner then reads that lane's latch. Continuing "
                    + "uses the new register and tape directly. A true or false halt returns the "
                    + "decision and both original terminal lists. Zero fuel records exhaustion. "
                    + "The equality is for every legal synchronized input and every finite budget. "
                    + "No other lane can select the observation time."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("loaded-values-and-divergence"),
                DeclarationHandle.Create($"{Module}.loaded_values_and_divergence"),
                H("The loaded execution preserves values and divergence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every partial-recursive program and input, the host's frozen loader "
                    + "sets up state zero and the full finite tape. Each halt is true and the "
                    + "fixed terminal readout supplies a source value. Conversely each source "
                    + "value is read from a halt after some finite budget. Divergence of the "
                    + "source means exhaustion for every finite budget of the local runner."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The execution between synchronization points consumes exactly one local edge per "
                + "reference tick. Host translation, loading and interpretation of the terminal "
                + "lists have their own costs. This construction leaves the realization of those "
                + "external operations by the same physical model open. A head scan outside the "
                + "four-symbol domain can lose a symbol fault under the modulo-four projection, "
                + "and the statements restrict the input to the legal tape domain.")),
            Paragraph(Text(
                "For the raw word interface, zero exchange gives at most eight simultaneous "
                + "matches among the twenty-four two-word table rows. One fixed shared exchange "
                + "matches all twenty-four. With the natural same-axis port encoding, the table "
                + "and physical action circuit both run on the local axis. This comparison counts "
                + "computation after the port representations are supplied.")))));
}
