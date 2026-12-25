using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class BathRecirculationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite learner ring returns its first emitted chunk and distinguishes its gate update from that of a continuously clamped external input.",
        H("First recirculation and clamped gate equilibria"),
        Blocks(
            Describe.Lean(DescribeId.Create("first-wrap-gate-delta"),
                DeclarationHandle.Create(Owner + "first_wrap_gate_delta"),
                H("The first emitted chunk specifies the gate change relative to any clamped input"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix any three-axis law and any learner state. Let the state at tick k be the result of k updates. "
                        + "The incoming chunk of the tick-sixteen state equals the outgoing chunk of the tick-one state. "
                        + "On any axis, compare the tick-seventeen gate with the gate obtained from the tick-sixteen state using any externally supplied three-bit chunk. "
                        + "Their XOR is the bit at the selected row of the old stimulus given by the XOR of the corresponding lanes of the returned and externally supplied chunks; all other row positions in this difference are zero.")),
                    Paragraph(Text("Follow the first emitted chunk across the fifteen subsequent shifts. It moves one position downward per shift. "
                        + "Both updates have the same old gate, law and selected row, so the common terms cancel in their XOR. "
                        + "The lane and row insertion distribute over XOR. The result applies to initially empty, all-ones or arbitrary rings and compares gate tables only."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clamped-equilibrium-iff"),
                DeclarationHandle.Create(Owner + "clamped_equilibrium_iff"),
                H("The fixed gate state under every stimulus is exactly the bath-adjusted law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a law, a family of three four-bit gate tables, and an externally clamped three-bit chunk. "
                        + "Every stimulus leaves the gate tables unchanged if and only if each row equals the corresponding law bit XOR the bath bit for that axis. "
                        + "Each row is selected by some stimulus. A zero change at that row forces the emitted bit to be zero, and conversely this equality makes every selected-row change zero.")),
                    Paragraph(Text("A continuously clamped all-zero chunk gives the true law, while a continuously clamped all-one chunk gives its bitwise complement. "
                        + "A finite initially uniform ring supplies the prescribed chunk only during its fresh horizon. "
                        + "The classification concerns gate equilibria with external input and does not require the stimulus, frames or the closed ring to remain fixed."))),
                DescribeRole.Theorem))));
}
