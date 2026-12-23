using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class NativeCyclicSpinObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The right-axis lifts of one native six-cycle retain its signed spin after composition.",
        H("A cyclic obstruction for native spin lifts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("native-word"),
                DeclarationHandle.Create(Module + ".native_word"),
                H("The two octant gates realize the reference lift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Compose addresses 30030 and 6006 in that order. The left rotors multiply to the coordinate quaternion i and the right rotors multiply to the square of the positive octant rotor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("all-right-corrections"),
                DeclarationHandle.Create(Module + ".sixth_iterate"),
                H("The sixth iterate negates the spinor for every right-axis correction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Expand the iterated two-sided action using associativity. The sixth left power is minus one, and the conjugated sixth right power is one for each of the eight coordinate units."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-cyclic-section"),
                DeclarationHandle.Create(Module + ".no_cyclic_section"),
                H("The six-cycle has no multiplicative section in the lift family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A representation of the cyclic quotient sends its generator to a map with identity sixth iterate. Every lift in the specified right-axis family negates the input after six steps, and these two maps differ at the unit spinor."))),
                DescribeRole.Theorem))));
}
