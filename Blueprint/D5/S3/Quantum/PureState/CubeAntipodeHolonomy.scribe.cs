using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeHolonomyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeHolonomy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact success for orientation-reversing Bloch maps.",
        H("Exact success for orientation-reversing Bloch maps"),
        Blocks(
            Paragraph(Text("For an improper orthogonal transformation R of three real coordinates, the proper "
                    + "rotation −R has a unitary spinor lift. Conjugating the antipodal density by the "
                    + "lift applies R to the initial Bloch vector.")),
            Describe.Lean(
                DescribeId.Create("cube-antipode-improper-transport"),
                DeclarationHandle.Create(Module + "improper_bloch_transport"),
                H("The attainable probability profiles agree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every number of copies and every assigned probability on the promised states, a "
                    + "completely positive trace-nonincreasing branch realizes that profile with antipodal "
                    + "outputs exactly when a branch realizes the same profile with the improper "
                    + "orthogonal outputs. Conjugation by the lift transports a branch in one direction. "
                    + "Its adjoint transports a branch in the other direction. Both preserve trace."))),
                DescribeRole.Theorem))));
}
