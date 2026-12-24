using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class NormalizedQubitSpinLinkDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A compatible spin link between full-rank qubit densities has a unique middle rotation for each fixed spin lift.",
        H("Normalized qubit spin links"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-qubit-spin-link"),
                DeclarationHandle.Create(Owner + "blochFilter_iff_existsUnique_su2"),
                H("The special-unitary factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X and Y be positive definite complex two-by-two matrices of trace one. " +
                        "Use the positive square roots of their determinant-one lifts as the source and target boosts. " +
                        "For a fixed determinant-one spin matrix A, the Bloch filter carries the coordinate of X " +
                        "to that of Y if and only if A is the target boost times a special-unitary matrix " +
                        "times the inverse source boost. The middle matrix is unique for the given A.")),
                    Paragraph(Text(
                        "Normalize the congruence relation by the positive determinant square roots. " +
                        "Conjugating the resulting relation by the two boosts gives preservation of the identity, " +
                        "which characterizes the special-unitary middle matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-qubit-spin-link-trace-factor"),
                DeclarationHandle.Create(Owner + "blochFilter_traceFactor"),
                H("The trace factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a determinant-one spin matrix carrying a positive definite trace-one input X to a " +
                    "positive definite trace-one output Y under the Bloch filter, the trace of the unnormalized " +
                    "congruence is the positive square root of the ratio det X / det Y. " +
                    "Taking determinants of the congruence relation determines its positive scalar."))),
                DescribeRole.Theorem))));
}
