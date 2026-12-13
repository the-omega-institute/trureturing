using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class CenteredGramColumnBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Information/GramGeometry/CenteredGramColumnBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A distinguished column bounds the squared centered Frobenius norm of a Hermitian matrix.",
        H("Centered Hermitian Gram mass from one column"),
        Blocks(Describe.Lean(
            DescribeId.Create("centered-gram-first-column"),
            DeclarationHandle.Create(Owner + "centered_first_column_bound"),
            H("Diagonal contrast and first-column mass"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Take a Hermitian matrix of size n+1, with n positive, and let m be its mean real " +
                "diagonal entry. The centered squared Frobenius norm bounds the first centered " +
                "diagonal square times 1+1/n plus twice the squared off-diagonal norm of the " +
                "first column. Cauchy–Schwarz accounts for the remaining n diagonal entries. " +
                "Hermiticity gives equal mass in the first column and first row."))),
            DescribeRole.Theorem))));
}
