using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten;

internal sealed class CrossedHeinzDeterminantDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/CrossedHeinzDeterminant";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/HilbertOperators/sababhehbourin2026crossedheinz");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Crossed-Heinz weak log-majorization",
        H("Crossed-Heinz determinant violations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("crossed-heinz-sum"),
                DeclarationHandle.Create(Module + ".crossedHeinz"),
                H("The crossed sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The first summand multiplies the t-th power of A by the (1-t)-th power of B. "
                    + "The second multiplies the t-th power of B by the (1-t)-th power of A. "
                    + "The positive spectral calculus includes zero eigenvalues at each positive exponent."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("crossed-heinz-determinant-violation"),
                DeclarationHandle.Create(Module + ".crossedDeterminantCounterexample"),
                H("Strict determinant violation in dimension three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every real exponent strictly between zero and one other than one half, "
                    + "there are two complex positive semidefinite matrices of order three for which the crossed "
                    + "sum has strictly greater absolute determinant than their sum. A bordered construction "
                    + "reduces the scaled determinant comparison to quadratic forms in order two."))),
                DescribeRole.Theorem))));
}
