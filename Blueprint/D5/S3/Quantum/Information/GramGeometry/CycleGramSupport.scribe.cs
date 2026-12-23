using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class CycleGramSupportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Information/GramGeometry/CycleGramSupport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite Gram realization and the Schur rank formula apply to both cycle constructions.",
        H("Finite Gram realization and Schur rank"),
        Blocks(
            Node("gram-realization", "gram_realization", "Realize a Gram matrix at its rank",
                "A finite complex matrix is a Gram matrix in dimension n exactly when it is positive semidefinite with rank at most n. The columns of a positive semidefinite factor span a space of dimension equal to the matrix rank. Orthonormal coordinates on that span and zero padding produce a realization."),
            Node("rank-from-blocks-schur", "rank_fromBlocks_schur", "Rank after Schur elimination",
                "For a square block matrix over a field with invertible leading block B and off-diagonal blocks E and F, invertible triangular factors preserve rank. The reduced block diagonal matrix contributes the size of B and the rank of the Schur complement A − F B⁻¹ E."))));

    private static DocumentBlock Node(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create("cycle-support-" + id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
