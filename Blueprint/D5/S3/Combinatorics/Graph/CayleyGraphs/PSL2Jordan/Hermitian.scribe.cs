using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class HermitianDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Hermitian residue class", H("The Hermitian residue class"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-adjacency-ishermitian"),
                DeclarationHandle.Create(Prefix + "adjacency_isHermitian"), H("Inverse-closed connections"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q congruent to 1 modulo 4, a square root of −1 gives a determinant-one diagonal matrix conjugating the defining transvection to its inverse. Inverse-closure exchanges the source and target indices of the real adjacency."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-adjacency-diagonalizable"),
                DeclarationHandle.Create(Prefix + "adjacency_diagonalizable"), H("Unitary diagonalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q congruent to 1 modulo 4 the exact Cayley adjacency is unitarily diagonalizable over the complex numbers with real eigenvalues. The conditional premise in Question 4.2 applies to the other odd residue class."))),
                DescribeRole.Theorem)),
        []));
}
