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
                Blocks(Paragraph(Text("For a finite field F of cardinality q ≡ 1 mod 4, the complex Section 2 adjacency matrix is Hermitian. A square root of −1 gives a determinant-one diagonal matrix conjugating the defining transvection to its inverse, so inverse-closure exchanges source and target."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-adjacency-diagonalizable"),
                DeclarationHandle.Create(Prefix + "adjacency_diagonalizable"), H("Unitary diagonalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of cardinality q ≡ 1 mod 4, the complex Section 2 adjacency matrix has a unitary diagonalization with real diagonal entries."))),
                DescribeRole.Theorem)),
        []));
}
