using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class HermitianDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/razafimahatratra2026nondiagonalizable");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Hermitian residue class", H("The Hermitian residue class"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-adjacency-ishermitian"),
                DeclarationHandle.Create(Prefix + "adjacency_isHermitian"), H("Inverse-closed connections"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Proposition 2.2 gives inverse closure for a finite field F of cardinality q ≡ 1 mod 4. The formal proof uses a square root of −1 to construct a determinant-one diagonal matrix conjugating the defining transvection to its inverse. Inverse closure exchanges source and target, making the complex Section 2 adjacency matrix Hermitian."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-adjacency-diagonalizable"),
                DeclarationHandle.Create(Prefix + "adjacency_diagonalizable"), H("Unitary diagonalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The paper states diagonalizability for q ≡ 1 mod 4 as a consequence of Proposition 2.2. Mathlib's Hermitian spectral theorem gives the formal unitary diagonalization over ℂ with real diagonal entries."))),
                DescribeRole.Theorem)),
        []));
}
