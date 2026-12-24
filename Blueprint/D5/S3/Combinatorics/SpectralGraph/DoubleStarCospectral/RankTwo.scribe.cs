using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral;

internal sealed class RankTwoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AdjacencyProduct/barrancabarrus2025doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-four adjacency forces zero three-minors",
        H("Rank-four adjacency forces zero three-minors"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "Shape"),
                H("The four adjacency templates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The templates are a single edge, two disjoint edges, a path on four vertices and a path on five vertices, with a separate class for isolated vertices."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "classify"),
                H("Binary rank-two templates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A nonzero Boolean-valued bipartite matrix with all three-by-three minors zero admits one of the four templates. Each active class is occupied, each side only uses labels on its designated side or the isolated class, and the cross entries are exactly those of the template. A nonzero two-by-two minor gives the two pivot patterns. Completing the rows and columns using the vanishing three-minors yields the listed forms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "zeroThreeMinors_of_rank"),
                H("Rank-four adjacency forces zero three-minors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If a finite simple graph admits a proper Boolean coloring and its real adjacency rank is at most four, every three-by-three minor of its Boolean biadjacency matrix vanishes. Otherwise the corresponding real six-by-six permuted adjacency submatrix has the three-by-three block and its transpose on the diagonal and has rank six."))), DescribeRole.Theorem))));
}
