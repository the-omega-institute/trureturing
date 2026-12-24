using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral;

internal sealed class SpectralDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AdjacencyProduct/barrancabarrus2025doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bipartiteness of cospectral graphs",
        H("Bipartiteness of cospectral graphs"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "doubleStar"),
                H("A double star on finite labels"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The vertices zero and one are adjacent centres. The next a vertices are leaves of centre zero and the remaining b vertices are leaves of centre one."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "AreCospectral"),
                H("Equal adjacency spectra"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two finite simple graphs on the same finite vertex set have identical characteristic polynomials of their integer adjacency matrices."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "rank_eq_of_cospectral"),
                H("Adjacency rank from the spectrum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Cospectral finite simple graphs have equal real adjacency rank. Their real symmetric adjacency matrices are Hermitian and their multisets of eigenvalues agree."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-4"),
                DeclarationHandle.Create(Prefix + "trace_pow_eq_of_cospectral"),
                H("Closed-walk traces from the spectrum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each natural power the traces of the real adjacency matrices of cospectral finite simple graphs agree. Diagonalize both matrices using their Hermitian spectral theorems."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-5"),
                DeclarationHandle.Create(Prefix + "cospectral_star_coloring"),
                H("Bipartiteness of cospectral graphs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every graph on forty vertices cospectral with the double star whose centres have four and thirty-four leaves admits a proper Boolean vertex coloring. Odd closed-walk traces vanish in the double star, and a finite graph without odd closed walks is two-colorable."))), DescribeRole.Theorem))));
}
