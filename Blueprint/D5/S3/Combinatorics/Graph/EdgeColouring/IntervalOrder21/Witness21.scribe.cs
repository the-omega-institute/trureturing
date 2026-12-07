using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21;

internal sealed class Witness21Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Witness21.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Attaching a four-clique along a color-1 edge increases order by two and span by three.",
        H("A span-34 coloring at order 21"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder21-witness21-prependk4"),
                DeclarationHandle.Create(Prefix + "prependK4"), H("Four-clique attachment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Given a Coloring n span and an existing ordered edge (u,v) of color 1, the construction returns a Coloring (n+2) (span+3). Old edges embed into the first n vertices and their colors increase by three. Five fixed rows represent the added edges on u, v and two fresh vertices. Their colors are 1, 2, 2, 3 and 3. The old attachment vertices gain colors 2 and 3, the fresh vertices have colors 1 through 3, and each other vertex keeps its shifted spectrum, including empty spectra. The proof verifies ordering, palette coverage, properness and exact interval spectra for arbitrary n and span."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-witness21-witness34"),
                DeclarationHandle.Create(Prefix + "witness34"), H("Attainment at order 21"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The frozen order-19 witness uses all 31 colors. Its coverage property supplies an existing color-1 edge. Four-clique attachment gives a nonempty Coloring 21 34."))), DescribeRole.Theorem))));
}
