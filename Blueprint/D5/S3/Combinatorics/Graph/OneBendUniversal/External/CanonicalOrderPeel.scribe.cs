using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External;

internal sealed class CanonicalOrderPeelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOrderPeel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/eppstein2024canonicalordering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Assume a finite two-connected near-triangulation of order at least four, an outer orbit enumerated by a period m at least three, distinct first vertices and exact coverage of the outer face. Remove a chordless outer vertex w different from both distinguished dart endpoints. Lift the original distinguished dart into the induced complementary graph, retaining both endpoints. The complementary graph is two-connected and every nonouter facial orbit still has third power fixing its darts. There is a period m-prime at least three for the new outer orbit, with injective first vertices and exact coverage of that orbit, and positions p less than q less than m-prime. Taking the first p+1 entries of the new upper contour, inserting w, and appending the new contour from position q gives the old upper contour. A remaining vertex is adjacent to w exactly when it occurs at some position from p through q inclusive.",
        H("Peeling a chordless outer vertex"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "peel_chordless_outer"),
                H("Peeling a chordless outer vertex"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Assume a finite two-connected near-triangulation of order at least four, an outer orbit enumerated by a period m at least three, distinct first vertices and exact coverage of the outer face. Remove a chordless outer vertex w different from both distinguished dart endpoints. Lift the original distinguished dart into the induced complementary graph, retaining both endpoints. The complementary graph is two-connected and every nonouter facial orbit still has third power fixing its darts. There is a period m-prime at least three for the new outer orbit, with injective first vertices and exact coverage of that orbit, and positions p less than q less than m-prime. Taking the first p+1 entries of the new upper contour, inserting w, and appending the new contour from position q gives the old upper contour. A remaining vertex is adjacent to w exactly when it occurs at some position from p through q inclusive."))), DescribeRole.Theorem))));
}
