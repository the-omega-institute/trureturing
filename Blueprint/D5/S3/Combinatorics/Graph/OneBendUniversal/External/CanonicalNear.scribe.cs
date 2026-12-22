using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External;

internal sealed class CanonicalNearDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalNear.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/eppstein2024canonicalordering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite two-connected planar map of order n at least three, assume every nonouter facial orbit has length three and the designated outer orbit has a simple enumeration of length m at least three. There is a canonical ordering of order n whose final contour enumerates the prescribed upper outer boundary.",
        H("Canonical ordering of a near-triangulation"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "exists_canonicalOrdering_of_nearTriangulation"),
                H("Canonical ordering of a near-triangulation"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a finite two-connected planar map of order n at least three, assume every nonouter facial orbit has length three and the designated outer orbit has a simple enumeration of length m at least three. There is a canonical ordering of order n whose final contour enumerates the prescribed upper outer boundary."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("source-canonical-ordering"),
                DeclarationHandle.Create(Prefix + "CanonicalOrdering"),
                H("Canonical ordering and contours"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A canonical ordering indexes vertices by a finite bijection, starts with a triangle, and records for each subsequent vertex two boundary positions and the intervening earlier neighbors. Its successive contours give the ordered boundary updates."))), DescribeRole.Definition))));
}
