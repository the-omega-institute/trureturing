using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External;

internal sealed class ShiftAlgorithmDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/ShiftAlgorithm.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/eppstein2024canonicalordering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A canonical ordering indexes vertices by a finite bijection, starts with a triangle, and records for each subsequent vertex two boundary positions and the intervening earlier neighbors. Its successive contours give the ordered boundary updates.",
        H("Canonical ordering and contours"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "CanonicalOrdering"),
                H("Canonical ordering and contours"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A canonical ordering indexes vertices by a finite bijection, starts with a triangle, and records for each subsequent vertex two boundary positions and the intervening earlier neighbors. Its successive contours give the ordered boundary updates."))), DescribeRole.Definition))));
}
