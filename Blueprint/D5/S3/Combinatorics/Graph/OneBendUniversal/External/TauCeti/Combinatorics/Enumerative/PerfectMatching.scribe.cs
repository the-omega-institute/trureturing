using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Combinatorics.Enumerative;

internal sealed class PerfectMatchingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/Enumerative/PerfectMatching.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a perfect matching represented by a fixed-point-free involutive permutation, twice its orbit count equals the cardinality of the ground type.",
        H("Orbit count of a perfect matching"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "two_mul_orbitCount"),
                H("Orbit count of a perfect matching"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a perfect matching represented by a fixed-point-free involutive permutation, twice its orbit count equals the cardinality of the ground type."))), DescribeRole.Theorem))));
}
