using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class ChunkCoverageDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coverage of lists extends to concatenation and to larger representative lists containing a checked selection.",
        H("Chunk coverage"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-chunkcoverage-covers-append"),
                DeclarationHandle.Create(Prefix + "covers_append"),
                H("Covers append"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two covered lists have a covered concatenation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-chunkcoverage-covers-selectnext"),
                DeclarationHandle.Create(Prefix + "covers_selectNext"),
                H("Covers select next"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Coverage by a checked selection of representatives implies coverage by the full next list."))), DescribeRole.Theorem)),
        []));
}
