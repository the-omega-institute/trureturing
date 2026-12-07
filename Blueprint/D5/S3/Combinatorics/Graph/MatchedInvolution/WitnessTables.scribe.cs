using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class WitnessTablesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/WitnessTables.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit vertex assignments certify local edge-moving involutions.",
        H("Witness tables"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-witnesstables-localfast-of-witness"),
                DeclarationHandle.Create(Prefix + "localFast_of_witness"),
                H("Local fast of witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An explicit vertex assignment satisfying the involution, adjacency and edge-movement tests certifies a positive local-witness decision."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-witnesstables-usablefast-of-witness"),
                DeclarationHandle.Create(Prefix + "usableFast_of_witness"),
                H("Usable fast of witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At deficit eight, the connectivity, support and edge-bound test together with a valid explicit witness implies usability."))), DescribeRole.Theorem)),
        []));
}
