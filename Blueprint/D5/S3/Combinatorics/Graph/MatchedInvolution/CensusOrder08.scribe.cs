using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder08Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder08.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 8, the certificate for any feasible transposition count covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target.",
        H("Census at order 8"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder08-order08"),
                DeclarationHandle.Create(Prefix + "order08"),
                H("Census at order 8"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 8, the certificate for any feasible transposition count covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target."))), DescribeRole.Theorem)),
        []));
}
