using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder10Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder10.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 10, the certificate for any feasible transposition count covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target.",
        H("Census at order 10"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder10-order10"),
                DeclarationHandle.Create(Prefix + "order10"),
                H("Census at order 10"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 10, the certificate for any feasible transposition count covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target."))), DescribeRole.Theorem)),
        []));
}
