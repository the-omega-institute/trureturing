using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight;

internal sealed class SharpSupportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/SharpSupport.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An even number of independent edges admits an edge-moving involution and attains the support bound.",
        H("Sharp support"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-sharpsupport-support-bound-attained-by-matching"),
                DeclarationHandle.Create(Prefix + "support_bound_attained_by_matching"),
                H("Support bound attained by matching"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each even deficit d, a support class with d edges and exactly 2d vertices exists, represented by d independent edges whose copies can be exchanged in pairs."))), DescribeRole.Theorem)),
        []));
}
