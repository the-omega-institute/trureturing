using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeeussenHermite;

internal sealed class SupportBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeeussenHermite/SupportBound.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/govindarajan2012higher");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each active axis belongs to a higher node and hence to a triple of axes. The three quadratic subnodes, including loops, span its coordinate vector.",
        H("Active axes and forced quadratic nodes"),
        Blocks(
            Node("supportbound-activeaxes", "Active labelled axes", "activeAxes",
                "The union of the supports of the nodes of the skeleton.", DescribeRole.Definition),
            Node("supportbound-forcedquadratics", "Forced quadratic nodes", "forcedQuadratics",
                "The degree-two members of the skeleton, with a repeated axis counted as a loop.", DescribeRole.Definition),
            Node("supportbound-activeaxes-le-forced", "Loop and triangle inequality", "activeAxes_le_forced",
                "For every skeleton K, its active-axis count is at most its forced degree-two count. If a higher node contains i,j,k, the incidence vectors of ij, ik and jk have sum with signs +,+,- equal to 2e_i. This holds with repeated axes as well as distinct ones. The span contains the independent active coordinate vectors, so there are at least as many quadratic nodes as active axes.", DescribeRole.Theorem),
            Node("supportbound-activeaxes-lt-card", "Strict support bound", "activeAxes_lt_card",
                "A nonempty skeleton also contains a higher-degree node. Its cardinality p is therefore strictly larger than its active-axis count t.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
