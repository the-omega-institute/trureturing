using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeeussenHermite;

internal sealed class LabelledCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeeussenHermite/LabelledCount.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/govindarajan2012higher");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relabelling each skeleton onto its exact active support yields the A-triangle count on all labelled axes.",
        H("Counting on the active axes"),
        Blocks(
            Node("labelledcount-relabel", "Transport of labelled nodes", "relabel",
                "An injective axis labelling maps each multiset and hence each finite set of nodes injectively.", DescribeRole.Definition),
            Node("labelledcount-compressedskeletons", "Full-support skeletons", "compressedSkeletons",
                "Skeletons with at most m nodes on t labelled axes and every one of those axes active.", DescribeRole.Definition),
            Node("labelledcount-labelledcount-formula", "Exact labelled ideal enumeration", "labelledCount_formula",
                "For every r,m, A_m(r) is the sum over 0 ≤ t ≤ m of choose(r,t) times the sum over full-support skeletons K on t axes of choose(choose(r+1,2)-b,m-p), where p=|K| and b is the forced quadratic count. The support fiber is transported by the increasing bijection onto the chosen t-element axis set. If t exceeds r the binomial factor is zero.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
