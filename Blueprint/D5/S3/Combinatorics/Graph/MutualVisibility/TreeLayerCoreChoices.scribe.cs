using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class TreeLayerCoreChoicesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/fresanfigueroa2026mutualvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected induced cores with qualifying local neighbor choices index the components of every tree visibility layer with at least three tokens.",
        H("Core choices for tree visibility layers"),
        Blocks(
            Describe.Lean(DescribeId.Create("core-choice"), DeclarationHandle.Create(Prefix + "CoreChoice"),
                H("Qualifying neighbor choices"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A core is a nonempty connected induced subtree. At a core vertex of induced degree d, choose a subset of its outside neighbors. The minimum subset size is 3 − d for d at most one and zero otherwise. The union of the choices must have cardinality k."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("core-choice-layer-components"),
                DeclarationHandle.Create(Prefix + "coreChoiceEquivLayerComponents"),
                H("Equivalence with layer components"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k at least three, the equivalence sends a core and its choices to the component of the configuration consisting of the selected outside neighbors. The local lower bounds make the chosen core the hull of the branching vertices of the configuration's Steiner subtree. Each outside region has a unique attachment edge, so choices at distinct vertices are disjoint.")),
                    Paragraph(Text("Conversely, within its occupied region a token can slide toward the branch hull until it reaches the outside endpoint of the attachment edge. These slides preserve visibility. Iterating gives a representative with every token at such an endpoint. The branch hull and occupied regions are invariant along slides, so the representative recovers the core and the chosen neighbors uniquely."))),
                DescribeRole.Definition),
            Paragraph(Text("Theorem 5.5 of the cited paper describes the component of a supplied configuration as the Cartesian product of its occupied pendant subtrees. The core choices give an index for the entire set of components.")))));
}
