using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class BabuProblem1Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/babu2025distance");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A minimum over cut-vertex open neighborhoods characterizes when the distance-two mutual-visibility coloring number of a finite block graph equals its clique partition number.",
        H("Distance-two visibility coloring of block graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("babu-problem-one-block-graphs"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1.result"),
                H("Cut-neighborhood minimum and equality criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "A block is a maximal connected subgraph whose deletion of any vertex leaves a preconnected graph. "
                        + "The hypothesis makes each block complete. It includes disconnected block graphs and the empty graph.")),
                    Paragraph(Text(
                        "A distance-two mutual-visibility class uses original-host geodesics of length at most two, with every internal vertex outside the class. "
                        + "For distinct endpoints the witnesses are an edge or a common neighbor outside the class. "
                        + "In a block graph each class is a clique or lies in the open neighborhood of a cut vertex.")),
                    Paragraph(Text(
                        "Every simple cycle has clique support, which yields chordality. Greedy simplicial elimination gives a clique cover and independent set of equal size on every induced remainder. "
                        + "Hereditary admissibility equates finite overlapping cover minima and partition minima.")),
                    Paragraph(Text(
                        "Write A for the cut vertices, N(S) for the union of open neighborhoods of S, and alpha for independence number. "
                        + "The minimum coloring number is the minimum of |S| + alpha(G minus N(S)) over S contained in A. "
                        + "The empty choice is feasible. Equality with the clique partition number holds precisely when every such choice decreases independence number by at most |S|.")),
                    Paragraph(Text(
                        "The formal result quantifies over finite vertex types, including the empty type. The incidence-tree linear-time decision method is a mathematical algorithm with finite computational corroboration."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("babu-bresar-lakshmanan-samadi-2025-problem-1"),
                    ResolutionKind.Proved))),
        []));
}
