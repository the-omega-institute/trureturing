using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class KazemnejadMiddleTreeDominationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/kazemnejad2023middleouterconnected");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite tree of order at least two has total outer-connected domination number of its "
            + "middle graph equal to its order exactly when it is a one-leaf corona of a tree.",
        H("Total outer-connected domination of middle graphs of trees"),
        Blocks(
            Describe.Lean(DescribeId.Create("kazemnejad-middle-graph"),
                DeclarationHandle.Create(Gid + ".middle"),
                H("Middle graph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The vertices are original vertices and original edges. "
                    + "Adjacency is incidence or adjacency of edges in the line graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("kazemnejad-total-outer-connected"),
                DeclarationHandle.Create(Gid + ".TotalOuterConnected"),
                H("Total outer-connected domination"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every vertex has a neighbor in the selected set, "
                    + "and the induced graph on its complement is connected."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("kazemnejad-domination-number"),
                DeclarationHandle.Create(Gid + ".gammaTC"),
                H("Minimum size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For finite nontrivial trees the feasible sizes form a "
                    + "nonempty set of natural numbers, and the infimum is its minimum."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("kazemnejad-leaf-corona"),
                DeclarationHandle.Create(Gid + ".leafCorona"),
                H("One-leaf corona"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Attach a distinct fresh leaf to each vertex of the base graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("kazemnejad-problem-3-13"),
                DeclarationHandle.Create(Gid + ".result"),
                H("Classification in Problem 3.13"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A connected complement in the middle graph determines a connected "
                        + "set of original vertices by retaining original vertices and the endpoints "
                        + "of retained edges. Acyclicity forces all internal edges of that set to "
                        + "occur in the complement. Each touched vertex must then have a neighbor "
                        + "outside the touched set by total domination.")),
                    Paragraph(Text("The minimum is twice the difference between the tree order and "
                        + "the largest size of a connected vertex set whose vertices all have "
                        + "an outside neighbor. Retaining all vertices and internal edges of a "
                        + "maximizing set attains that bound.")),
                    Paragraph(Text("Outside neighbors chosen at distinct vertices are distinct by "
                        + "acyclicity. At equality the chosen edges and the internal edges give a "
                        + "spanning tree. The base of a one-leaf corona gives the reverse implication.")),
                    Paragraph(Text("The two-vertex tree has minimum two and comes from a singleton "
                        + "base. The one-vertex input has no total dominating set."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kazemnejad-pahlavsay-palezzato-torielli-2023-problem-3-13"),
                    ResolutionKind.Proved))),
        anchors: [Anchor.ParseCanonical("lit/kazemnejad2023middleouterconnected")]));
}
