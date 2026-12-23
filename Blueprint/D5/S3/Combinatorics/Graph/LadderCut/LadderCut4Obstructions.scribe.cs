using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class LadderCut4ObstructionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Obstructions";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Blocked insertions into disconnected four-sets on circular and Möbius ladders.",
        H("Blocked insertions into disconnected four-sets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("blocked-four-set-insertion"),
                DeclarationHandle.Create(Module + ".Blocked"),
                H("Every one-vertex replacement is connected"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An insertion of w into T is blocked when replacing any vertex "
                    + "of T by w results in a set with no partition into two nonempty parts "
                    + "without crossing edges."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("blocked-four-set-path"),
                DeclarationHandle.Create(Module + ".BlockedPath"),
                H("An isolate and a three-vertex path"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four-set is an isolated vertex and an induced path "
                    + "on three vertices. The fresh vertex w is adjacent to the isolated vertex "
                    + "and both ends of the path, and misses the middle vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("blocked-four-set-characterization"),
                DeclarationHandle.Create(Module + ".blocked_iff_path_of_degree_le_three"),
                H("The path pattern characterizes blocked insertion at degree at most three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let G be a triangle-free simple graph with decidable vertex "
                        + "equality. Let T be a disconnected four-set and w a vertex outside T "
                        + "whose neighbor set is finite and whose degree is at most three. The "
                        + "insertion of w into T is blocked exactly when the path pattern holds.")),
                    Paragraph(Text("The degree bound ensures w misses some member of T. For all "
                        + "replacements to be connected, that missed vertex needs at least two "
                        + "neighbors in T. Disconnectedness forces the fourth vertex to be "
                        + "isolated, and triangle-freeness excludes an edge between the leaves. "
                        + "Deleting either leaf forces w to see the other. Deleting a path "
                        + "vertex forces w to see the isolate. Each resulting replacement is "
                        + "connected when these edges are present."))),
                DescribeRole.Theorem),
            Paragraph(Text("Order the ladder vertices along the first row, then back along the second "
                + "row. Every vertex except the first has an earlier neighbor, so a blocked "
                + "insertion before all four vertices can only use the first vertex. In the path "
                + "pattern, that vertex and the path form a square. The only two choices use "
                + "the squares on the first rung.")))));
}
