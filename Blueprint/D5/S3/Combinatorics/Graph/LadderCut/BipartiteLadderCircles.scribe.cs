using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class BipartiteLadderCirclesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/agarwalbasakdubeyghosh2026laddercuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bipartite codimension-three ladder cut complex has the homotopy type of two circles.",
        H("Three-vertex cuts in circular and Möbius ladders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bipartite-ladder-cycles-homeomorphism"),
                DeclarationHandle.Create(Owner + "cyclesHomeomorph"),
                H("The two labeled cycles realize two circles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On an edge from column i to its cyclic successor, assign "
                    + "coordinates 1 minus t and t at the two endpoints. The two copies carry different "
                    + "color labels. Consecutive interval endpoints glue at precisely their shared "
                    + "vertex. After endpoint normalization, each positive starting coordinate belongs to "
                    + "the other edge in any coincident pair. This forces equal colors and equal starting "
                    + "columns, since the cyclic successor has no orbit of length two. The map is a continuous bijection "
                    + "from the compact disjoint sum of the glued intervals to the Hausdorff realization."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bipartite-ladder-cut-two-circles"),
                DeclarationHandle.Create(Owner + "result"),
                H("The bipartite codimension-three branch of Question 9.2"),
                StatementSource.FromAuthor(Result()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let n be at least five. The circular seam is allowed at even n "
                        + "and the Möbius seam at odd n. A face of the cut complex is a nonempty "
                        + "subset of a triple of deleted vertices whose surviving induced graph is "
                        + "disconnected. The graph has 2n vertices, so the surviving set has size 2n minus 3.")),
                    Paragraph(Text("A full surviving column has its rung and a singleton column is connected. "
                        + "An empty column leaves a connected run because deletion of the two vertices "
                        + "there leaves at most one further deletion. If all columns survive, two "
                        + "missing rail transitions must share a column. Otherwise they require four "
                        + "distinct deletions. The surviving vertex in the shared column is isolated, "
                        + "so the deleted triple is its complete neighborhood.")),
                    Paragraph(Text("Each neighborhood triangle has a free edge joining its two rail "
                        + "neighbors. Removing these pairs leaves exactly the edges from each column "
                        + "to its successor in the same bipartition color. The successor visits each "
                        + "column once before returning. Relabeling between rows and colors and "
                        + "composing the elementary deformations with the cycle homeomorphism yields "
                        + "a homotopy equivalence of the original cut realization with two circles."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("agarwal-et-al-2026-bipartite-ladder-cuts"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Result()
    {
        var n = F.Id("n");
        var seam = F.Id("s");
        var allowed = new Formula.Logic(
            new Formula.Relation(D(5), FormulaRelationOperator.LessThanOrEqual, n),
            FormulaLogicOperator.And,
            Call("Allowed", n, seam));
        var target = Call("Nonempty", Call("HomotopyEquiv",
            Call("Realization", Call("SourceCut", n, seam)),
            Call("Sum", F.Id("Circle"), F.Id("Circle"))));
        return Disp(new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("s"), F.Id("Bool"),
                new Formula.Logic(allowed, FormulaLogicOperator.Implies, target))));
    }
}
