using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class ThawinrakMagicPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/thawinrak2026preorderfilter");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A six-dimensional sum of trimmed coordinate simplices has a negative magic coefficient.",
        H("Magic positivity for bipartite sums"),
        Blocks(
            Describe.Lean(DescribeId.Create("magic-positivity-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Thawinrak's Conjecture 6.1"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The graph G ranges over finite bipartite graphs, and y ranges over all "
                    + "positive integral left weights. Each left neighborhood gives the convex "
                    + "hull of zero and its coordinate unit vectors. P is the Minkowski sum "
                    + "of these simplices weighted by y. The Ehrhart function ehrhart(P, t) "
                    + "counts the integer vectors in the scalar dilate tP. MagicPositive asserts "
                    + "that at every nonnegative integer t this count agrees with a magic-basis "
                    + "expression with nonnegative rational coefficients. The basis in dimension d "
                    + "consists of t to the power i times (1+t) to the power d-i, for i from "
                    + "zero through d."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("negative-magic-coefficient"),
                DeclarationHandle.Create(Owner + "result"),
                H("The coefficient at index five is negative"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Seq(Open, ClaimBody(), Close)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use the neighborhoods {1,2,4}, {1,2}, {3,4}, {2,4}, {1,5}, {3,5,6} "
                        + "and take every weight equal to one. The diagonal matching realizes "
                        + "the all-ones vector. Zero and the six unit vectors lie in the sum, "
                        + "giving dimension six.")),
                    Paragraph(Text(
                        "The lattice points of each dilate satisfy the right-coordinate Hall "
                        + "inequalities. The converse matches clones of demand coordinates to "
                        + "clones of left vertices. This produces an integer allocation within "
                        + "the simplices. In the given graph, fixing coordinates 1, 2, 4 and 6 "
                        + "gives an interval bound on each remaining coordinate and on their sum. "
                        + "Counting by translated triangles yields 1, 354, 6585, 46546, 202805, "
                        + "660416 and 1770069 at dilations zero through six. A rational linear "
                        + "combination of these evaluations extracts the coefficient of "
                        + "t to the fifth power times (1+t) and gives -1/6."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("thawinrak-2026-magic-positivity"),
                    ResolutionKind.Refuted))),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart"))]));

    private static Formula ClaimBody()
    {
        var g = F.Id("G");
        var y = F.Id("y");
        var one = new Formula.Number(1);
        var graphs = Seq(Operatorname, Grp(F.Id("BipartiteGraphs")));
        var weights = new Formula.Apply(Seq(Operatorname, Grp(F.Id("PositiveWeights"))), [g]);
        var baseline = new Formula.Apply(F.Id("P"), [g, one]);
        var polytope = new Formula.Apply(F.Id("P"), [g, y]);
        var premise = new Formula.Apply(Seq(Operatorname, Grp(F.Id("ContainsOnes"))), [baseline]);
        var conclusion = new Formula.Apply(Seq(Operatorname, Grp(F.Id("MagicPositive"))), [polytope]);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("G"), graphs,
            new Formula.Logic(premise, FormulaLogicOperator.Implies,
                new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("y"), weights, conclusion)));
    }
}
