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
                    ResolutionKind.Refuted)),
            Describe.Lean(DescribeId.Create("trimmed-simplex-budget"),
                DeclarationHandle.Create(Owner + "budget"),
                H("Coordinate budget"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a finite set I of coordinate indices and a real bound c, the budget is the set of real vectors x "
                    + "with every coordinate nonnegative, x j = 0 for j outside I, and the sum of all coordinates at most c. "
                    + "This is the repository's budget representation for Thawinrak's trimmed coordinate simplices."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("trimmed-simplex-budget-one"),
                DeclarationHandle.Create(Owner + "budget_one"),
                H("The trimmed simplex is the unit budget"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The convex hull of zero and the coordinate unit vectors indexed by I equals budget I 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("incident-left-labels"),
                DeclarationHandle.Create(Owner + "incident"),
                H("Left labels incident to a coordinate set"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For the neighborhood map G from left labels to finite coordinate sets, incident G J filters the set "
                    + "of all left labels i by the condition that some j in J belongs to G i."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coordinate-hall-capacity"),
                DeclarationHandle.Create(Owner + "hall"),
                H("Hall capacities for coordinate demands"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Given natural left weights w and natural coordinate demands x, hall G w x means that for every "
                    + "finite coordinate set J, the sum of x j over j in J is at most the sum of w i over i in incident G J. "
                    + "This is the right-coordinate capacity form used in the repository's lattice-point argument."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dilate-weighted-trimmed-sum"),
                DeclarationHandle.Create(Owner + "dilate_polytope"),
                H("Dilation scales every left weight"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a natural dilation t, the real scalar multiple of Thawinrak's weighted trimmed-simplex sum "
                    + "polytope G w equals polytope G with the natural weight t times w i at each left label i."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ehrhart-cardinality-of-hall-demands"),
                DeclarationHandle.Create(Owner + "ehrhart_eq_card_hall"),
                H("The Ehrhart count is the Hall capacity cardinality"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "At every natural dilation t, the Ehrhart count of Thawinrak's weighted trimmed-simplex sum is "
                    + "the cardinality of the subtype of natural coordinate vectors satisfying hall G with weights t times w i. "
                    + "The repository proof identifies integer allocations with the capacity inequalities using finite Hall matching."))),
                DescribeRole.Theorem)),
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
