using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class OboudiStarlikeOrderRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Graph/Polynomials/OboudiStarlikeOrderRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/oboudi2013starlikeorder");

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Par(Formula value) => Seq(Open, value, Close);

    private static Formula Implies(Formula premise, Formula body) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, body);

    private static Formula Conditions(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));

    private static Formula Statement()
    {
        Formula n = F.Id("n"), k = F.Id("k"), a = F.Id("a"), b = F.Id("b");
        Formula g = F.Id("G"), h = F.Id("H"), i = F.Id("i");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula indices = Call("Fin", k);
        Formula tuple = new Formula.TypeArrow(indices, nat);
        Formula graphs = Call("SimpleGraph", Call("Fin", n));
        Formula lowerBounds = All("i", indices, Par(Conditions(
            new Formula.Relation(Num(2), FormulaRelationOperator.LessThanOrEqual, Call("a", i)),
            new Formula.Relation(Num(2), FormulaRelationOperator.LessThanOrEqual, Call("b", i)))));
        Formula premises = Conditions(Call("Antitone", a), Call("Antitone", b), Par(lowerBounds),
            Call("IsTree", g), Call("IsTree", h), Equal(Call("maxDegree", g), k),
            Equal(Call("maxDegree", h), k), Call("HasArms", g, a), Call("HasArms", h, b));
        Formula order = new Formula.Logic(Call("LexGreater", a, b), FormulaLogicOperator.Iff,
            Call("GraphGreater", h, g));
        Formula claim = All("n", nat, All("k", nat, All("a", tuple, All("b", tuple,
            All("G", graphs, All("H", graphs, Implies(Par(premises), Par(order))))))));
        return Disp(new Formula.Not(Par(claim)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A ten-vertex counterexample to Oboudi's lexicographic comparison of starlike trees.",
        H("Oboudi's Conjecture 3 on starlike trees is false"),
        Blocks(Describe.Lean(
            DescribeId.Create("oboudi-starlike-order-result"),
            DeclarationHandle.Create(Gid + ".result"),
            H("Refutation of Conjecture 3"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Oboudi states the equivalence in arXiv:1303.3222v1, §6, Conjecture 3, "
                    + "printed p. 13. Both graphs are trees of order n and maximum degree k. "
                    + "The starlike-tree definition introducing Figure 3 is in §4, printed p. 6. "
                    + "HasArms means that a vertex equivalence labels the degree-k center by none "
                    + "and its complement by pairs consisting of an arm index and a position on "
                    + "that arm. The induced adjacency joins consecutive positions of the same arm. "
                    + "The path for entry a(i) has a(i) − 1 vertices, and likewise for b.")),
                Paragraph(Text("LexGreater uses a strictly greater entry at the first differing index. "
                    + "GraphGreater(H, G) requires distinct independence polynomials, with the polynomial "
                    + "of H at most that of G on the entire interval from the greatest real root of the "
                    + "polynomial of H to zero. The coefficient of degree r counts all r-element "
                    + "independent vertex subsets, including the empty subset for r = 0.")),
                Paragraph(Text("The tuples (6, 3, 3) and (5, 5, 2) give paths of orders (5, 2, 2) and "
                    + "(4, 4, 1) after center deletion. The first tuple leads lexicographically. "
                    + "The second polynomial minus the first is x⁴(1 + 3x), positive at −1/32. "
                    + "The greatest real root of the second polynomial is strictly below −1/32. "
                    + "The required inequality therefore fails at a point in its own comparison interval. "
                    + "The prefix sums cross, so Theorem 14 does not apply. The neighboring totality "
                    + "question for the graph order remains open here."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("oboudi-2013-starlike-tree-order"),
                ResolutionKind.Refuted)))));
}
