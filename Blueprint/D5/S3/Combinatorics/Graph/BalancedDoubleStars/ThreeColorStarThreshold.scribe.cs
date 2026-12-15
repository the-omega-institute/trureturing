using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class ThreeColorStarThresholdDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At the exact three-color star threshold, a Greenwood–Gleason blow-up avoids the double star.",
        H("Three-color counterexamples above the double-star order"),
        Blocks(
            Node("three-color-double-star-formula", "claim", "The proposed three-color formula",
                ClaimDefinition(),
                "Forces(3,G,n) means every three-coloring of the complete graph on n vertices "
                + "contains a vertex injection of G whose edges omit one common color. "
                + "Extra edges among the image vertices are allowed. The universal assertion "
                + "restricts Question 1.2 to positive ordered leaf counts and to the three-color "
                + "case specified in the final sentence of Problem 9.2, where the least star "
                + "forcing order is at least the order of the double star. "
                + "[Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · "
                + "[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)",
                DescribeRole.Definition),
            Node("three-color-double-star-refutation", "result", "Failure at one spare vertex",
                new Formula.Not(Op("claim")),
                "For every a at least four, take b = 2a + 2. On 3a + 4 vertices, split the "
                + "host into three parts of size a + 1 and one extra vertex. Use the part color "
                + "within each part and on its edges to the extra vertex. Between different parts "
                + "use the third color. Every vertex has a + 1 incident edges of each color, so "
                + "omitting any color leaves degree b. Restriction gives avoidance at smaller "
                + "orders. At 3a + 5 vertices or more, averaging the incident color degrees "
                + "gives b + 1 neighbors avoiding some color, so the least star forcing order "
                + "is 3a + 5. "
                + "At this order, reduce the host vertex labels modulo 16 and inherit the "
                + "Greenwood–Gleason color between distinct residue classes. Use color zero "
                + "within a class. The finite certificate gives two distinct common neighbors "
                + "in the omitted color for every eligible pair of centers, including when "
                + "they project to the same base vertex. Neither neighbor can appear in the "
                + "double-star copy, which would leave only one vertex unused. Restricting "
                + "the coloring rules out forcing at every smaller order as well. The uniform "
                + "comparison applied at a = 4 contradicts the universal assertion. "
                + "[Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1) · "
                + "[Lemma 2.2(C4)](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2)",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khamseh-safareh-2026-problem-9-2-three-color"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimDefinition()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var r = F.Id("r");
        var treeOrder = Seq(a, Plus, b, Plus, D(2));
        var star = Call("star", Seq(b, Plus, D(1)));
        var doubleStar = Call("doubleStar", a, b);
        var formula = Imp(LeOf(D(1), a), Imp(LeOf(a, b),
            Imp(LeastForcing(star, r), Imp(LeOf(treeOrder, r),
                LeastForcing(doubleStar, Call("max", r, treeOrder))))));
        return Seq(Op("claim"), Sp, Iff, Sp, All("a", All("b", All("r", formula))));
    }

    private static Formula LeastForcing(Formula graph, Formula order)
    {
        var n = F.Id("n");
        return new Formula.Logic(Forces(graph, order), FormulaLogicOperator.And,
            All("n", Imp(Forces(graph, n), LeOf(order, n))));
    }

    private static Formula Forces(Formula graph, Formula order) => Call("Forces", D(3), graph, order);
    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Op(name), [.. args]);
    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            Seq(Mathbb, Grp(F.Id("N"))), body);
    private static Formula LeOf(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static DocumentBlock Node(string id, string declaration, string title,
        Formula formula, string prose, DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
