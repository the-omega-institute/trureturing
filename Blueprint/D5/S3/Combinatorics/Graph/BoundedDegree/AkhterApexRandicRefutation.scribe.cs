using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BoundedDegree;

internal sealed class AkhterApexRandicRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/akhterjamiltomescu2015extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected k-apex trees of order 4k − 1 violate the conjectured Randić upper bound for every k ≥ 2.",
        H("A counterexample family for the Randić bound on k-apex trees"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("akhter-jamil-tomescu-conjecture-one"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Conjecture 1"),
                StatementSource.FromAuthor(Disp(Conjecture())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every integer k ≥ 2, every finite connected simple graph G of order n ≥ 4k − 1 "
                    + "whose minimum number of vertex deletions leaving an induced tree is k is claimed to satisfy "
                    + "R(G) ≤ n/2 − (5 − 2√6)/6. Equality is claimed to hold exactly when all degrees "
                    + "are two or three and exactly two edges have unequal endpoint degrees. The index "
                    + "sums one reciprocal square root of the endpoint degree product per unordered edge, "
                    + "using the degrees in G."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("akhter-jamil-tomescu-conjecture-one-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("A path with independent apex vertices violates the upper bound"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(Conjecture())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Add k independent vertices to a path on 3k − 1 vertices. Join each endpoint "
                        + "to each of the first two apex vertices, and join consecutive blocks of "
                        + "interior vertices to their respective apex vertices in sizes 2, 1 and then "
                        + "3 for each remaining apex. The graph is connected and simple. Its first apex "
                        + "has degree four, all other vertices have degree three, and the graph has "
                        + "4k − 1 vertices and 6k − 1 edges.")),
                    Paragraph(Text(
                        "Deleting the apex set leaves the path. For any deletion set S of size s, "
                        + "subtract the sum of its degrees and add back the edges internal to S once. "
                        + "The surviving edge count minus the surviving order equals 2k − 2s − δ + e(S), "
                        + "where δ indicates that the first apex is deleted and e(S) counts the internal "
                        + "edges. If s < k, this difference is at least one, whereas a tree has one "
                        + "fewer edge than vertices.")),
                    Paragraph(Text(
                        "The four edges at the first apex contribute 1/√12 each and the remaining "
                        + "6k − 5 edges contribute 1/3 each. At order 4k − 1 the excess over the proposed "
                        + "bound is (2√3 − 1 − √6)/3. Since 2√6 < 5, squaring gives "
                        + "(1 + √6)² < 12, so the excess is positive. The theorem specializes the family "
                        + "at k = 2 to contradict the universal inequality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("akhter-jamil-tomescu-2015-k-apex-randic"),
                    ResolutionKind.Refuted))), []));

    private static Formula Conjecture()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var k = F.Id("k");
        var order = new Formula.Apply(Qualified("Fintype", "card"), [vertices]);
        var randic = Call("randic", graph);
        var orderAsReal = Parenthesized(Seq(order, Colon, Sp, Mathbb, Grp(F.Id("R"))));
        var correction = new Formula.Fraction(
            Seq(D(5), Sp, Minus, Sp, D(2), Sp, Sqrt, Grp(D(6))), D(6));
        var bound = Seq(new Formula.Fraction(orderAsReal, D(2)), Sp, Minus, Sp, correction);
        var minimumOrder = Seq(D(4), Sp, Cdot, Sp, k, Sp, Minus, Sp, D(1));
        var equality = new Formula.Logic(Rel(randic, FormulaRelationOperator.Equal, bound),
            FormulaLogicOperator.Iff, Call("HasEqualityProfile", graph));
        var thesis = new Formula.Logic(Rel(randic, FormulaRelationOperator.LessThanOrEqual, bound),
            FormulaLogicOperator.And, Parenthesized(equality));
        var graphConditions = new Formula.Logic(
            new Formula.Apply(Qualified("SimpleGraph", "Connected"), [graph]),
            FormulaLogicOperator.And, Call("IsKApexTree", graph, k));
        var orderConditions = new Formula.Logic(Rel(D(2), FormulaRelationOperator.LessThanOrEqual, k),
            FormulaLogicOperator.And, Rel(minimumOrder, FormulaRelationOperator.LessThanOrEqual, order));
        var assertion = new Formula.Logic(Parenthesized(orderConditions), FormulaLogicOperator.Implies,
            new Formula.Logic(Parenthesized(graphConditions), FormulaLogicOperator.Implies,
                Parenthesized(thesis)));

        return All("V", F.Id("Type"), Seq(Instance(Call("Fintype", vertices)), Sp,
            Instance(Call("DecidableEq", vertices)), Sp,
            All("G", Call("SimpleGraph", vertices),
                Seq(Instance(Call("DecidableRel", new Formula.Apply(Qualified("SimpleGraph", "Adj"), [graph]))),
                    Sp, All("k", Seq(Mathbb, Grp(F.Id("N"))), assertion)))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Qualified(string owner, string name) =>
        Seq(Operatorname, Grp(F.Id(owner), Dot, F.Id(name)));

    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket);

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
}
