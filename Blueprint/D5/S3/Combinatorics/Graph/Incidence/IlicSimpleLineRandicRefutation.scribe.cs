using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Incidence;

internal sealed class IlicSimpleLineRandicRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Incidence/IlicSimpleLineRandicRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/ilic2026linegraphrandic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected simple graphs can have a line-graph Randić index below a quarter of their edge count.",
        H("A simple-graph counterexample to Ilić’s Randić bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Ilić’s universal assertion for simple graphs"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(F.Id("claim"),
                    FormulaLogicOperator.Iff, Paren(Assertion())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The second question of Problem 3.5 concerns connected finite simple graphs "
                    + "with at least two edges. L denotes the ordinary line graph. R sums over unordered edges "
                    + "the reciprocal square root of the product of their endpoint degrees."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("A family of simple counterexamples"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Paren(Assertion())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Start with a complete bipartite graph on parts of sizes k and n. Attach "
                    + "3k two-edge paths with fresh vertices at every vertex of the n-part. The input graph "
                    + "has 7kn edges. Core edges and the two successive path edges give line-graph vertices "
                    + "of degrees n + 4k − 2, 4k, and 1. These labels identify the vertices of the actual line "
                    + "graph. The sum over ordered adjacent labels counts each unordered line-graph edge twice.")),
                    Paragraph(Text("After division by kn, the contributions from two core edges, one core "
                    + "edge and one first path edge, two first path edges, and the two edges of a path are "
                    + "bounded by 1/2, 1/16, 9/8, and 1/16, respectively, when k is at least 576 and n is "
                    + "at least 576k. The core bound is strict, so the sum is strictly below 7/4. "
                    + "Taking k = 576 and n = 576 squared gives a finite counterexample."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ilic-2026-problem-35-simple-line-randic"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula Assertion()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var count = Call("card", Call("edgeSet", g));
        var bound = new Formula.Relation(new Formula.Fraction(count, D(4)), FormulaRelationOperator.LessThan,
            Call("R", Call("L", g)));
        var hypothesis = new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, count);
        var simple = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("G"),
            Call("SimpleGraph", v), Imp(Call("Connected", g), Imp(hypothesis, bound)));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("V"),
            new Formula.NamedConstant(FormulaIdentifier.Create("Type")),
            Seq(OpenBracket, Call("Fintype", v), CloseBracket, Comma, Sp, simple));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Paren(Formula body) => Seq(Open, body, Close);

    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(Paren(premise), FormulaLogicOperator.Implies, Paren(conclusion));
}
