using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring;

internal sealed class CliqueFreeSixOrderThreeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact maximum interval edge-coloring span of K₇-free simple graphs on 3g vertices for every g ≥ 1.",
        H("The clique-restricted maximum span at multiples of three"),
        Blocks(
            Paragraph(Text(
                "Coloring n w labels exactly n vertices by Fin n and stores edges as increasing endpoint pairs. " +
                "Every color from 1 to w occurs, and the distinct incident colors at each nonisolated vertex form a consecutive interval. " +
                "Isolates count toward the order and have empty palettes. The graph may be disconnected. " +
                "The underlying simple graph forgets the ordering of each pair. CliqueFree 7 excludes seven pairwise adjacent vertices.")),
            Describe.Lean(
                DescribeId.Create("intervalcoloring-clique-free-six-order-three-is-greatest"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree.isGreatest_cliqueFree_seven_of_three_mul"),
                H("The greatest attainable span at order 3g"),
                StatementSource.FromAuthor(Disp(OptimumStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "IsGreatest asserts attainment at 5g − 3 and an upper bound on every attainable natural span. " +
                        "The carrier allows the edge-empty coloring at span zero. Since 5g − 3 ≥ 2, the maximum equals Lin’s M₆(3g) over graphs with at least one edge.")),
                    Paragraph(Text(
                        "At an even event cut x with 2b active vertices, counting matching edges inside the active set bounds the sum T of triangular weights by the induced edge count. " +
                        "Turán’s bound for six parts and integrality give T ≤ ⌊5b²/3⌋. Rounding raises the lower bound on the normalized potential’s second difference by 4n when b is nonzero modulo three. " +
                        "For n = 3g compare against nx(n − x) plus 4n at the nonmultiples of three. The second difference of this correction is at most 4n at steps nonzero modulo three and is zero at other steps. " +
                        "At an empty cut a unit step has zero triangular weight. Both potentials vanish at the boundaries, so the discrete minimum principle gives the comparison at x = 1 and x = n − 1. " +
                        "The endpoint identity then gives 3w + 9 ≤ 5n.")),
                    Paragraph(Text(
                        "The two-edge path attains span two at g = 1. For g ≥ 2, a three-color initial block, g − 2 translated five-color blocks, and a four-color terminal block give 3g vertices and 5g − 3 colors. " +
                        "The block rows assign each edge a unique color, use every color, and give consecutive palettes at the shared vertices. Each row is a matching of at most three edges. " +
                        "The palettes of clique vertices intersect pairwise because each edge supplies a shared color. Their latest start belongs to every palette, so a seven-clique would require seven vertices incident with that color. A row meets at most six vertices.")),
                    Paragraph(Text(
                        "Lin’s Theorem 10.2 gives the upper bound at every order 3g and gives equality for even g, when 3g is even and six divides twice the order. " +
                        "Together, the two-edge path and the block schedule attain the bound for every g ≥ 1 and supply the odd-g family asked for in §11."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-2026-interval-edge-coloring-clique-free-six-order-three"),
                    ResolutionKind.Proved)))));

    private static Formula OptimumStatement()
    {
        Formula nat = FormulaDsl.Id("Nat");
        Formula g = FormulaDsl.Id("g");
        Formula w = FormulaDsl.Id("w");
        Formula order = new Formula.Binary(new Formula.Number(3), FormulaBinaryOperator.Multiply, g);
        Formula coloring = new Formula.Bind(
            FormulaQuantifier.Exists, FormulaIdentifier.Create("G"), Call("Coloring", order, w),
            Call("CliqueFree", Call("toSimpleGraph", FormulaDsl.Id("G")), new Formula.Number(7)));
        Formula spans = Seq(OpenBrace, w, Colon, Sp, nat, Sp, Mid, Sp, coloring, CloseBrace);
        Formula optimum = new Formula.Binary(
            new Formula.Binary(new Formula.Number(5), FormulaBinaryOperator.Multiply, g),
            FormulaBinaryOperator.Subtract, new Formula.Number(3));
        Formula positive = new Formula.Relation(new Formula.Number(1), FormulaRelationOperator.LessThanOrEqual, g);
        return new Formula.Bind(
            FormulaQuantifier.ForAll, FormulaIdentifier.Create("g"), nat,
            new Formula.Logic(positive, FormulaLogicOperator.Implies, Call("IsGreatest", spans, optimum)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);
}
