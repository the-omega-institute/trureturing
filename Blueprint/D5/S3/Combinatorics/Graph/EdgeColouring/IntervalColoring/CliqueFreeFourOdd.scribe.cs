using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring;

internal sealed class CliqueFreeFourOddDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact maximum span for finite K₅-free simple graphs at every odd order n ≥ 3.",
        H("The clique-restricted maximum interval edge-coloring span at odd order"),
        Blocks(
            Paragraph(Text(
                "Coloring n w labels exactly n vertices by Fin n and stores a finite set of increasing endpoint pairs. " +
                "The natural span w counts the colors used in the entire palette from 1 to w. " +
                "Properness makes the incident colors distinct at each vertex, and their consecutive interval has length equal to the vertex degree, which counts its neighbors. " +
                "Isolates count toward the order and have empty incident palettes. Disconnected graphs are allowed. " +
                "The underlying simple graph has an unordered edge for each stored pair. CliqueFree 5 excludes five pairwise adjacent vertices, so the clique number is at most four.")),
            Describe.Lean(
                DescribeId.Create("intervalcoloring-clique-free-four-odd-is-greatest"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeFourOdd.isGreatest_cliqueFree_of_odd"),
                H("The greatest attainable span at odd order"),
                StatementSource.FromAuthor(Disp(OddOptimumStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The integer quotient is exact because n is odd. IsGreatest gives a coloring at the stated span and bounds every attainable natural span. " +
                        "The carrier includes the edge-empty coloring at span zero. The maximum is positive, so it agrees with Lin’s M₄(n), which requires an edge.")),
                    Paragraph(Text(
                        "Each color class is a matching. At an even event cut with 2b active vertices, counting matching edges inside the active set bounds the triangular weight sum by the induced edge count. " +
                        "The Turán bound for K₅-free graphs bounds twice that sum by 3b². " +
                        "A discrete minimum principle compares the normalized cut potential with a quadratic, using a unit step at empty cuts. " +
                        "At the two cuts next to the boundaries the unit weight sum is at most one by integrality. The resulting endpoint correction gives 2w ≤ 3n − 4.")),
                    Paragraph(Text(
                        "The two-edge path attains span two on three vertices. Attaching a four-clique along a color-one edge adds two vertices and three colors while preserving the interval condition. " +
                        "The old vertices induce the old graph, and a clique containing either fresh vertex stays within the attachment. " +
                        "This attains the bound at every odd order n ≥ 3 and fills the r = 4 odd-order part of Lin’s §11 question. Lin’s Theorem 10.2 supplies the even-order case."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-2026-interval-edge-coloring-clique-free-four-odd"),
                    ResolutionKind.Proved)))));

    private static Formula OddOptimumStatement()
    {
        Formula nat = FormulaDsl.Id("Nat");
        Formula n = FormulaDsl.Id("n");
        Formula w = FormulaDsl.Id("w");
        Formula coloring = new Formula.Bind(
            FormulaQuantifier.Exists, FormulaIdentifier.Create("G"), Call("Coloring", n, w),
            Call("CliqueFree", Call("toSimpleGraph", FormulaDsl.Id("G")), new Formula.Number(5)));
        Formula spans = Seq(OpenBrace, w, Colon, Sp, nat, Sp, Mid, Sp, coloring, CloseBrace);
        Formula numerator = new Formula.Binary(
            new Formula.Binary(new Formula.Number(3), FormulaBinaryOperator.Multiply, n),
            FormulaBinaryOperator.Subtract, new Formula.Number(5));
        Formula optimum = new Formula.Fraction(numerator, new Formula.Number(2));
        Formula minimumOrder = new Formula.Relation(new Formula.Number(3), FormulaRelationOperator.LessThanOrEqual, n);
        return new Formula.Bind(
            FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
            Implies(minimumOrder, Implies(Call("Odd", n), Call("IsGreatest", spans, optimum))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. arguments]);

    private static Formula Implies(Formula condition, Formula conclusion) =>
        new Formula.Logic(condition, FormulaLogicOperator.Implies, conclusion);
}
