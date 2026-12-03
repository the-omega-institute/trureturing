using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class TriangularLatticeTwelveColoringDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/brouwerjoenoblenoble2024triangularlattice");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least size of a palette for the twelve-row triangular lattice is four.",
        H("Four colors on the twelve-row triangular lattice"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twelve-row-lattice-points"),
                DeclarationHandle.Create(Module + ".Point"),
                H("The twelve-row triangular patch"),
                StatementSource.FromAuthor(Disp(PointFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Both lattice coordinates are nonnegative integers. The bound on their sum includes the outer row."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twelve-row-lattice-embedding"),
                DeclarationHandle.Create(Module + ".embed"),
                H("Euclidean coordinates"),
                StatementSource.FromAuthor(Disp(EmbeddingFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Distances are taken in the real Euclidean plane. The two lattice directions have unit length and meet at 60 degrees."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twelve-row-lattice-proper-coloring"),
                DeclarationHandle.Create(Module + ".Proper"),
                H("Proper colorings"),
                StatementSource.FromAuthor(Disp(ProperFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every triple of distinct points with three equal Euclidean distances must use at least two colors. The condition applies to all orientations and side lengths."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twelve-row-lattice-coloring"),
                DeclarationHandle.Create(Module + ".coloring"),
                H("An explicit four-coloring"),
                StatementSource.FromAuthor(Disp(ColoringFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The colors array in the Lean definition lists 78 labels in Fin(4), in increasing order of i and then of j. The row with first coordinate i starts at the natural quotient of i(25 − i) by 2. Every point indexes an existing entry, so Lean's default label zero is never used as a fallback."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twelve-row-lattice-chromatic-number"),
                DeclarationHandle.Create(Module + ".result"),
                H("The least number of colors is four"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In §1, Question 1 of Brouwer, Joe, Noble and Noble asks for the minimum palette size f(n) on the n-row triangular lattice. This theorem settles its twelve-row instance f(12) = 4. Section 2 of the paper gives f(12) ≤ 5. Question 1 appears at https://arxiv.org/html/2405.12321v1#Thmquestion1")),
                    Paragraph(Text("For signed lattice differences x and y, the squared Euclidean distance is x² + xy + y². Given two distinct vertices, the third vertex of an equilateral triangle has displacement (x + y, −x) or (−y, x + y) from the first. The proof shows that these two 60-degree rotations exhaust the possibilities. Lean checks the colors on all 1,001 equilateral triples in the patch.")),
                    Paragraph(Text("The nine-row patch lies inside the twelve-row patch with the same embedding. If the palette contains at most three colors, its labels inject into Fin(3). Restricting a proper coloring to nine rows and injecting its labels would contradict the nine-row obstruction, so four colors are necessary."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("brouwer-joe-noble-noble-2024-triangular-lattice-question-1-n12"),
                    ResolutionKind.Proved)))));

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Point => Named("Point");
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Parenthesized(Formula expression) => Seq(Open, expression, Close);

    private static Formula Pair(Formula first, Formula second) =>
        Parenthesized(Seq(first, Comma, Sp, second));

    private static Formula Typed(Formula variable, Formula type) => Seq(variable, Colon, Sp, type);

    private static Formula PointFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        return Seq(Point, Sp, Eq, Sp, OpenBrace, Pair(i, j), Sp, InMacro, Sp, Nat, Caret, Grp(D(2)),
            Sp, Mid, Sp, i, Sp, Plus, Sp, j, Sp, Leq, Sp, D(1, 1), CloseBrace);
    }

    private static Formula EmbeddingFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        return Seq(Forall, Sp, Typed(Pair(i, j), Point), Comma, Sp,
            Call("embed", Pair(i, j)), Sp, Eq, Sp,
            Pair(Seq(i, Sp, Plus, Sp, new Formula.Fraction(j, D(2))),
                new Formula.Fraction(Seq(Sqrt, Grp(D(3)), j), D(2))));
    }

    private static Formula ProperFormula()
    {
        Formula k = F.Id("k"), c = F.Id("c"), p = F.Id("p"), q = F.Id("q"), r = F.Id("r");
        Formula Distance(Formula x, Formula y) => Call("dist", Call("embed", x), Call("embed", y));
        return new Formula.Aligned([
            Seq(Forall, Sp, Typed(k, Nat), Comma, Sp,
                Typed(c, new Formula.TypeArrow(Point, Call("Fin", k))), Comma, Sp,
                Call("Proper", c), Sp, Iff),
            Seq(Forall, Sp, Typed(Seq(p, Comma, q, Comma, r), Point), Comma, Sp,
                p, Sp, Neq, Sp, q, Sp, Implies, Sp, p, Sp, Neq, Sp, r, Sp, Implies, Sp,
                q, Sp, Neq, Sp, r, Sp, Implies),
            Seq(Distance(p, q), Sp, Eq, Sp, Distance(p, r), Sp, Implies, Sp,
                Distance(p, q), Sp, Eq, Sp, Distance(q, r), Sp, Implies),
            Seq(Neg, Sp, Parenthesized(Seq(Call("c", p), Sp, Eq, Sp, Call("c", q),
                Sp, Land, Sp, Call("c", p), Sp, Eq, Sp, Call("c", r))))
        ]);
    }

    private static Formula ColoringFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        var index = Seq(Call("div", Seq(i, Sp, Cdot, Sp, Parenthesized(Seq(D(2, 5), Sp, Minus, Sp, i))), D(2)),
            Sp, Plus, Sp, j);
        return Seq(Forall, Sp, Typed(Pair(i, j), Point), Comma, Sp,
            Call("coloring", Pair(i, j)), Sp, Eq, Sp, Named("colors"), OpenBracket, index, CloseBracket);
    }

    private static Formula ResultFormula()
    {
        Formula k = F.Id("k"), c = F.Id("c");
        var palettes = Seq(OpenBrace, Typed(k, Nat), Sp, Mid, Sp, Exists, Sp,
            Typed(c, new Formula.TypeArrow(Point, Call("Fin", k))), Comma, Sp,
            Call("Proper", c), CloseBrace);
        return Call("IsLeast", palettes, D(4));
    }
}
