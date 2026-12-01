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
                Blocks(Paragraph(Text("The colors array in the Lean definition lists 78 colors in increasing order of i, then of j. The row with first coordinate i starts at integer quotient i(25 - i) divided by 2. The lookup uses zero as its default, and every point in the patch has a corresponding array entry."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("twelve-row-lattice-chromatic-number"),
                DeclarationHandle.Create(Module + ".result"),
                H("The least number of colors is four"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 1 of Brouwer, Joe, Noble and Noble asks “What is the minimum number of colors needed to color the n-row triangular lattice such that no three points constituting the vertices of an equilateral triangle each receive the same color?” The result gives the value for twelve rows.")),
                    Paragraph(Text("For signed lattice differences x and y, the squared Euclidean distance is x² + xy + y². Given two vertices, a third vertex at equal distances is obtained by rotating their displacement by 60 degrees in either direction. The signed coordinate displacements are (x + y, −x) and (−y, x + y). The proof establishes that these exhaust the possibilities. Checking the array on the resulting 1,001 triples certifies that it is proper.")),
                    Paragraph(Text("The nine-row patch lies inside the twelve-row patch with the same embedding. If the palette contains at most three colors, its labels inject into Fin(3). Restricting a proper coloring to nine rows and injecting its labels would contradict the nine-row obstruction."))),
                DescribeRole.Theorem))));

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
        return Seq(Point, Eq, OpenBrace, Pair(i, j), InMacro, Sp, Nat, Caret, Grp(D(2)), Mid,
            i, Plus, j, Leq, D(1, 1), CloseBrace);
    }

    private static Formula EmbeddingFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        return Seq(Forall, Sp, Typed(Pair(i, j), Point), Comma, Sp,
            Call("embed", Pair(i, j)), Eq,
            Pair(Seq(i, Plus, new Formula.Fraction(j, D(2))),
                new Formula.Fraction(Seq(Sqrt, Grp(D(3)), j), D(2))));
    }

    private static Formula ProperFormula()
    {
        Formula k = F.Id("k"), c = F.Id("c"), p = F.Id("p"), q = F.Id("q"), r = F.Id("r");
        Formula Distance(Formula x, Formula y) => Call("dist", Call("embed", x), Call("embed", y));
        return new Formula.Aligned([
            Seq(Forall, Sp, Typed(k, Nat), Comma, Sp,
                Typed(c, new Formula.TypeArrow(Point, Call("Fin", k))), Comma, Sp,
                Call("Proper", c), Iff),
            Seq(Forall, Sp, Typed(Seq(p, Comma, q, Comma, r), Point), Comma, Sp,
                p, Neq, q, Implies, p, Neq, r, Implies, q, Neq, r, Implies),
            Seq(Distance(p, q), Eq, Distance(p, r), Implies,
                Distance(p, q), Eq, Distance(q, r), Implies),
            Seq(Neg, Parenthesized(Seq(Call("c", p), Eq, Call("c", q),
                Land, Call("c", p), Eq, Call("c", r))))
        ]);
    }

    private static Formula ColoringFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        var index = Seq(Call("div", Seq(i, Cdot, Parenthesized(Seq(D(2, 5), Minus, i))), D(2)), Plus, j);
        return Seq(Forall, Sp, Typed(Pair(i, j), Point), Comma, Sp,
            Call("coloring", Pair(i, j)), Eq, Call("lookup", Named("colors"), index, D(0)));
    }

    private static Formula ResultFormula()
    {
        Formula k = F.Id("k"), c = F.Id("c");
        var palettes = Seq(OpenBrace, Typed(k, Nat), Mid, Exists, Sp,
            Typed(c, new Formula.TypeArrow(Point, Call("Fin", k))), Comma, Sp,
            Call("Proper", c), CloseBrace);
        return Call("IsLeast", palettes, D(4));
    }
}
