using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class SquareRulesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Of the 65536 binary rules on the plane whose window is a square of four cells, exactly 24 satisfy "
            + "the scale law at 2 and at 3, and these satisfy it at every scale.",
        H("All Exact Rules with a Two by Two Window"),
        Blocks(
            Paragraph(Text("The new colour of a cell of the plane is computed from four cells: the cell itself, its right "
                + "neighbour, its upper neighbour, and the cell diagonally above to the right. They are called a, "
                + "b, c, d in this order. A rule of this kind is a Boolean function of four variables, so there "
                + "are 65536 rules. This page lists those that look the same after an enlargement.")),
            Definition("tables", "SquareTable", "Tables",
                StatementSource.FromAuthor(Rows(
                    Seq(Op("SquareTable"), Eq, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Sp, To, Sp, OpenBrace,
                        D(0), Comma, Sp, D(1), CloseBrace, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
                        Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Sp, To, Sp, OpenBrace, D(0), Comma,
                        Sp, D(1), CloseBrace))),
                "A table takes the four symbols a, b, c, d one after the other and returns the new symbol."),
            Definition("square-rule", "squareRule", "The rule of a table",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("g"), Sp, InMacro, Sp, Op("SquareTable"), Comma, Sp, SemiSpace, F.Id("x"),
                        Colon, Sp, Z, Caret, D(2), Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma,
                        Sp, SemiSpace, F.Id("u"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp, Z, Comma),
                    Seq(Quad, Sp, F.Id("R"), Underscore, F.Id("g"), Open, F.Id("x"), Close, Open, F.Id("u"), Comma,
                        Sp, F.Id("v"), Close, Eq, F.Id("g"), Open, F.Id("x"), Open, F.Id("u"), Comma, Sp, F.Id("v"),
                        Close, Comma, Sp, F.Id("x"), Open, F.Id("u"), Plus, D(1), Comma, Sp, F.Id("v"), Close, Comma,
                        Sp, F.Id("x"), Open, F.Id("u"), Comma, Sp, F.Id("v"), Plus, D(1), Close, Comma, Sp, F.Id("x"),
                        Open, F.Id("u"), Plus, D(1), Comma, Sp, F.Id("v"), Plus, D(1), Close, Close))),
                "Different tables give different rules, because every combination of four symbols occurs in some "
                + "picture."),
            Definition("exact-tables", "exactTables", "The 24 tables",
                StatementSource.FromAuthor(Rows(
                    Seq(Op("exactTables"), Eq, OpenBrace, D(0), Comma, Sp, SemiSpace, D(1), Comma, Sp, SemiSpace,
                        F.Id("a"), Comma, Sp, SemiSpace, F.Id("b"), Comma, Sp, SemiSpace, F.Id("c"), Comma, Sp,
                        SemiSpace, F.Id("d"), Comma),
                    Seq(Quad, Sp, F.Id("a"), Sp, Lor, Sp, F.Id("b"), Comma, Sp, SemiSpace, F.Id("a"), Sp, Land, Sp,
                        F.Id("b"), Comma, Sp, SemiSpace, F.Id("c"), Sp, Lor, Sp, F.Id("d"), Comma, Sp, SemiSpace,
                        F.Id("c"), Sp, Land, Sp, F.Id("d"), Comma, Sp, SemiSpace, F.Id("a"), Sp, Lor, Sp, F.Id("c"),
                        Comma, Sp, SemiSpace, F.Id("a"), Sp, Land, Sp, F.Id("c"), Comma, Sp, SemiSpace, F.Id("b"), Sp,
                        Lor, Sp, F.Id("d"), Comma, Sp, SemiSpace, F.Id("b"), Sp, Land, Sp, F.Id("d"), Comma),
                    Seq(Quad, Sp, F.Id("a"), Sp, Lor, Sp, F.Id("b"), Sp, Lor, Sp, F.Id("c"), Sp, Lor, Sp, F.Id("d"),
                        Comma, Sp, SemiSpace, F.Id("a"), Sp, Land, Sp, F.Id("b"), Sp, Land, Sp, F.Id("c"), Sp, Land,
                        Sp, F.Id("d"), Comma),
                    Seq(Quad, Sp, F.Id("a"), Sp, F.Id("c"), Sp, Lor, Sp, F.Id("b"), Sp, F.Id("d"), Comma, Sp,
                        SemiSpace, F.Id("a"), Sp, F.Id("c"), Sp, Lor, Sp, F.Id("b"), Sp, F.Id("d"), Sp, Lor, Sp,
                        F.Id("b"), Sp, F.Id("c"), Comma, Sp, SemiSpace, F.Id("a"), Sp, F.Id("c"), Sp, Lor, Sp,
                        F.Id("b"), Sp, F.Id("d"), Sp, Lor, Sp, F.Id("a"), Sp, F.Id("d"), Comma, Sp, SemiSpace,
                        F.Id("a"), Sp, F.Id("c"), Sp, Lor, Sp, F.Id("b"), Sp, F.Id("d"), Sp, Lor, Sp, F.Id("b"), Sp,
                        F.Id("c"), Sp, Lor, Sp, F.Id("a"), Sp, F.Id("d"), Comma),
                    Seq(Quad, Sp, F.Id("a"), Sp, F.Id("b"), Sp, Lor, Sp, F.Id("c"), Sp, F.Id("d"), Comma, Sp,
                        SemiSpace, F.Id("a"), Sp, F.Id("b"), Sp, Lor, Sp, F.Id("c"), Sp, F.Id("d"), Sp, Lor, Sp,
                        F.Id("b"), Sp, F.Id("c"), Comma, Sp, SemiSpace, F.Id("a"), Sp, F.Id("b"), Sp, Lor, Sp,
                        F.Id("c"), Sp, F.Id("d"), Sp, Lor, Sp, F.Id("a"), Sp, F.Id("d"), Comma, Sp, SemiSpace,
                        F.Id("a"), Sp, F.Id("b"), Sp, Lor, Sp, F.Id("c"), Sp, F.Id("d"), Sp, Lor, Sp, F.Id("b"), Sp,
                        F.Id("c"), Sp, Lor, Sp, F.Id("a"), Sp, F.Id("d"), CloseBrace))),
                "A product such as a c stands for the AND of a and c. The list contains the two constants, the four "
                + "shifts, the OR and the AND over the two rows, the two columns and the whole square, and eight mixed "
                + "rules. Among the mixed rules, a c or b d is the maximum over the two columns of the minimum in a "
                + "column. If b c and a d are added to it, the result is the minimum over the two rows of the maximum "
                + "in a row."),
            Theorem("square-window-classification", "squareRule_tfae", "Three equivalent conditions",
                Rows(
                    Seq(Forall, Sp, F.Id("g"), Sp, InMacro, Sp, Op("SquareTable"), Comma),
                    Seq(Quad, Sp, Open, Fn("ScaleLaw", Seq(F.Id("R"), Underscore, F.Id("g")), D(2)), Sp, Land, Sp,
                        Fn("ScaleLaw", Seq(F.Id("R"), Underscore, F.Id("g")), D(3)), Sp, Leftrightarrow, Sp, Forall,
                        Sp, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(1), Sp, Leq, Sp, F.Id("b"), Sp,
                        Rightarrow, Sp, Fn("ScaleLaw", Seq(F.Id("R"), Underscore, F.Id("g")), F.Id("b")), Close),
                    Seq(Quad, Sp, Land, Sp, Open, Fn("ScaleLaw", Seq(F.Id("R"), Underscore, F.Id("g")), D(2)), Sp,
                        Land, Sp, Fn("ScaleLaw", Seq(F.Id("R"), Underscore, F.Id("g")), D(3)), Sp, Leftrightarrow, Sp,
                        F.Id("g"), Sp, InMacro, Sp, Op("exactTables"), Close)),
                AssessedProvenance.FromRepo(),
                "Twenty of the tables are nested maxima and minima, and the criterion for nested rules gives the law "
                + "at every scale. The other four, for instance a c or b d or b c, lie between two nested rules that "
                + "satisfy the law. The two nested rules differ only on the squares in which exactly two diagonal cells "
                + "are 1. For these two patterns the evolution of the enlarged picture is written down explicitly: in b "
                + "steps the corner of the four blocks moves through the block below, and at the end the block has the "
                + "right colour.",
                "That no other table occurs is a finite question. When the window has two cells in each direction, "
                + "the value of the b-th iterate in a block of side b depends on four blocks only. So the law at 2 and "
                + "3 is a finite system of conditions on the 16 entries of the table. A search that fixes the entries "
                + "one at a time and discards a partial table as soon as a condition fails ends with the 24 tables. The "
                + "search is evaluated inside the proof checker."),
            Theorem("square-window-count", "ncard_squareRule_scaleLaw", "There are 24 rules",
                Rows(
                    Seq(Lvert, Sp, OpenBrace, F.Id("F"), Colon, Sp, Open, Z, Caret, D(2), Sp, To, Sp, OpenBrace, D(0),
                        Comma, Sp, D(1), CloseBrace, Close, Sp, To, Sp, Open, Z, Caret, D(2), Sp, To, Sp, OpenBrace,
                        D(0), Comma, Sp, D(1), CloseBrace, Close, Sp, Mid),
                    Seq(Quad, Sp, Exists, Sp, F.Id("g"), Sp, InMacro, Sp, Op("SquareTable"), Comma, Sp, SemiSpace,
                        F.Id("F"), Eq, F.Id("R"), Underscore, F.Id("g"), Sp, Land, Sp,
                        Fn("ScaleLaw", F.Id("F"), D(2)), Sp, Land, Sp, Fn("ScaleLaw", F.Id("F"), D(3)), CloseBrace,
                        Sp, Rvert, Sp, Eq, D(2, 4))),
                AssessedProvenance.FromRepo(),
                "The count is a count of rules as maps on pictures. The 24 tables in the list are pairwise different, "
                + "and different tables give different rules.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, StatementSource source,
        params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title), source,
            AssessedProvenance.FromRepo(), Blocks([.. prose.Select(text => Paragraph(Text(text)))]),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);
}
