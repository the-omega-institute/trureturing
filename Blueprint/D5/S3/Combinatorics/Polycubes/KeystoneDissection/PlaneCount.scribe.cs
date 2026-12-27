using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class PlaneCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The square of side eight without one quadrant has exactly 409 tilings by L-trominoes.",
        H("Counting Tilings of an L-Shaped Region"),
        Blocks(
            Paragraph(
                Text("The notation is that of "),
                Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs"),
                Text(": cells are vectors of "),
                M(Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d"))),
                Text(", "),
                M(
                    F.Id("Q"), Underscore, Grp(F.Id("d")), Sp, Eq, Sp, OpenBrace, Sp, D(0), Comma, Sp, D(1), Sp,
                    CloseBrace, Caret, Grp(F.Id("d"))),
                Text(" is the block of side two, the unit chairs are the translates of "),
                M(
                    F.Id("K"), Underscore, Grp(F.Id("o")), Sp, Eq, Sp, F.Id("Q"), Underscore, Grp(F.Id("d")),
                    Sp, Setminus, Sp, OpenBrace, Sp, F.Id("o"), Sp, CloseBrace),
                Text(" for "),
                M(F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                Text(", a tiling is a partition into unit chairs, "),
                M(Op("double"), Open, F.Id("F"), Close),
                Text(" replaces every cell "),
                M(F.Id("z")),
                Text(" of "),
                M(F.Id("F")),
                Text(" by the block "),
                M(D(2), F.Id("z"), Sp, Plus, Sp, F.Id("Q"), Underscore, Grp(F.Id("d"))),
                Text(", and "),
                M(Op("dissect")),
                Text(" is the rule that cuts every chair, doubled in size, into "),
                M(D(2), Caret, Grp(F.Id("d"))),
                Text(" unit chairs. An exponent on "),
                M(Op("double")),
                Text(" or "),
                M(Op("dissect")),
                Text(" counts repetitions.")),
            Paragraph(
                Text("In the plane a unit chair is an L-tromino. The region "),
                M(Op("double"), Caret, Grp(D(2)), Open, F.Id("K"), Underscore, Grp(Mathbf, Grp(D(1))), Close),
                Text(" is the square of side eight without its upper right quadrant. It has "),
                M(D(4, 8)),
                Text(" cells, so a tiling has "),
                M(D(1, 6)),
                Text(" pieces. This section counts its tilings. Write "),
                M(F.Id("t"), Open, F.Id("R"), Close),
                Text(" for the number of tilings of a finite region "),
                M(F.Id("R")),
                Text(".")),
            Paragraph(
                Text("The count rests on one observation. Fix a cell "),
                M(F.Id("x")),
                Text(" of "),
                M(F.Id("R")),
                Text(". In every tiling exactly one piece covers "),
                M(F.Id("x")),
                Text(". After removing it, a tiling of the rest remains. Hence")),
            new DocumentBlock.DisplayFormula(
                Rows(
                    Row(0,
                        Forall, Open, F.Id("R"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(D(2)),
                        Comma, Sp, SemiSpace, Op("Finite"), Open, F.Id("R"), Close, Close, Open, F.Id("x"), Sp,
                        InMacro, Sp, F.Id("R"), Close, Comma, Sp, SemiSpace, F.Id("t"), Open, F.Id("R"), Close,
                        Sp, Eq, Sp, Sum, Underscore,
                        Grp(F.Id("T"), Sp, InMacro, Sp, F.Id("C"), Open, F.Id("R"), Comma, Sp, F.Id("x"), Close),
                        F.Id("t"), Open, F.Id("R"), Sp, Setminus, Sp, F.Id("T"), Close),
                    Row(0,
                        F.Id("C"), Open, F.Id("R"), Comma, Sp, F.Id("x"), Close, Sp, Eq, Sp, OpenBrace, Sp,
                        F.Id("T"), Sp, Subseteq, Sp, F.Id("R"), Sp, Mid, Sp, Op("IsChair"), Open, F.Id("T"),
                        Close, Sp, Land, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("T"), Sp, CloseBrace))),
            Paragraph(
                Text("where "),
                M(F.Id("t"), Open, Emptyset, Close, Sp, Eq, Sp, D(1)),
                Text(". At most twelve L-trominoes contain a given cell, so the sum is short.")),
            Paragraph(
                Text("A region inside the square of side eight is coded by a natural number below "),
                M(D(2), Caret, Grp(D(6, 4))),
                Text(". The binary digit in position "),
                M(D(8), F.Id("j"), Sp, Plus, Sp, F.Id("i")),
                Text(" says whether the cell "),
                M(Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                Text(" belongs to the region. Removing a piece becomes an operation on numbers. In each "
                    + "step the cell with the largest number is chosen, so that only pieces reaching "
                    + "back to smaller numbers have to be tried. An induction on the size of the code "
                    + "shows that the recursion on numbers counts tilings. The value for the region "
                    + "above is")),
            new DocumentBlock.DisplayFormula(
                Rows(
                    Row(0,
                        F.Id("t"), Open, Op("double"), Caret, Grp(D(2)), Open, F.Id("K"), Underscore,
                        Grp(Mathbf, Grp(D(1))), Close, Close, Sp, Eq, Sp, D(4, 0, 9)))),
            Paragraph(
                Text("The proof checker evaluates the recursion itself. No result of an external "
                    + "program is used. The number enters "),
                Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane"),
                Text(", where it is compared with the single tiling that exists in every other positive "
                    + "dimension.")),
            Paragraph(
                Text("The same recursion is evaluated for the sixteen squares of side four without one "
                    + "cell. The value is "),
                M(D(1)),
                Text(" each time. This is used in "),
                Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff"),
                Text("."))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling")),
        ]));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(int indentation, params Formula[] parts) =>
        Seq([Amp, .. Enumerable.Repeat(Quad, indentation).SelectMany(step => new[] { step, Sp }), .. parts]);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
