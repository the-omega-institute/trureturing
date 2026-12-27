using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class PlaneTilingsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.";

    private static readonly LibraryNoteRef Golomb =
        LibraryNoteRef.Create("D5/L/Convexity/golomb1954checkerboards");

    private static readonly LibraryNoteRef Trump =
        LibraryNoteRef.Create("D5/L/Convexity/trump2026a396671");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In the plane the number of tilings of a scaled L-tromino grows doubly exponentially, and "
            + "two is the only positive dimension in which scaled chairs or cubes without one cell can "
            + "have more than one tiling.",
        H("The Plane as the Exceptional Dimension"),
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
                Text("For "),
                M(F.Id("d"), Sp, Geq, Sp, D(1)),
                Text(", "),
                M(F.Id("d"), Sp, Neq, Sp, D(2)),
                Text(" a chair enlarged by a power of two has exactly one tiling by unit chairs, see "),
                Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff"),
                Text(". This section describes the plane, where the unit chairs are the L-trominoes. For "),
                M(F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore, Grp(D(2))),
                Text(" let")),
            new DocumentBlock.DisplayFormula(
                Rows(
                    Row(0,
                        F.Id("N"), Underscore, Grp(F.Id("o")), Open, F.Id("k"), Close, Sp, Eq, Sp, Lvert, Sp,
                        OpenBrace, Sp, Tau, Sp, Mid, Sp, Op("IsTiling"), Open, Tau, Comma, Sp, Op("double"),
                        Caret, Grp(F.Id("k")), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close, Close, Sp,
                        CloseBrace, Sp, Rvert, Sp, Quad, Sp, Open, F.Id("k"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Close))),
            Paragraph(
                Text("be the number of tilings of the L-tromino enlarged by the factor "),
                M(D(2), Caret, Grp(F.Id("k"))),
                Text(". These numbers are finite.")),
            Theorem("keystone-ncard-tilings-plane",
                "ncard_tilings_plane", "The number of tilings of a scaled L-tromino",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore, Grp(D(2)), Close,
                        Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("k"), Sp, Leq, Sp, D(1), Comma, Sp, SemiSpace, F.Id("N"),
                        Underscore, Grp(F.Id("o")), Open, F.Id("k"), Close, Sp, Eq, Sp, D(1), Close, Sp, Land,
                        Sp, F.Id("N"), Underscore, Grp(F.Id("o")), Open, D(2), Close, Sp, Eq, Sp, D(4, 0, 9),
                        Sp, Land, Sp, Open, Forall, Sp, F.Id("k"), Sp, Geq, Sp, D(2), Comma, Sp, SemiSpace,
                        D(4, 0, 9), Caret, Grp(D(4), Caret, Grp(F.Id("k"), Sp, Minus, Sp, D(2))), Sp, Leq, Sp,
                        F.Id("N"), Underscore, Grp(F.Id("o")), Open, F.Id("k"), Close, Close)),
                AssessedProvenance.FromRepo(Trump),
                Paragraph(
                    Text("The L-tromino and its double have one tiling. The next enlargement already has "),
                    M(D(4, 0, 9)),
                    Text(". After that the number of tilings grows at least like a double exponential in "),
                    M(F.Id("k")),
                    Text(", that is, exponentially in the number "),
                    M(D(3), Sp, Cdot, Sp, D(4), Caret, Grp(F.Id("k"))),
                    Text(" of cells.")),
                Paragraph(
                    Text("The lower bound is obtained by cutting the large figure into "),
                    M(D(4), Caret, Grp(F.Id("k"), Sp, Minus, Sp, D(2))),
                    Text(" L-shaped regions of scale four. Each of them can be tiled independently in "),
                    M(D(4, 0, 9)),
                    Text(" ways, and different choices give different tilings. The bound is not sharp. "
                        + "For "),
                    M(F.Id("k"), Sp, Eq, Sp, D(3)),
                    Text(" it is "),
                    M(D(4, 0, 9), Caret, Grp(D(4)), Sp, Eq, Sp, D(2, 7, 9, 8, 2, 9, 3, 2, 9, 6, 1)),
                    Text(", and the table of Trump gives "),
                    M(D(1, 9, 4, 6, 4, 9, 9, 3, 7, 0, 3, 1, 2, 1, 2, 4, 9)),
                    Text(" tilings.")),
                Paragraph(
                    Text("The value "),
                    M(D(4, 0, 9)),
                    Text(" appears in this table, sequence A396671 of the On-Line Encyclopedia of "
                        + "Integer Sequences, as the entry for the scale factor four. The proof given "
                        + "here evaluates a recursion inside the proof checker, see "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount"),
                    Text("."))),
            Theorem("keystone-existsunique-istiling-iff",
                "existsUnique_isTiling_iff", "Uniqueness fails only in the plane",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Close, Open, F.Id("k"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Close, Open, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore,
                        Grp(F.Id("d")), Close, Comma),
                    Row(1,
                        Op("ExistsUnique"), Open, Tau, Sp, Mapsto, Sp, Op("IsTiling"), Open, Tau, Comma, Sp,
                        Op("double"), Caret, Grp(F.Id("k")), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close,
                        Close, Close, Sp, Leftrightarrow, Sp, F.Id("d"), Sp, Neq, Sp, D(2), Sp, Lor, Sp,
                        F.Id("k"), Sp, Leq, Sp, D(1))),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("In particular, for a chair of positive dimension all enlargements have a "
                        + "unique tiling if and only if the dimension is not two. The tiling is then "
                        + "the "),
                    M(F.Id("k")),
                    Text("-fold dissection of "),
                    M(F.Id("K"), Underscore, Grp(F.Id("o"))),
                    Text(".")),
                Paragraph(
                    Text("The difference between the plane and higher dimensions is local. In dimension "
                        + "three and higher the shape of the boundary forces a chair into each block of "
                        + "side two, see "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock"),
                    Text(". That argument needs three different coordinate directions."))),
            Theorem("keystone-existsunique-istiling-cube-diff-singleton-iff",
                "existsUnique_isTiling_cube_diff_singleton_iff", "The cube without one cell",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Close, Open, F.Id("k"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Close, Open, F.Id("y"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace,
                        Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, D(0), Sp, Leq, Sp, F.Id("y"), Underscore,
                        Grp(F.Id("i")), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("k")), Close, Comma),
                    Row(1,
                        Op("ExistsUnique"), Open, Tau, Sp, Mapsto, Sp, Op("IsTiling"), Open, Tau, Comma, Sp,
                        OpenBrace, Sp, F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret,
                        Grp(F.Id("d")), Sp, Mid, Sp, Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, D(0), Sp, Leq,
                        Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("k")), Sp,
                        CloseBrace, Sp, Setminus, Sp, OpenBrace, Sp, F.Id("y"), Sp, CloseBrace, Close, Close),
                    Row(2,
                        Leftrightarrow, Sp, F.Id("d"), Sp, Neq, Sp, D(2), Sp, Lor, Sp, F.Id("k"), Sp, Leq, Sp,
                        D(2))),
                AssessedProvenance.FromRepo(Golomb),
                Paragraph(
                    Text("The removed cell may be any cell of the cube. A tiling is found from the "
                        + "largest scale downwards. The cube of side "),
                    M(D(2), Caret, Grp(F.Id("k"))),
                    Text(" is made of "),
                    M(D(2), Caret, Grp(F.Id("d"))),
                    Text(" cubes of half the side. One of them contains "),
                    M(F.Id("y")),
                    Text(". The others lose the cell next to the centre, and the lost cells form a "
                        + "chair. In the plane this construction is due to Golomb, who proved that a "
                        + "square board of side "),
                    M(D(2), Caret, Grp(F.Id("k"))),
                    Text(" without one cell can be tiled by L-trominoes.")),
                Paragraph(
                    Text("Outside the plane there is no other tiling. This follows by induction on "),
                    M(F.Id("k")),
                    Text(" from "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.insert_dissect_bijOn"),
                    Text(". In the plane the squares of side one, two and four without one cell also "
                        + "have one tiling. For side four this is a count of the sixteen cases, see "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount"),
                    Text(".")),
                Paragraph(
                    Text("From side eight on the tiling in the plane is not unique. A square of side "),
                    M(D(2), Caret, Grp(F.Id("k"))),
                    Text(" with "),
                    M(F.Id("k"), Sp, Geq, Sp, D(3)),
                    Text(" from which one cell was removed can be cut into L-shaped regions of scale "
                        + "four and one square of side four without a cell. The square has a tiling, and "
                        + "each L-shaped region has "),
                    M(D(4, 0, 9)),
                    Text(" tilings.")),
                Paragraph(
                    Text("For "),
                    M(F.Id("k"), Sp, Eq, Sp, D(0)),
                    Text(" the region is empty and the tiling has no pieces.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(int indentation, params Formula[] parts) =>
        Seq([Amp, .. Enumerable.Repeat(Quad, indentation).SelectMany(step => new[] { step, Sp }), .. parts]);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
