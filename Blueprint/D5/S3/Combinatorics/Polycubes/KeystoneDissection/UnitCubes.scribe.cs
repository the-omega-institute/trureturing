using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class UnitCubesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unit cubes in arbitrary position that fill a box, or any region without straight lines "
            + "whose boundary points have an integer coordinate, are cubes of the integer lattice.",
        H("Unit Cubes That Fill a Region"),
        Blocks(
            Paragraph(
                Text("Pack a rectangular box with unit cubes, without gaps. May some of the cubes be "
                    + "tilted? May they be shifted against each other by a fraction of a unit? In a box "
                    + "neither is possible.")),
            Paragraph(
                Text("Points of "),
                M(Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d"))),
                Text(" carry the Euclidean distance. A unit cube in arbitrary position is an image "),
                M(Varphi, Open, OpenBracket, D(0), Comma, Sp, D(1), CloseBracket, Caret, Grp(F.Id("d")), Close),
                Text(" under an isometry "),
                M(Varphi),
                Text(" of "),
                M(Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d"))),
                Text(", that is, under a rotation or reflection followed by a translation. The set of "
                    + "all isometries is "),
                M(Op("Isom"), Open, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close),
                Text(". For a set "),
                M(F.Id("S")),
                Text(" of points, "),
                M(Op("int"), Open, F.Id("S"), Close),
                Text(" is its interior and "),
                M(Op("bd"), Open, F.Id("S"), Close),
                Text(" its boundary. The set "),
                M(Op("union"), Open, F.Id("C"), Close),
                Text(" is the union of the members of a set "),
                M(F.Id("C")),
                Text(" of figures.")),
            Theorem("keystone-exists-eq-int-cube",
                "exists_eq_int_cube", "Cubes that fill a region without lines",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("C"), Sp, Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Close, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("S"), Sp, InMacro, Sp, F.Id("C"), Comma, Sp, SemiSpace, Exists,
                        Sp, Varphi, Sp, InMacro, Sp, Op("Isom"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Comma, Sp, SemiSpace, F.Id("S"), Sp, Eq, Sp, Varphi, Open,
                        OpenBracket, D(0), Comma, Sp, D(1), CloseBracket, Caret, Grp(F.Id("d")), Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("S"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp,
                        F.Id("C"), Comma, Sp, SemiSpace, F.Id("S"), Sp, Neq, Sp, F.Id("T"), Sp, Rightarrow, Sp,
                        Op("Disjoint"), Open, Op("int"), Open, F.Id("S"), Close, Comma, Sp, Op("int"), Open,
                        F.Id("T"), Close, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("p"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp,
                        Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace, F.Id("v"), Sp, Neq,
                        Sp, D(0), Sp, Rightarrow, Sp, Exists, Sp, F.Id("s"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("R")), Comma, Sp, SemiSpace, Neg, Open, F.Id("p"), Sp, Plus, Sp, F.Id("s"),
                        F.Id("v"), Sp, InMacro, Sp, Op("union"), Open, F.Id("C"), Close, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Op("bd"), Open,
                        Op("union"), Open, F.Id("C"), Close, Close, Comma, Sp, SemiSpace, Exists, Sp, F.Id("i"),
                        Comma, Sp, SemiSpace, F.Id("p"), Underscore, Grp(F.Id("i")), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("Z")), Close),
                    Row(2,
                        Rightarrow, Sp, Forall, Sp, F.Id("S"), Sp, InMacro, Sp, F.Id("C"), Comma, Sp, SemiSpace,
                        Exists, Sp, F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")),
                        Comma, Sp, SemiSpace, F.Id("S"), Sp, Eq, Sp, F.Id("x"), Sp, Plus, Sp, OpenBracket, D(0),
                        Comma, Sp, D(1), CloseBracket, Caret, Grp(F.Id("d")))),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The third line says that the region contains no complete straight line, the "
                        + "fourth that every boundary point has an integer coordinate. Unions of lattice "
                        + "cubes satisfy the fourth condition. The number of cubes may be infinite.")),
                Paragraph(
                    Text("Outline of the proof. Let "),
                    M(F.Id("v")),
                    Text(" be a normal vector of a facet of some cube, and suppose that "),
                    M(F.Id("v")),
                    Text(" is not parallel to a coordinate axis. Choose all cubes that have a facet "
                        + "with normal "),
                    M(F.Id("v")),
                    Text(". Apart from a null set, the lines in direction "),
                    M(F.Id("v")),
                    Text(" leave a chosen cube only through such facets. The other cubes and the "
                        + "boundary of the region have no facet with this normal, so almost no line in "
                        + "direction "),
                    M(F.Id("v")),
                    Text(" passes from a chosen cube to a cube of a different kind or out of the "
                        + "region. But every line leaves the region. Hence all cubes are parallel to the "
                        + "coordinate axes. The same argument, applied to the cubes whose corners have a "
                        + "given fractional part in one coordinate, shows that the corners are integral.")),
                Paragraph(
                    Text("Both conditions on the region are needed. The strip "),
                    M(OpenBracket, D(0), Comma, Sp, D(1), CloseBracket, Sp, Times, Sp, Mathbb, Grp(F.Id("R"))),
                    Text(" contains a line, all its boundary points have an integer coordinate, and it "
                        + "is filled by the squares "),
                    M(
                        OpenBracket, D(0), Comma, Sp, D(1), CloseBracket, Sp, Times, Sp, OpenBracket, F.Id("n"),
                        Sp, Plus, Sp, D(1), Slash, D(2), Comma, Sp, F.Id("n"), Sp, Plus, Sp, D(3), Slash, D(2),
                        CloseBracket),
                    Text(" with "),
                    M(F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))),
                    Text(". A single tilted cube contains no line, but its boundary has points without "
                        + "integer coordinates."))),
            Theorem("keystone-box-filled-by-cubes", "box_filled_by_cubes", "Boxes filled by unit cubes",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close, Open,
                        F.Id("C"), Sp, Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Close, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("S"), Sp, InMacro, Sp, F.Id("C"), Comma, Sp, SemiSpace, Exists,
                        Sp, Varphi, Sp, InMacro, Sp, Op("Isom"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Comma, Sp, SemiSpace, F.Id("S"), Sp, Eq, Sp, Varphi, Open,
                        OpenBracket, D(0), Comma, Sp, D(1), CloseBracket, Caret, Grp(F.Id("d")), Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("S"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp,
                        F.Id("C"), Comma, Sp, SemiSpace, F.Id("S"), Sp, Neq, Sp, F.Id("T"), Sp, Rightarrow, Sp,
                        Op("Disjoint"), Open, Op("int"), Open, F.Id("S"), Close, Comma, Sp, Op("int"), Open,
                        F.Id("T"), Close, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, D(0), Sp, Lt,
                        Sp, F.Id("n"), Underscore, Grp(F.Id("i")), Close, Sp, Land, Sp, Op("union"), Open,
                        F.Id("C"), Close, Sp, Eq, Sp, OpenBrace, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("R")), Caret, Grp(F.Id("d")), Sp, Mid, Sp, Forall, Sp, F.Id("i"), Comma, Sp,
                        SemiSpace, D(0), Sp, Leq, Sp, F.Id("p"), Underscore, Grp(F.Id("i")), Sp, Leq, Sp,
                        F.Id("n"), Underscore, Grp(F.Id("i")), Sp, CloseBrace),
                    Row(2,
                        Rightarrow, Sp, Open, Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, F.Id("n"),
                        Underscore, Grp(F.Id("i")), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Close, Sp, Land,
                        Sp, Forall, Sp, F.Id("S"), Sp, InMacro, Sp, F.Id("C"), Comma, Sp, SemiSpace, Exists, Sp,
                        F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Comma, Sp,
                        SemiSpace, F.Id("S"), Sp, Eq, Sp, F.Id("x"), Sp, Plus, Sp, OpenBracket, D(0), Comma, Sp,
                        D(1), CloseBracket, Caret, Grp(F.Id("d")))),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The sides of the box are arbitrary positive real numbers at first. That they "
                        + "are integers is part of the conclusion. No finiteness is assumed; it follows "
                        + "from the volume.")),
                Paragraph(
                    Text("As before all cubes are parallel to the axes. A generic line in the direction "
                        + "of an axis then passes through the box in a segment that is composed of "
                        + "pieces of length one, so the side of the box in this direction is an integer. "
                        + "Now the previous theorem applies."))))));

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
