using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class WallImagesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/WallImages.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a binary rule of finite radius on the line whose scales contain close pairs, the image of a "
            + "configuration with one wall is constant or has again one wall, and the images of all constants and "
            + "walls fall into three cases.",
        H("How a Rule with Close Scales Moves a Single Wall"),
        Blocks(
            Paragraph(Text("A wall on the line is a picture with one colour to the left of a point and the other colour "
                + "from that point on. Such a picture does not change under an enlargement with the wall at the "
                + "origin. This makes it a good probe: b steps on the wall give the enlarged picture of one step.")),
            Paragraph(Text("If b and b + t are both scales and t is small, then t further steps must turn an enlargement "
                + "by b into the enlargement by b + t of the same picture. In t steps nothing travels farther "
                + "than r t cells, where r is the radius of the rule, and this is little compared with b. The "
                + "walls of the enlarged image are at least b cells apart, so near each of them the rule sees a "
                + "single wall during all these steps. This leaves very few possibilities.")),
            Definition("rules-of-finite-radius", "HasRadius", "Rules of radius r",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("r"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp,
                        OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Sp, To, Sp, OpenBrace, D(0),
                        Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, Quad, Sp,
                        Fn("HasRadius", F.Id("r"), F.Id("F")), Sp, Leftrightarrow),
                    Seq(Quad, Sp, Open, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Colon, Sp, Z, Sp, To, Sp,
                        OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("i"), Sp, InMacro,
                        Sp, Z, Comma, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Z, Comma, Sp,
                        SemiSpace, F.Id("i"), Minus, F.Id("r"), Sp, Leq, Sp, F.Id("j"), Sp, Land, Sp, F.Id("j"), Sp,
                        Leq, Sp, F.Id("i"), Plus, F.Id("r"), Sp, Rightarrow, Sp, F.Id("x"), Open, F.Id("j"), Close,
                        Eq, F.Id("y"), Open, F.Id("j"), Close, Close),
                    Seq(Quad, Sp, Quad, Sp, Rightarrow, Sp, F.Id("F"), Open, F.Id("x"), Close, Open, F.Id("i"), Close,
                        Eq, F.Id("F"), Open, F.Id("y"), Close, Open, F.Id("i"), Close, Close),
                    Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace,
                        F.Id("x"), Colon, Sp, Z, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp,
                        SemiSpace, F.Id("i"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace, F.Id("F"), Open, F.Id("j"),
                        Sp, Mapsto, Sp, F.Id("x"), Open, F.Id("j"), Minus, F.Id("p"), Close, Close, Open, F.Id("i"),
                        Close, Eq, F.Id("F"), Open, F.Id("x"), Close, Open, F.Id("i"), Minus, F.Id("p"), Close, Close))),
                "The new symbol of a cell depends only on the old symbols at a distance of at most r, and the rule is "
                + "the same at every place."),
            Definition("walls", "wall", "Walls",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("c"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma,
                        Sp, SemiSpace, F.Id("p"), Comma, Sp, F.Id("i"), Sp, InMacro, Sp, Z, Comma, Sp, Quad, Sp, Open,
                        F.Id("i"), Sp, Lt, Sp, F.Id("p"), Sp, Rightarrow, Sp, F.Id("w"), Underscore,
                        Grp(F.Id("c"), Comma, Sp, F.Id("p")), Open, F.Id("i"), Close, Eq, F.Id("c"), Close, Sp, Land,
                        Sp, Open, F.Id("p"), Sp, Leq, Sp, F.Id("i"), Sp, Rightarrow, Sp, F.Id("w"), Underscore,
                        Grp(F.Id("c"), Comma, Sp, F.Id("p")), Open, F.Id("i"), Close, Eq, D(1), Minus, F.Id("c"),
                        Close))),
                "The number c is the symbol on the left, and p is the first cell with the other symbol."),
            Theorem("radius-of-iterates", "hasRadius_iterate", "The radius of an iterate",
                Rows(
                    Seq(Forall, Sp, F.Id("r"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        F.Id("F"), Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Sp, To, Sp,
                        OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, SemiSpace,
                        Fn("HasRadius", F.Id("r"), F.Id("F")), Sp, Rightarrow, Sp,
                        Fn("HasRadius", Seq(F.Id("r"), Sp, Cdot, Sp, F.Id("t")), Seq(F.Id("F"), Caret, F.Id("t"))))),
                AssessedProvenance.FromRepo(),
                "Information travels at most r cells in one step, and therefore at most r t cells in t steps."),
            Theorem("images-of-constants-and-walls", "image_const_wall", "Three cases for constants and walls",
                Rows(
                    Seq(Forall, Sp, F.Id("r"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp,
                        OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Sp, To, Sp, OpenBrace, D(0),
                        Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, SemiSpace,
                        Fn("HasRadius", F.Id("r"), F.Id("F")), Sp, Land, Sp,
                        Fn("HasClosePairs", Seq(F.Id("S"), Open, F.Id("F"), Close)), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Exists, Sp, Alpha, Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1),
                        CloseBrace, Comma, Sp, SemiSpace, Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp, OpenBrace,
                        D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("F"), Open, Overline,
                        Grp(F.Id("a")), Close, Eq, Overline, Grp(Alpha), Close),
                    Seq(Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, F.Id("c"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
                        Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("s"), Sp, InMacro, Sp, Z, Comma, Sp,
                        SemiSpace, F.Id("F"), Open, F.Id("w"), Underscore, Grp(F.Id("c"), Comma, Sp, F.Id("s")),
                        Close, Eq, Overline, Grp(Alpha), Close),
                    Seq(Quad, Sp, Lor, Sp, Open, Exists, Sp, F.Id("p"), Comma, Sp, F.Id("q"), Sp, InMacro, Sp, Z,
                        Comma, Sp, SemiSpace, Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
                        Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("F"), Open, Overline, Grp(F.Id("a")), Close,
                        Eq, Overline, Grp(F.Id("a")), Close),
                    Seq(Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace,
                        F.Id("F"), Open, F.Id("w"), Underscore, Grp(D(0), Comma, Sp, F.Id("s")), Close, Eq, F.Id("w"),
                        Underscore, Grp(D(0), Comma, Sp, F.Id("s"), Plus, F.Id("p")), Sp, Land, Sp, F.Id("F"), Open,
                        F.Id("w"), Underscore, Grp(D(1), Comma, Sp, F.Id("s")), Close, Eq, F.Id("w"), Underscore,
                        Grp(D(1), Comma, Sp, F.Id("s"), Plus, F.Id("q")), Close),
                    Seq(Quad, Sp, Lor, Sp, Open, Exists, Sp, F.Id("p"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace,
                        Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
                        Comma, Sp, SemiSpace, F.Id("F"), Open, Overline, Grp(F.Id("a")), Close, Eq, Overline,
                        Grp(D(1), Minus, F.Id("a")), Close),
                    Seq(Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, F.Id("c"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
                        Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("s"), Sp, InMacro, Sp, Z, Comma, Sp,
                        SemiSpace, F.Id("F"), Open, F.Id("w"), Underscore, Grp(F.Id("c"), Comma, Sp, F.Id("s")),
                        Close, Eq, F.Id("w"), Underscore,
                        Grp(D(1), Minus, F.Id("c"), Comma, Sp, F.Id("s"), Plus, F.Id("p")), Close)),
                AssessedProvenance.FromRepo(),
                "A bar denotes a constant picture, and S(F) is the set of scales of F. The rule acts on the two "
                + "constants by a map of the two symbols to themselves: this map is constant, the identity, or the "
                + "exchange. In the first case a run of the other colour in the image of a wall would disappear in t "
                + "steps, and it is much longer than that. In the other two cases the first wall of the image is "
                + "followed for t steps, which shows that its iterates have a single wall, and then the image itself "
                + "has one.",
                "In the second case the two kinds of walls may move by different amounts. For the maximum of a cell "
                + "and its right neighbour, a wall with 0 on the left moves by one cell to the left, and a wall with 1 "
                + "on the left stays. In the third case the amounts are equal, because all scales are odd and the two "
                + "kinds of walls alternate from step to step.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales")),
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
