using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class CongruentChairsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rotated, reflected and arbitrarily shifted copies of a chair that fill a region of "
            + "lattice cubes without straight lines are always chairs of the lattice.",
        H("Chairs in Arbitrary Position"),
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
                Text(" is its interior. The set "),
                M(Op("union"), Open, F.Id("D"), Close),
                Text(" is the union of the members of a set "),
                M(F.Id("D")),
                Text(" of figures.")),
            Paragraph(
                Text("In the lattice setting chairs are sets of cells and move by integer vectors only. "
                    + "In space one may turn the pieces and shift them by any real amount. This section "
                    + "shows that nothing new arises.")),
            Definition("keystone-cube", "cube", "The unit cube of a cell",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Comma,
                        Sp, SemiSpace, Op("cube"), Open, F.Id("x"), Close, Sp, Eq, Sp, OpenBrace, Sp, F.Id("p"),
                        Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Sp, Mid, Sp, Forall, Sp,
                        F.Id("i"), Comma, Sp, SemiSpace, F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Leq, Sp,
                        F.Id("p"), Underscore, Grp(F.Id("i")), Sp, Leq, Sp, F.Id("x"), Underscore,
                        Grp(F.Id("i")), Sp, Plus, Sp, D(1), Sp, CloseBrace)),
                Paragraph(
                    Text("This is the closed cube with side one and smallest corner "),
                    M(F.Id("x")),
                    Text("."))),
            Definition("keystone-solid", "solid", "The closed region of a set of cells",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("X"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Comma, Sp, SemiSpace, Op("solid"), Open, F.Id("X"), Close, Sp, Eq, Sp, OpenBrace, Sp,
                        F.Id("p"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Sp, Mid, Sp,
                        Exists, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("X"), Comma, Sp, SemiSpace, F.Id("p"), Sp,
                        InMacro, Sp, Op("cube"), Open, F.Id("x"), Close, Sp, CloseBrace)),
                Paragraph(
                    Text("The set "),
                    M(Op("solid"), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close),
                    Text(" is the closed unit chair with notch "),
                    M(F.Id("o")),
                    Text(". Different sets of cells have different closed regions."))),
            Definition("keystone-isdissection", "IsDissection", "Dissections of a region",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("D"), Sp, Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Close, Open, F.Id("R"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("R")),
                        Caret, Grp(F.Id("d")), Close, Comma, Sp, SemiSpace, Op("IsDissection"), Open, F.Id("D"),
                        Comma, Sp, F.Id("R"), Close, Sp, Leftrightarrow),
                    Row(1,
                        Open, Forall, Sp, F.Id("S"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp, F.Id("D"), Comma,
                        Sp, SemiSpace, F.Id("S"), Sp, Neq, Sp, F.Id("T"), Sp, Rightarrow, Sp, Op("Disjoint"),
                        Open, Op("int"), Open, F.Id("S"), Close, Comma, Sp, Op("int"), Open, F.Id("T"), Close,
                        Close, Close, Sp, Land, Sp, Op("union"), Open, F.Id("D"), Close, Sp, Eq, Sp, F.Id("R"))),
                Paragraph(
                    Text("Different pieces may touch along their boundaries."))),
            Definition("keystone-ischairdissection", "IsChairDissection", "Dissections into congruent chairs",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("D"), Sp, Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Close, Open, F.Id("R"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("R")),
                        Caret, Grp(F.Id("d")), Close, Comma, Sp, SemiSpace, Op("IsChairDissection"), Open,
                        F.Id("D"), Comma, Sp, F.Id("R"), Close, Sp, Leftrightarrow),
                    Row(1,
                        Op("IsDissection"), Open, F.Id("D"), Comma, Sp, F.Id("R"), Close, Sp, Land, Sp, Forall,
                        Sp, F.Id("T"), Sp, InMacro, Sp, F.Id("D"), Comma, Sp, SemiSpace, Exists, Sp, Varphi, Sp,
                        InMacro, Sp, Op("Isom"), Open, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close,
                        Comma, Sp, SemiSpace, F.Id("T"), Sp, Eq, Sp, Varphi, Open, Op("solid"), Open, F.Id("K"),
                        Underscore, Grp(Mathbf, Grp(D(1))), Close, Close)),
                Paragraph(
                    Text("All closed unit chairs are congruent, so the choice of the notch "),
                    M(Mathbf, Grp(D(1))),
                    Text(" does not matter."))),
            Theorem("keystone-exists-eq-solid-of-isdissection",
                "exists_eq_solid_of_isDissection", "Copies of lattice figures are aligned",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("X"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Open,
                        F.Id("D"), Sp, Subseteq, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Close, Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("p"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("R")), Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace, F.Id("v"), Sp, Neq, Sp,
                        D(0), Sp, Rightarrow, Sp, Exists, Sp, F.Id("s"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("R")), Comma, Sp, SemiSpace, Neg, Open, F.Id("p"), Sp, Plus, Sp, F.Id("s"),
                        F.Id("v"), Sp, InMacro, Sp, Op("solid"), Open, F.Id("X"), Close, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Op("IsDissection"), Open, F.Id("D"), Comma, Sp, Op("solid"), Open,
                        F.Id("X"), Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("T"), Sp, InMacro, Sp, F.Id("D"), Comma, Sp,
                        SemiSpace, Exists, Sp, Varphi, Sp, InMacro, Sp, Op("Isom"), Open, Mathbb,
                        Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close, Comma, Sp, SemiSpace, Exists, Sp,
                        F.Id("P"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Comma, Sp,
                        SemiSpace, F.Id("T"), Sp, Eq, Sp, Varphi, Open, Op("solid"), Open, F.Id("P"), Close,
                        Close, Close),
                    Row(2,
                        Rightarrow, Sp, Forall, Sp, F.Id("T"), Sp, InMacro, Sp, F.Id("D"), Comma, Sp, SemiSpace,
                        Exists, Sp, F.Id("P"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")),
                        Comma, Sp, SemiSpace, F.Id("T"), Sp, Eq, Sp, Op("solid"), Open, F.Id("P"), Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The region is a union of lattice cubes and contains no complete straight "
                        + "line. The pieces are congruent copies of arbitrary unions of lattice cubes, "
                        + "which may differ from piece to piece. Then each piece is itself a union of "
                        + "cubes of the lattice. The statement applies to all polycubes, not only to "
                        + "chairs.")),
                Paragraph(
                    Text("The proof cuts every piece into its unit cubes. These fill the region, and "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.exists_eq_int_cube"),
                    Text(" shows that they are lattice cubes.")),
                Paragraph(
                    Text("The hypothesis on lines cannot be dropped. In the strip "),
                    M(OpenBracket, D(0), Comma, Sp, D(1), CloseBracket, Sp, Times, Sp, Mathbb, Grp(F.Id("R"))),
                    Text(" the unit squares can be shifted along the strip by one half."))),
            Theorem("keystone-exists-notmem-solid-of-halfbounded",
                "exists_notMem_solid_of_halfBounded", "Regions bounded on one side contain no line",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("X"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, Op("BddBelow"), Open, OpenBrace, Sp,
                        F.Id("z"), Underscore, Grp(F.Id("i")), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp,
                        F.Id("X"), Sp, CloseBrace, Close, Sp, Lor, Sp, Op("BddAbove"), Open, OpenBrace, Sp,
                        F.Id("z"), Underscore, Grp(F.Id("i")), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp,
                        F.Id("X"), Sp, CloseBrace, Close, Close, Sp, Rightarrow),
                    Row(2,
                        Forall, Sp, F.Id("p"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")),
                        Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace, F.Id("v"), Sp, Neq, Sp, D(0), Sp,
                        Rightarrow, Sp, Exists, Sp, F.Id("s"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma,
                        Sp, SemiSpace, Neg, Open, F.Id("p"), Sp, Plus, Sp, F.Id("s"), F.Id("v"), Sp, InMacro,
                        Sp, Op("solid"), Open, F.Id("X"), Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A line with direction "),
                    M(F.Id("v")),
                    Text(" is unbounded on both sides in each coordinate "),
                    M(F.Id("i")),
                    Text(" with "),
                    M(F.Id("v"), Underscore, Grp(F.Id("i")), Sp, Neq, Sp, D(0)),
                    Text(". This gives many examples for the other statements of this section, among "
                        + "them all finite sets and the orthant."))),
            Theorem("keystone-bijon-image-solid",
                "bijOn_image_solid", "Dissections into congruent chairs are lattice tilings",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
                        F.Id("X"), Sp, Subseteq, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close,
                        Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("p"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("R")), Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace, F.Id("v"), Sp, Neq, Sp,
                        D(0), Sp, Rightarrow, Sp, Exists, Sp, F.Id("s"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("R")), Comma, Sp, SemiSpace, Neg, Open, F.Id("p"), Sp, Plus, Sp, F.Id("s"),
                        F.Id("v"), Sp, InMacro, Sp, Op("solid"), Open, F.Id("X"), Close, Close, Close, Sp,
                        Rightarrow),
                    Row(2,
                        Op("BijOn"), Open, Tau, Sp, Mapsto, Sp, OpenBrace, Sp, Op("solid"), Open, F.Id("T"),
                        Close, Sp, Mid, Sp, F.Id("T"), Sp, InMacro, Sp, Tau, Sp, CloseBrace, Comma, Sp,
                        OpenBrace, Sp, Tau, Sp, Mid, Sp, Op("IsTiling"), Open, Tau, Comma, Sp, F.Id("X"), Close,
                        Sp, CloseBrace, Comma),
                    Row(3,
                        OpenBrace, Sp, F.Id("D"), Sp, Mid, Sp, Op("IsChairDissection"), Open, F.Id("D"), Comma,
                        Sp, Op("solid"), Open, F.Id("X"), Close, Close, Sp, CloseBrace, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    M(Op("BijOn"), Open, F.Id("f"), Comma, Sp, F.Id("A"), Comma, Sp, F.Id("B"), Close),
                    Text(" says that "),
                    M(F.Id("f")),
                    Text(" restricts to a bijection from "),
                    M(F.Id("A")),
                    Text(" onto "),
                    M(F.Id("B")),
                    Text(". Each tiling of "),
                    M(F.Id("X")),
                    Text(" by unit chairs gives a dissection of the closed region, and every dissection "
                        + "of the closed region into congruent chairs, turned and shifted in any way, "
                        + "arises from exactly one tiling.")),
                Paragraph(
                    Text("All results on tilings of such regions therefore hold for pieces in arbitrary "
                        + "position. For "),
                    M(F.Id("d"), Sp, Geq, Sp, D(1)),
                    Text(", "),
                    M(F.Id("d"), Sp, Neq, Sp, D(2)),
                    Text(" the cube of side "),
                    M(D(2), Caret, Grp(F.Id("k"))),
                    Text(" without one unit cube and the orthant have exactly one dissection into "
                        + "congruent unit chairs, by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff"),
                    Text(" and "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_orthant_iff"),
                    Text(". In the plane there are exactly "),
                    M(D(4, 0, 9)),
                    Text(" dissections of the L-tromino of scale four into congruent L-trominoes.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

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
