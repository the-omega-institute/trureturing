using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class CongruentScalesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every positive dimension other than two, a chair enlarged by a power of two has exactly "
            + "one dissection into congruent chairs of a smaller scale, and no box of dimension three "
            + "or more can be dissected into congruent chairs.",
        H("Dissections into Congruent Chairs of a Given Scale"),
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
                Text("The closed region of a set "),
                M(F.Id("X")),
                Text(" of cells is "),
                M(Op("solid"), Open, F.Id("X"), Close),
                Text(", the union of the closed unit cubes of its cells. An isometry "),
                M(
                    Varphi, Sp, InMacro, Sp, Op("Isom"), Open, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")),
                    Close),
                Text(" is a rotation or reflection followed by a translation. "),
                M(Op("IsDissection"), Open, F.Id("D"), Comma, Sp, F.Id("R"), Close),
                Text(" says that the members of "),
                M(F.Id("D")),
                Text(" have pairwise disjoint interiors and that their union, written "),
                M(Op("union"), Open, F.Id("D"), Close),
                Text(", is "),
                M(F.Id("R")),
                Text(", and "),
                M(Op("IsChairDissection"), Open, F.Id("D"), Comma, Sp, F.Id("R"), Close),
                Text(" says in addition that they are congruent to the closed unit chair "),
                M(Op("solid"), Open, F.Id("K"), Underscore, Grp(Mathbf, Grp(D(1))), Close),
                Text(". These notions are defined in "),
                Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs"),
                Text(".")),
            Theorem("keystone-isdissection-scaledchairs-iff", "isDissection_scaledChairs_iff", "One scale",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Close, Open, F.Id("j"), Comma, Sp, F.Id("k"), Sp, InMacro,
                        Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("j"), Sp, Leq, Sp, F.Id("k"),
                        Comma, Sp, SemiSpace, F.Id("d"), Sp, Neq, Sp, D(2), Sp, Lor, Sp, F.Id("k"), Sp, Leq, Sp,
                        F.Id("j"), Sp, Plus, Sp, D(1), Close, Open, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"),
                        Underscore, Grp(F.Id("d")), Close, Open, F.Id("D"), Sp, Subseteq, Sp, Op("Set"), Open,
                        Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close, Close, Comma),
                    Row(1,
                        Open, Op("IsDissection"), Open, F.Id("D"), Comma, Sp, Op("solid"), Open, Op("double"),
                        Caret, Grp(F.Id("k")), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close, Close, Close,
                        Sp, Land, Sp, Forall, Sp, F.Id("T"), Sp, InMacro, Sp, F.Id("D"), Comma, Sp, SemiSpace,
                        Exists, Sp, Varphi, Sp, InMacro, Sp, Op("Isom"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Comma, Sp, SemiSpace, F.Id("T"), Sp, Eq, Sp, Varphi, Open, D(2),
                        Caret, Grp(F.Id("j")), Op("solid"), Open, F.Id("K"), Underscore, Grp(Mathbf, Grp(D(1))),
                        Close, Close, Close),
                    Row(2,
                        Leftrightarrow, Sp, F.Id("D"), Sp, Eq, Sp, OpenBrace, Sp, Op("solid"), Open,
                        Op("double"), Caret, Grp(F.Id("j")), Open, F.Id("t"), Close, Close, Sp, Mid, Sp,
                        F.Id("t"), Sp, InMacro, Sp, Op("dissect"), Caret,
                        Grp(F.Id("k"), Sp, Minus, Sp, F.Id("j")), Open, OpenBrace, Sp, F.Id("K"), Underscore,
                        Grp(F.Id("o")), Sp, CloseBrace, Close, Sp, CloseBrace)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(D(2), Caret, Grp(F.Id("j")), F.Id("S")),
                    Text(" is the figure "),
                    M(F.Id("S")),
                    Text(" enlarged by the factor "),
                    M(D(2), Caret, Grp(F.Id("j"))),
                    Text(" from the origin. The chair of scale "),
                    M(D(2), Caret, Grp(F.Id("k"))),
                    Text(" can be cut into congruent chairs of scale "),
                    M(D(2), Caret, Grp(F.Id("j"))),
                    Text(" in one way only, even if the pieces may be rotated, reflected and shifted by "
                        + "real amounts. For "),
                    M(F.Id("j"), Sp, Eq, Sp, D(0)),
                    Text(" the pieces are unit chairs.")),
                Paragraph(
                    Text("A dilation reduces the claim to "),
                    M(F.Id("j"), Sp, Eq, Sp, D(0)),
                    Text(". The pieces are then lattice chairs by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs.bijOn_image_solid"),
                    Text(", and "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff"),
                    Text(" gives the tiling. In the plane the statement fails for "),
                    M(F.Id("k"), Sp, Geq, Sp, F.Id("j"), Sp, Plus, Sp, D(2)),
                    Text(", by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane"),
                    Text("."))),
            Definition("keystone-ishierarchicalchairdissection",
                "IsHierarchicalChairDissection", "Step-by-step dissections into congruent chairs",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Comma, Sp, F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")),
                        Close, Open, F.Id("o"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")),
                        Close, Open, F.Id("T"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, Op("Set"),
                        Open, Op("Set"), Open, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close, Close,
                        Close, Comma, Sp, SemiSpace, Op("IsHierarchicalChairDissection"), Open, F.Id("k"),
                        Comma, Sp, F.Id("o"), Comma, Sp, F.Id("T"), Close, Sp, Leftrightarrow),
                    Row(1,
                        F.Id("T"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp, OpenBrace, Sp, Op("solid"), Open,
                        Op("double"), Caret, Grp(F.Id("k")), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close,
                        Close, Sp, CloseBrace),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Comma, Sp,
                        SemiSpace, Op("IsDissection"), Open, F.Id("T"), Underscore, Grp(F.Id("j")), Comma, Sp,
                        Op("solid"), Open, Op("double"), Caret, Grp(F.Id("k")), Open, F.Id("K"), Underscore,
                        Grp(F.Id("o")), Close, Close, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Comma, Sp,
                        SemiSpace, Forall, Sp, F.Id("P"), Sp, InMacro, Sp, F.Id("T"), Underscore,
                        Grp(F.Id("j")), Comma, Sp, SemiSpace, Exists, Sp, Varphi, Sp, InMacro, Sp, Op("Isom"),
                        Open, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close, Comma, Sp, SemiSpace,
                        F.Id("P"), Sp, Eq, Sp, Varphi, Open, D(2), Caret, Grp(F.Id("j")), Op("solid"), Open,
                        F.Id("K"), Underscore, Grp(Mathbf, Grp(D(1))), Close, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, Lt, Sp, F.Id("k"), Comma, Sp,
                        SemiSpace, Forall, Sp, F.Id("P"), Sp, InMacro, Sp, F.Id("T"), Underscore,
                        Grp(F.Id("j"), Sp, Plus, Sp, D(1)), Comma, Sp, SemiSpace, Exists, Sp, F.Id("S"), Sp,
                        Subseteq, Sp, F.Id("T"), Underscore, Grp(F.Id("j")), Comma, Sp, SemiSpace, Op("union"),
                        Open, F.Id("S"), Close, Sp, Eq, Sp, F.Id("P"), Close)),
                Paragraph(
                    Text("The pieces of level "),
                    M(F.Id("j")),
                    Text(" are congruent to the chair of scale "),
                    M(D(2), Caret, Grp(F.Id("j"))),
                    Text(". Each piece of one level is cut into pieces of the next finer level."))),
            Theorem("keystone-ishierarchicalchairdissection-iff",
                "isHierarchicalChairDissection_iff", "All scales at once",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Close, Open, F.Id("k"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Close, Open, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore,
                        Grp(F.Id("d")), Close, Open, F.Id("T"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To,
                        Sp, Op("Set"), Open, Op("Set"), Open, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")),
                        Close, Close, Close, Comma),
                    Row(1,
                        Op("IsHierarchicalChairDissection"), Open, F.Id("k"), Comma, Sp, F.Id("o"), Comma, Sp,
                        F.Id("T"), Close, Sp, Leftrightarrow),
                    Row(2,
                        Forall, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Comma, Sp, SemiSpace, F.Id("T"),
                        Underscore, Grp(F.Id("j")), Sp, Eq, Sp, OpenBrace, Sp, Op("solid"), Open, Op("double"),
                        Caret, Grp(F.Id("j")), Open, F.Id("t"), Close, Close, Sp, Mid, Sp, F.Id("t"), Sp,
                        InMacro, Sp, Op("dissect"), Caret, Grp(F.Id("k"), Sp, Minus, Sp, F.Id("j")), Open,
                        OpenBrace, Sp, F.Id("K"), Underscore, Grp(F.Id("o")), Sp, CloseBrace, Close, Sp,
                        CloseBrace)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("If the intermediate chairs are required, uniqueness holds in every positive "
                        + "dimension, also in the plane. This is the counterpart of "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isHierarchicalDissection_iff"),
                    Text(" for pieces in arbitrary position."))),
            Theorem("keystone-not-ischairdissection-image-box",
                "not_isChairDissection_image_box", "Boxes have no dissection into chairs",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(3), Sp, Leq, Sp, F.Id("d"), Close, Open, F.Id("n"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("R")), Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace, Forall, Sp, F.Id("i"),
                        Comma, Sp, SemiSpace, D(0), Sp, Lt, Sp, F.Id("n"), Underscore, Grp(F.Id("i")), Close,
                        Open, Psi, Sp, InMacro, Sp, Op("Isom"), Open, Mathbb, Grp(F.Id("R")), Caret,
                        Grp(F.Id("d")), Close, Close, Open, F.Id("D"), Sp, Subseteq, Sp, Op("Set"), Open,
                        Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Close, Close, Comma),
                    Row(1,
                        Neg, Sp, Op("IsChairDissection"), Open, F.Id("D"), Comma, Sp, Psi, Open, OpenBrace, Sp,
                        F.Id("p"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Caret, Grp(F.Id("d")), Sp, Mid, Sp,
                        Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace, D(0), Sp, Leq, Sp, F.Id("p"), Underscore,
                        Grp(F.Id("i")), Sp, Leq, Sp, F.Id("n"), Underscore, Grp(F.Id("i")), Sp, CloseBrace,
                        Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The sides of the box may be any positive real numbers and the box may stand "
                        + "in any position.")),
                Paragraph(
                    Text("Suppose there is a dissection. The unit cubes of the chairs fill the box, so by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes.box_filled_by_cubes"),
                    Text(" the sides are integers and the pieces are lattice chairs. Consider an edge "
                        + "of the box. The piece at its end lies in a block of side two at the corner, "
                        + "and the next piece on the edge begins where this block ends. Otherwise the "
                        + "cubes around the two pieces would have at least four cells in common, and "
                        + "each of these cells would be missing from one of the two pieces. But each "
                        + "piece misses only one cell. So the edge is divided into sections of length "
                        + "two, and its length is even. The box is then the enlargement of the box with "
                        + "half the sides, and this smaller box also has a tiling by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn"),
                    Text(". The sides cannot be halved forever.")),
                Paragraph(
                    Text("The dimension matters. In the plane two L-trominoes form a rectangle with sides "),
                    M(D(2)),
                    Text(" and "),
                    M(D(3)),
                    Text(", and in dimension one the closed unit chair is an interval of length one.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentChairs")),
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
