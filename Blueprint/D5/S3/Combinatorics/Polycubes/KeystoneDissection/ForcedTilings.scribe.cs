using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.KeystoneDissection;

internal sealed class ForcedTilingsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every positive dimension other than two, scaled chairs and the orthant have exactly one "
            + "tiling by unit chairs.",
        H("Regions with Exactly One Chair Tiling"),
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
                Text("A chair of side "),
                M(D(2), Caret, Grp(F.Id("k"), Sp, Plus, Sp, D(1))),
                Text(" can be cut into "),
                M(D(2), Caret, Grp(F.Id("d"))),
                Text(" chairs of side "),
                M(D(2), Caret, Grp(F.Id("k"))),
                Text(", each of these into smaller ones, and so on down to unit chairs. Is the result "
                    + "the only tiling by unit chairs? There are two versions of the question. In the "
                    + "first the intermediate chairs are prescribed. In the second only the unit chairs "
                    + "of the last step are given and no hierarchy is assumed.")),
            Definition("keystone-ishierarchicaldissection",
                "IsHierarchicalDissection", "Step-by-step dissections",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Comma, Sp, F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")),
                        Close, Open, F.Id("o"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")),
                        Close, Open, F.Id("T"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, Op("Set"),
                        Open, Op("Set"), Open, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Close,
                        Close, Comma, Sp, SemiSpace, Op("IsHierarchicalDissection"), Open, F.Id("k"), Comma, Sp,
                        F.Id("o"), Comma, Sp, F.Id("T"), Close, Sp, Leftrightarrow),
                    Row(1,
                        F.Id("T"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp, OpenBrace, Sp, Op("double"), Caret,
                        Grp(F.Id("k")), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close, Sp, CloseBrace),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Comma, Sp,
                        SemiSpace, Forall, Sp, F.Id("P"), Sp, InMacro, Sp, F.Id("T"), Underscore,
                        Grp(F.Id("j")), Comma, Sp, SemiSpace, Exists, Sp, F.Id("t"), Sp, Subseteq, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Comma, Sp, SemiSpace, Op("IsChair"), Open,
                        F.Id("t"), Close, Sp, Land, Sp, F.Id("P"), Sp, Eq, Sp, Op("double"), Caret,
                        Grp(F.Id("j")), Open, F.Id("t"), Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Comma, Sp,
                        SemiSpace, Forall, Sp, F.Id("P"), Comma, Sp, F.Id("R"), Sp, InMacro, Sp, F.Id("T"),
                        Underscore, Grp(F.Id("j")), Comma, Sp, SemiSpace, F.Id("P"), Sp, Neq, Sp, F.Id("R"), Sp,
                        Rightarrow, Sp, Op("Disjoint"), Open, F.Id("P"), Comma, Sp, F.Id("R"), Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Comma, Sp,
                        SemiSpace, Op("union"), Open, F.Id("T"), Underscore, Grp(F.Id("j")), Close, Sp, Eq, Sp,
                        Op("double"), Caret, Grp(F.Id("k")), Open, F.Id("K"), Underscore, Grp(F.Id("o")), Close,
                        Close),
                    Row(1,
                        Land, Sp, SemiSpace, Open, Forall, Sp, F.Id("j"), Sp, Lt, Sp, F.Id("k"), Comma, Sp,
                        SemiSpace, Forall, Sp, F.Id("P"), Sp, InMacro, Sp, F.Id("T"), Underscore,
                        Grp(F.Id("j"), Sp, Plus, Sp, D(1)), Comma, Sp, SemiSpace, Exists, Sp, F.Id("S"), Sp,
                        Subseteq, Sp, F.Id("T"), Underscore, Grp(F.Id("j")), Comma, Sp, SemiSpace, Op("union"),
                        Open, F.Id("S"), Close, Sp, Eq, Sp, F.Id("P"), Close)),
                Paragraph(
                    Text("The set "),
                    M(F.Id("T"), Underscore, Grp(F.Id("j"))),
                    Text(" is the state in which all pieces have scale "),
                    M(D(2), Caret, Grp(F.Id("j"))),
                    Text(". It is a partition of the large chair, the coarsest level is the large chair "
                        + "itself, and each piece of one level is cut into pieces of the next finer "
                        + "level."))),
            Theorem("keystone-ishierarchicaldissection-iff",
                "isHierarchicalDissection_iff", "Step-by-step dissections are unique",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Close, Open, F.Id("k"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Close, Open, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"), Underscore,
                        Grp(F.Id("d")), Close, Open, F.Id("T"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To,
                        Sp, Op("Set"), Open, Op("Set"), Open, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d")),
                        Close, Close, Close, Comma),
                    Row(1,
                        Op("IsHierarchicalDissection"), Open, F.Id("k"), Comma, Sp, F.Id("o"), Comma, Sp,
                        F.Id("T"), Close, Sp, Leftrightarrow),
                    Row(2,
                        Forall, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Comma, Sp, SemiSpace, F.Id("T"),
                        Underscore, Grp(F.Id("j")), Sp, Eq, Sp, OpenBrace, Sp, Op("double"), Caret,
                        Grp(F.Id("j")), Open, F.Id("t"), Close, Sp, Mid, Sp, F.Id("t"), Sp, InMacro, Sp,
                        Op("dissect"), Caret, Grp(F.Id("k"), Sp, Minus, Sp, F.Id("j")), Open, OpenBrace, Sp,
                        F.Id("K"), Underscore, Grp(F.Id("o")), Sp, CloseBrace, Close, Sp, CloseBrace)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This holds in every positive dimension, the plane included. Each step cuts a "
                        + "chair of double size, which is possible in one way by "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.isTiling_double_vadd_notched_iff"),
                    Text(". The levels above "),
                    M(F.Id("k")),
                    Text(" do not matter."))),
            Theorem("keystone-istiling-iterate-double-notched-iff",
                "isTiling_iterate_double_notched_iff", "The scaled chair has one tiling",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Close, Open, F.Id("k"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("d"), Sp, Neq, Sp, D(2), Sp, Lor, Sp,
                        F.Id("k"), Sp, Leq, Sp, D(1), Close, Open, F.Id("o"), Sp, InMacro, Sp, F.Id("Q"),
                        Underscore, Grp(F.Id("d")), Close, Open, Tau, Sp, Subseteq, Sp, Op("Set"), Open, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Close, Comma),
                    Row(1,
                        Op("IsTiling"), Open, Tau, Comma, Sp, Op("double"), Caret, Grp(F.Id("k")), Open,
                        F.Id("K"), Underscore, Grp(F.Id("o")), Close, Close, Sp, Leftrightarrow, Sp, Tau, Sp,
                        Eq, Sp, Op("dissect"), Caret, Grp(F.Id("k")), Open, OpenBrace, Sp, F.Id("K"),
                        Underscore, Grp(F.Id("o")), Sp, CloseBrace, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("No hierarchy is assumed. In dimension three and higher every tiling of the "
                        + "large chair by unit chairs is the result of the repeated dissection, so the "
                        + "intermediate chairs can be recovered from the smallest pieces. This follows "
                        + "from "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn"),
                    Text(", because a chair has only one tiling.")),
                Paragraph(
                    Text("In the plane this remains true for "),
                    M(F.Id("k"), Sp, Leq, Sp, D(1)),
                    Text(" and fails for all larger "),
                    M(F.Id("k")),
                    Text(", see "),
                    Ref("D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_iff"),
                    Text("."))),
            Theorem("keystone-istiling-orthant-iff", "isTiling_orthant_iff", "The orthant has one tiling",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        D(0), Sp, Lt, Sp, F.Id("d"), Comma, Sp, SemiSpace, F.Id("d"), Sp, Neq, Sp, D(2), Close,
                        Comma),
                    Row(1,
                        Open, Forall, Sp, F.Id("m"), Sp, Leq, Sp, F.Id("k"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Comma, Sp, SemiSpace, Op("dissect"), Caret, Grp(F.Id("m")), Open,
                        OpenBrace, Sp, F.Id("K"), Underscore, Grp(Mathbf, Grp(D(1))), Sp, CloseBrace, Close, Sp,
                        Subseteq, Sp, Op("dissect"), Caret, Grp(F.Id("k")), Open, OpenBrace, Sp, F.Id("K"),
                        Underscore, Grp(Mathbf, Grp(D(1))), Sp, CloseBrace, Close, Close),
                    Row(1,
                        Land, Sp, SemiSpace, Forall, Open, Tau, Sp, Subseteq, Sp, Op("Set"), Open, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Close, Close, Comma, Sp, SemiSpace,
                        Op("IsTiling"), Open, Tau, Comma, Sp, OpenBrace, Sp, F.Id("x"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("Z")), Caret, Grp(F.Id("d")), Sp, Mid, Sp, Forall, Sp, F.Id("i"), Comma, Sp,
                        SemiSpace, D(0), Sp, Leq, Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Sp, CloseBrace,
                        Close, Sp, Leftrightarrow),
                    Row(2,
                        Tau, Sp, Eq, Sp, OpenBrace, Sp, F.Id("T"), Sp, Mid, Sp, Exists, Sp, F.Id("k"), Sp,
                        InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("T"), Sp, InMacro, Sp,
                        Op("dissect"), Caret, Grp(F.Id("k")), Open, OpenBrace, Sp, F.Id("K"), Underscore,
                        Grp(Mathbf, Grp(D(1))), Sp, CloseBrace, Close, Sp, CloseBrace)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("With the notch "),
                    M(Mathbf, Grp(D(1))),
                    Text(" the chair "),
                    M(F.Id("K"), Underscore, Grp(Mathbf, Grp(D(1)))),
                    Text(" is one of the pieces of the dissected chair of double size. The tilings of "
                        + "the chairs of side "),
                    M(D(2), Caret, Grp(F.Id("k"), Sp, Plus, Sp, D(1))),
                    Text(" are therefore nested, and their union covers the orthant. There is no other "
                        + "tiling of the orthant.")),
                Paragraph(
                    Text("For "),
                    M(F.Id("d"), Sp, Geq, Sp, D(3)),
                    Text(" the uniqueness follows from the doubling theorem. The orthant is its own "
                        + "enlargement, so a tiling of it is the "),
                    M(F.Id("k")),
                    Text("-fold dissection of another tiling for every "),
                    M(F.Id("k")),
                    Text(". That tiling is itself a dissection, so its piece at the corner is "),
                    M(F.Id("K"), Underscore, Grp(Mathbf, Grp(D(1)))),
                    Text(". The "),
                    M(F.Id("k")),
                    Text("-fold dissection of this piece covers the chair of side "),
                    M(D(2), Caret, Grp(F.Id("k"), Sp, Plus, Sp, D(1))),
                    Text(" at the corner.")),
                Paragraph(
                    Text("The whole space "),
                    M(Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("d"))),
                    Text(" with "),
                    M(F.Id("d"), Sp, Geq, Sp, D(2)),
                    Text(" has more than one tiling, because a tiling can be translated.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling")),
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
