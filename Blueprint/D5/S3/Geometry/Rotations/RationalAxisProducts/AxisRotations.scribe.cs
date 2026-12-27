using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class AxisRotationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational rotation is a product of rational rotations about the coordinate axes exactly when "
        + "every prime factor of its denominator has the form 4n + 1.",
        H("Products of rational rotations about the coordinate axes"),
        Blocks(
            Paragraph(
                Text("Every rotation of space is a product of three rotations about coordinate axes. The "
                    + "factors have irrational entries in general, even if the product has rational entries. "
                    + "This page determines which rational rotations are products of rational rotations about "
                    + "the axes when any number of factors is allowed.")),
            Paragraph(
                Text("The least common denominator "),
                M(Op("lcd"), Open, F.Id("R"), Close),
                Text(" of a rational rotation "),
                M(F.Id("R")),
                Text(" is the least positive integer "),
                M(F.Id("n")),
                Text(" for which all entries of "),
                M(F.Id("nR")),
                Text(" are integers. The rational rotations form the group "),
                M(Op("SO"), Underscore, Grp(D(3)), Open, Mathbb, Grp(F.Id("Q")), Close),
                Text(".")),
            Definition("axisRot", "Rational rotations about a coordinate axis", AxisRotFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A rotation about the third axis has the entries "),
                    M(F.Id("c")),
                    Text(" and "),
                    M(F.Id("s")),
                    Text(" with "),
                    M(F.Id("c"), Caret, Grp(D(2)), Plus, F.Id("s"), Caret, Grp(D(2)), Eq, D(1)),
                    Text(". An example with denominator "),
                    M(D(5)),
                    Text(" is "),
                    M(F.Id("c"), Eq, D(3), Slash, D(5)),
                    Text(" and "),
                    M(F.Id("s"), Eq, D(4), Slash, D(5)),
                    Text("."))),
            Theorem("mem_closure_axisRot_iff", "The denominator criterion", MemClosureAxisRotIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The group "),
                    M(Langle, Sp, F.Id("S"), Sp, Rangle),
                    Text(" is the set of finite products of elements of "),
                    M(F.Id("S")),
                    Text(" and their inverses. The criterion is the same for all three axes and for any two "
                        + "of them, so a product of rotations about three axes can be rewritten with two axes.")),
                Paragraph(
                    Text("The denominator of a rational rotation is always odd. If it is "),
                    M(D(1)),
                    Text(", "),
                    M(D(5)),
                    Text(", "),
                    M(D(1, 3)),
                    Text(", "),
                    M(D(2, 5)),
                    Text(" or "),
                    M(D(6, 5)),
                    Text(", the rotation is a product of axis rotations. If it is "),
                    M(D(3)),
                    Text(", "),
                    M(D(7)),
                    Text(" or "),
                    M(D(1, 5)),
                    Text(", it is not. The rotation by "),
                    M(D(1, 2, 0)),
                    Text(" degrees about the diagonal has denominator "),
                    M(D(1)),
                    Text(" and is a product of two quarter turns.")),
                Paragraph(
                    Text("The rotation with matrix "),
                    M(F.Id("R"), Underscore, Grp(F.Id("q"))),
                    Text(" for a primitive integer quaternion "),
                    M(F.Id("q")),
                    Text(" has the odd part of "),
                    M(Op("N"), Open, F.Id("q"), Close),
                    Text(" as its denominator, by "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd_rotOf"),
                    Text(". The criterion is then the translation of "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff"),
                    Text(" along the isomorphism between quaternion classes and rational rotations."))),
            Theorem("closure_axisRot_bounded", "No larger primes are needed", ClosureAxisRotBoundedFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The factors can be chosen with denominators whose prime factors do not exceed the "
                        + "largest prime factor of the denominator of "),
                    M(F.Id("R")),
                    Text(". The bound concerns the primes and not the denominators themselves or the number "
                        + "of factors.")),
                Paragraph(
                    Text("Any two of the three axes suffice. A quarter turn about one of them moves the "
                        + "other to the third axis, and quarter turns have denominator "),
                    M(D(1)),
                    Text(".")),
                Paragraph(
                    Text("For "),
                    M(F.Id("X"), Lt, D(5)),
                    Text(" the theorem describes the "),
                    M(D(2, 4)),
                    Text(" rotations with integer entries. They are the rotations of a cube, and the quarter "
                        + "turns about two axes generate them.")),
                Paragraph(
                    Text("Smaller primes are needed in general. A rotation of denominator "),
                    M(D(1, 3)),
                    Text(" may require factors of denominator "),
                    M(D(5)),
                    Text(", as shown in "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/MissedRotations.denominator_thirteen_detour"),
                    Text("."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "axis-rotations-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula AxisRotFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("b"), Sp, InMacro, Sp, OpenBrace, D(1), Comma, Sp, D(2), Comma, Sp, D(3),
            CloseBrace, Close, Comma, SemiSpace, F.Id("A"), Underscore, Grp(F.Id("b")), Eq, OpenBrace, F.Id("R"), Sp,
            InMacro, Sp, Op("SO"), Underscore, Grp(D(3)), Open, Mathbb, Grp(F.Id("Q")), Close, Sp, Mid, Sp,
            F.Id("Re"), Underscore, Grp(F.Id("b")), Eq, F.Id("e"), Underscore, Grp(F.Id("b")), CloseBrace));

    private static Formula MemClosureAxisRotIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("R"), Sp, InMacro, Sp, Op("SO"), Underscore, Grp(D(3)), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Comma),
        Row(
            Quad, Sp, Open, F.Id("R"), Sp, InMacro, Sp, Langle, Sp, F.Id("A"), Underscore, Grp(D(1)), Sp, Cup, Sp,
            F.Id("A"), Underscore, Grp(D(2)), Sp, Cup, Sp, F.Id("A"), Underscore, Grp(D(3)), Sp, Rangle, Sp,
            Leftrightarrow, Sp, Open, Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Op("prime"), Open, F.Id("p"), Close, Sp, Land, Sp, F.Id("p"), Sp, Mid, Sp, Op("lcd"),
            Open, F.Id("R"), Close, Sp, Rightarrow, Sp, F.Id("p"), Sp, Op("mod"), Sp, D(4), Eq, D(1), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, OpenBrace,
            D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Close, Comma, SemiSpace, F.Id("a"), Sp, Neq, Sp,
            F.Id("b"), Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Open, F.Id("R"), Sp, InMacro, Sp, Langle, Sp, F.Id("A"), Underscore, Grp(F.Id("a")),
            Sp, Cup, Sp, F.Id("A"), Underscore, Grp(F.Id("b")), Sp, Rangle, Sp, Leftrightarrow, Sp, Open, Forall, Sp,
            Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("prime"), Open,
            F.Id("p"), Close, Sp, Land, Sp, F.Id("p"), Sp, Mid, Sp, Op("lcd"), Open, F.Id("R"), Close, Sp, Rightarrow,
            Sp, F.Id("p"), Sp, Op("mod"), Sp, D(4), Eq, D(1), Close, Close, Close));

    private static Formula ClosureAxisRotBoundedFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("X"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Sp, InMacro, Sp, OpenBrace, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Close, Comma,
            SemiSpace, F.Id("a"), Sp, Neq, Sp, F.Id("b"), Sp, Rightarrow),
        Row(
            Quad, Sp, Langle, Sp, OpenBrace, F.Id("R"), Sp, InMacro, Sp, F.Id("A"), Underscore, Grp(F.Id("a")), Sp,
            Cup, Sp, F.Id("A"), Underscore, Grp(F.Id("b")), Sp, Mid, Sp, Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("prime"), Open, F.Id("p"), Close, Sp, Land, Sp,
            F.Id("p"), Sp, Mid, Sp, Op("lcd"), Open, F.Id("R"), Close, Sp, Rightarrow, Sp, F.Id("p"), Sp, Op("mod"),
            Sp, D(4), Eq, D(1), Sp, Land, Sp, F.Id("p"), Sp, Leq, Sp, F.Id("X"), CloseBrace, Sp, Rangle),
        Row(
            Quad, Sp, Eq, OpenBrace, F.Id("R"), Sp, InMacro, Sp, Op("SO"), Underscore, Grp(D(3)), Open, Mathbb,
            Grp(F.Id("Q")), Close, Sp, Mid, Sp, Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")),
            Close, Comma, SemiSpace, Op("prime"), Open, F.Id("p"), Close, Sp, Land, Sp, F.Id("p"), Sp, Mid, Sp,
            Op("lcd"), Open, F.Id("R"), Close, Sp, Rightarrow, Sp, F.Id("p"), Sp, Op("mod"), Sp, D(4), Eq, D(1), Sp,
            Land, Sp, F.Id("p"), Sp, Leq, Sp, F.Id("X"), CloseBrace));
}
