using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class DenominatorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.";
    private static readonly LibraryNoteRef Coincidence =
        LibraryNoteRef.Create("D5/L/LieTheory/baake1997coincidence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least common denominator of the rotation matrix of a primitive integer quaternion is the odd "
        + "part of its norm.",
        H("Denominators of rational rotations"),
        Blocks(
            Paragraph(
                Text("A quaternion is a sum "),
                M(F.Id("a"), Plus, F.Id("bi"), Plus, F.Id("cj"), Plus, F.Id("dk")),
                Text(", where "),
                M(
                    F.Id("i"), Caret, Grp(D(2)), Eq, F.Id("j"), Caret, Grp(D(2)), Eq, F.Id("k"), Caret, Grp(D(2)), Eq,
                    Minus, D(1)),
                Text(" and "),
                M(F.Id("ij"), Eq, F.Id("k"), Eq, Minus, F.Id("ji")),
                Text(". Its norm "),
                M(
                    Op("N"), Open, F.Id("q"), Close, Eq, F.Id("a"), Caret, Grp(D(2)), Plus, F.Id("b"), Caret,
                    Grp(D(2)), Plus, F.Id("c"), Caret, Grp(D(2)), Plus, F.Id("d"), Caret, Grp(D(2))),
                Text(" is multiplicative. The set "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close),
                Text(" consists of the quaternions with rational coordinates and "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close),
                Text(" of those with integer coordinates.")),
            Paragraph(
                Text("An integer quaternion is called primitive if no integer larger than "),
                M(D(1)),
                Text(" divides all four coordinates.")),
            Paragraph(
                Text("The rotation matrix "),
                M(F.Id("R"), Underscore, Grp(F.Id("q"))),
                Text(" of a nonzero quaternion describes "),
                M(F.Id("v"), Sp, Mapsto, Sp, F.Id("qvq"), Caret, Grp(Minus, D(1))),
                Text(" on the pure quaternions. For an integer quaternion the entries of "),
                M(Op("N"), Open, F.Id("q"), Close, F.Id("R"), Underscore, Grp(F.Id("q"))),
                Text(" are integers, so "),
                M(Op("N"), Open, F.Id("q"), Close),
                Text(" is a common denominator. It is not always the least one. For "),
                M(F.Id("q"), Eq, D(1), Plus, F.Id("i")),
                Text(" the norm is "),
                M(D(2)),
                Text(" and the matrix is a quarter turn with integer entries.")),
            Definition("lcd", "The least common denominator of a matrix", LcdFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The number "),
                    M(Op("lcd"), Open, F.Id("M"), Close),
                    Text(" is the least common multiple of the nine denominators in lowest terms."))),
            Theorem("lcd_rotOf", "The odd part of the norm", LcdRotOfFormula(), AssessedProvenance.FromLiterature(Coincidence),
                Paragraph(
                    Text("The denominator of a rational rotation is always odd, and it is obtained from the "
                        + "norm of the primitive quaternion by removing the factor "),
                    M(D(1)),
                    Text(", "),
                    M(D(2)),
                    Text(" or "),
                    M(D(4)),
                    Text(". All three factors occur. The quaternions "),
                    M(D(1)),
                    Text(", "),
                    M(D(1), Plus, F.Id("i")),
                    Text(" and "),
                    M(D(1), Plus, F.Id("i"), Plus, F.Id("j"), Plus, F.Id("k")),
                    Text(" have the norms "),
                    M(D(1)),
                    Text(", "),
                    M(D(2)),
                    Text(" and "),
                    M(D(4)),
                    Text(", and their rotation matrices have integer entries.")),
                Paragraph(
                    Text("The trace of "),
                    M(F.Id("R"), Underscore, Grp(F.Id("q"))),
                    Text(" and its diagonal entries give "),
                    M(D(4), F.Id("a"), Caret, Grp(D(2))),
                    Text(", "),
                    M(D(4), F.Id("b"), Caret, Grp(D(2))),
                    Text(", "),
                    M(D(4), F.Id("c"), Caret, Grp(D(2))),
                    Text(" and "),
                    M(D(4), F.Id("d"), Caret, Grp(D(2))),
                    Text(" after multiplication by "),
                    M(Op("N"), Open, F.Id("q"), Close),
                    Text(", where "),
                    M(F.Id("a")),
                    Text(", "),
                    M(F.Id("b")),
                    Text(", "),
                    M(F.Id("c")),
                    Text(" and "),
                    M(F.Id("d")),
                    Text(" are the coordinates of "),
                    M(F.Id("q")),
                    Text(". A common denominator smaller than the odd part of the norm would therefore leave "
                        + "an odd prime that divides all coordinates. The powers of two are controlled by "),
                    Ref("D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_row"),
                    Text(".")),
                Paragraph(
                    Text("This is Proposition 3.2 of Baake, Solution of the coincidence problem, together "
                        + "with the remark after it."))))));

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
        "rotation-denominators-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula LcdFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("M"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Q")), Caret, Grp(D(3), Sp, Times, Sp, D(3)),
            Close, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("lcd"), Open,
            F.Id("M"), Close, Sp, Mid, Sp, F.Id("n"), Sp, Leftrightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("r"), Comma, Sp, F.Id("s"), Sp, InMacro, Sp, OpenBrace, D(1),
            Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Close, Comma, SemiSpace, F.Id("nM"), Underscore,
            Grp(F.Id("rs")), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Close));

    private static Formula LcdRotOfFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close,
            Close, Comma, SemiSpace, Op("Primitive"), Open, F.Id("q"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Op("lcd"), Open, F.Id("R"), Underscore, Grp(F.Id("q")), Close, Sp, Op("mod"), Sp, D(2), Eq,
            D(1), Sp, Land, Sp, Open, Exists, Sp, Open, F.Id("m"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1),
            Comma, Sp, D(2), CloseBrace, Close, Comma, SemiSpace, Op("N"), Open, F.Id("q"), Close, Eq, D(2), Caret,
            Grp(F.Id("m")), Sp, Cdot, Sp, Op("lcd"), Open, F.Id("R"), Underscore, Grp(F.Id("q")), Close, Close));
}
