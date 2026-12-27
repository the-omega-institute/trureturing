using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class RotationIsomorphismDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism.";
    private static readonly LibraryNoteRef Coincidence =
        LibraryNoteRef.Create("D5/L/LieTheory/baake1997coincidence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational quaternions up to scalar factors form the same group as the rational rotation matrices.",
        H("Rational quaternions and rational rotation matrices"),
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
                Text("A nonzero rational quaternion "),
                M(F.Id("q")),
                Text(" acts on the pure quaternions "),
                M(F.Id("xi"), Plus, F.Id("yj"), Plus, F.Id("zk")),
                Text(" by "),
                M(F.Id("v"), Sp, Mapsto, Sp, F.Id("qvq"), Caret, Grp(Minus, D(1))),
                Text(". This is a rotation of space, and it does not change when "),
                M(F.Id("q")),
                Text(" is multiplied by a rational number. The class of "),
                M(F.Id("q")),
                Text(" up to rational factors is written "),
                M(OpenBracket, F.Id("q"), CloseBracket),
                Text(", and "),
                M(
                    Mathcal, Grp(F.Id("P")), Eq, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Caret,
                    Grp(Times), Slash, Mathbb, Grp(F.Id("Q")), Caret, Grp(Times)),
                Text(" is the group of these classes.")),
            Paragraph(
                Text("A rotation matrix is called rational if its nine entries are rational numbers. The "
                    + "rational rotation matrices form the group "),
                M(Op("SO"), Underscore, Grp(D(3)), Open, Mathbb, Grp(F.Id("Q")), Close),
                Text(". Their columns are orthogonal unit vectors, and their determinant is "),
                M(D(1)),
                Text(".")),
            Definition("rotOf", "The rotation matrix of a quaternion", RotOfFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The columns of "),
                    M(F.Id("R"), Underscore, Grp(F.Id("q"))),
                    Text(" are the coordinates of "),
                    M(F.Id("qiq"), Caret, Grp(Minus, D(1))),
                    Text(", "),
                    M(F.Id("qjq"), Caret, Grp(Minus, D(1))),
                    Text(" and "),
                    M(F.Id("qkq"), Caret, Grp(Minus, D(1))),
                    Text(". For "),
                    M(F.Id("q"), Eq, D(0)),
                    Text(" the inverse is taken to be "),
                    M(D(0)),
                    Text(", and the matrix is "),
                    M(D(0)),
                    Text("."))),
            Theorem("rot_isomorphism", "All rational rotations come from rational quaternions", RotIsomorphismFormula(), AssessedProvenance.FromLiterature(Coincidence),
                Paragraph(
                    Text("The homomorphism is the map "),
                    M(OpenBracket, F.Id("q"), CloseBracket, Sp, Mapsto, Sp, F.Id("R"), Underscore, Grp(F.Id("q"))),
                    Text(". It is injective because a quaternion that commutes with "),
                    M(F.Id("i")),
                    Text(", "),
                    M(F.Id("j")),
                    Text(" and "),
                    M(F.Id("k")),
                    Text(" is a rational number.")),
                Paragraph(
                    Text("For surjectivity a quaternion is computed from the entries of a rational rotation "
                        + "matrix "),
                    M(F.Id("M")),
                    Text(". Four formulas are available, one of which has first coordinate "),
                    M(
                        D(1), Plus, F.Id("M"), Underscore, Grp(D(1, 1)), Plus, F.Id("M"), Underscore, Grp(D(2, 2)),
                        Plus, F.Id("M"), Underscore, Grp(D(3, 3))),
                    Text(" and the others "),
                    M(F.Id("M"), Underscore, Grp(D(3, 2)), Minus, F.Id("M"), Underscore, Grp(D(2, 3))),
                    Text(", "),
                    M(F.Id("M"), Underscore, Grp(D(1, 3)), Minus, F.Id("M"), Underscore, Grp(D(3, 1))),
                    Text(" and "),
                    M(F.Id("M"), Underscore, Grp(D(2, 1)), Minus, F.Id("M"), Underscore, Grp(D(1, 2))),
                    Text(". At least one of the four resulting quaternions is not "),
                    M(D(0)),
                    Text(", and each nonzero one has the rotation matrix "),
                    M(F.Id("M")),
                    Text(". No square roots occur.")),
                Paragraph(
                    Text("The correspondence is classical. Baake, Solution of the coincidence problem, "
                        + "equation (3.13), uses it to parametrise "),
                    M(Op("SO"), Underscore, Grp(D(3)), Open, Mathbb, Grp(F.Id("Q")), Close),
                    Text(" by integer quaternions."))))));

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
        "rotation-isomorphism-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula RotOfFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close,
            Close, Open, F.Id("x"), Comma, Sp, F.Id("y"), Comma, Sp, F.Id("z"), Comma, Sp, F.Id("u"), Comma, Sp,
            F.Id("v"), Comma, Sp, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Q")), Close, Comma),
        Row(
            Quad, Sp, F.Id("R"), Underscore, Grp(F.Id("q")), Open, F.Id("x"), Comma, Sp, F.Id("y"), Comma, Sp,
            F.Id("z"), Close, Eq, Open, F.Id("u"), Comma, Sp, F.Id("v"), Comma, Sp, F.Id("w"), Close, Sp,
            Leftrightarrow, Sp, F.Id("q"), Open, F.Id("xi"), Plus, F.Id("yj"), Plus, F.Id("zk"), Close, F.Id("q"),
            Caret, Grp(Minus, D(1)), Eq, F.Id("ui"), Plus, F.Id("vj"), Plus, F.Id("wk")));

    private static Formula RotIsomorphismFormula() => Rows(
        Row(
            Exists, Sp, Open, Rho, Sp, Colon, Sp, Mathcal, Grp(F.Id("P")), Sp, To, Sp, Op("SO"), Underscore,
            Grp(D(3)), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, Open, Forall, Sp, Open,
            F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("P")), Close, Comma, SemiSpace, Rho,
            Open, F.Id("xy"), Close, Eq, Rho, Open, F.Id("x"), Close, Rho, Open, F.Id("y"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, F.Id("q"), Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp,
            Rho, Open, OpenBracket, F.Id("q"), CloseBracket, Close, Eq, F.Id("R"), Underscore, Grp(F.Id("q")), Close),
        Row(Quad, Sp, Land, Sp, Op("Bijective"), Open, Rho, Close));
}
