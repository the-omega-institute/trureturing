using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class ProjectiveQuaternionsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions.";
    private static readonly LibraryNoteRef Coincidence =
        LibraryNoteRef.Create("D5/L/LieTheory/baake1997coincidence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every rational quaternion up to rational factors is represented by exactly two integer quaternions "
        + "with coprime coordinates.",
        H("Rational quaternions up to scalar factors"),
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
                Text("Two rational quaternions give the same rotation exactly when one is a rational "
                    + "multiple of the other. It is therefore useful to choose a representative without "
                    + "denominators and without common factors. An integer quaternion is called primitive if "
                    + "no integer larger than "),
                M(D(1)),
                Text(" divides all four coordinates.")),
            Definition("cls", "The class of a quaternion", ClsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The same notation "),
                    M(OpenBracket, F.Id("q"), CloseBracket),
                    Text(" is used for rational quaternions. The value at "),
                    M(D(0)),
                    Text(" is a convention that makes the class defined for every quaternion."))),
            Definition("Primitive", "Primitive integer quaternions", PrimitiveFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The coordinates have no common factor larger than "),
                    M(D(1)),
                    Text(". The quaternion "),
                    M(D(0)),
                    Text(" is not primitive."))),
            Theorem("primitive_representative", "Primitive representatives", PrimitiveRepresentativeFormula(), AssessedProvenance.FromLiterature(Coincidence),
                Paragraph(
                    Text("Every class contains a primitive integer quaternion, and exactly two of them, "
                        + "which differ by the sign. The norm of the primitive representative is thus an "
                        + "invariant of the class.")),
                Paragraph(
                    Text("Multiplying by a common denominator and dividing by the greatest common divisor of "
                        + "the coordinates gives a primitive representative. If a rational multiple "),
                    M(F.Id("rq")),
                    Text(" of a primitive "),
                    M(F.Id("q")),
                    Text(" has integer coordinates, then "),
                    M(F.Id("r")),
                    Text(" is an integer. If "),
                    M(F.Id("rq")),
                    Text(" is primitive too, then "),
                    M(F.Id("r")),
                    Text(" divides all its coordinates, so "),
                    M(F.Id("r"), Eq, D(1)),
                    Text(" or "),
                    M(F.Id("r"), Eq, Minus, D(1)),
                    Text(".")),
                Paragraph(
                    Text("In terms of rotations this is the statement that the primitive quaternions "
                        + "parametrise the rational rotations two to one. Baake, Solution of the coincidence "
                        + "problem, equation (3.13) and the following paragraph, states it in this form."))),
            Paragraph(
                Text("The rotations about the three coordinate axes and the group they generate are defined "
                    + "next.")),
            Definition("torus", "Rotations about one axis", TorusFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("These are the classes whose rotation fixes the direction "),
                    M(F.Id("e")),
                    Text(". The class "),
                    M(OpenBracket, D(1), Plus, F.Id("i"), CloseBracket),
                    Text(" is a quarter turn about the first axis, and "),
                    M(OpenBracket, F.Id("i"), CloseBracket),
                    Text(" is a half turn."))),
            Definition("axisGroup", "Products of rotations about the axes", AxisGroupFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The angle brackets denote the subgroup of "),
                    M(Mathcal, Grp(F.Id("P"))),
                    Text(" that is generated by the set. Its elements are the finite products of rational "
                        + "rotations about the coordinate axes."))),
            Definition("axisZ", "Integer quaternions on an axis", AxisZFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The norm of "),
                    M(F.Id("a"), Plus, F.Id("be")),
                    Text(" is "),
                    M(F.Id("a"), Caret, Grp(D(2)), Plus, F.Id("b"), Caret, Grp(D(2))),
                    Text(". Every element of "),
                    M(F.Id("T"), Underscore, Grp(F.Id("e"))),
                    Text(" is the class of such a quaternion with coprime "),
                    M(F.Id("a")),
                    Text(" and "),
                    M(F.Id("b")),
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
        "projective-quaternions-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula ClsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close,
            Close, Comma, SemiSpace, F.Id("q"), Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp, OpenBracket, F.Id("q"),
            CloseBracket, Eq, F.Id("q"), Mathbb, Grp(F.Id("Q")), Caret, Grp(Times), Sp, InMacro, Sp, Mathcal,
            Grp(F.Id("P"))),
        Row(Land, Sp, OpenBracket, D(0), CloseBracket, Eq, D(1)));

    private static Formula PrimitiveFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, Colon,
            Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("Primitive"), Open, F.Id("a"), Plus, F.Id("bi"),
            Plus, F.Id("cj"), Plus, F.Id("dk"), Close, Sp, Leftrightarrow, Sp, Op("gcd"), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Close, Eq, D(1)));

    private static Formula PrimitiveRepresentativeFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("P")), Close, Comma, SemiSpace, Exists,
            Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close, Close,
            Comma, SemiSpace, Op("Primitive"), Open, F.Id("q"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("z"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Z")), Close, Close, Comma, SemiSpace, Open, Op("Primitive"), Open, F.Id("z"), Close, Sp,
            Land, Sp, OpenBracket, F.Id("z"), CloseBracket, Eq, F.Id("x"), Close, Sp, Leftrightarrow, Sp, Open,
            F.Id("z"), Eq, F.Id("q"), Sp, Lor, Sp, F.Id("z"), Eq, Minus, F.Id("q"), Close, Close));

    private static Formula TorusFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("e"), Sp, InMacro, Sp, OpenBrace, F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp,
            F.Id("k"), CloseBrace, Close, Comma, SemiSpace, F.Id("T"), Underscore, Grp(F.Id("e")), Eq, OpenBrace,
            OpenBracket, F.Id("a"), Plus, F.Id("be"), CloseBracket, Sp, Mid, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp,
            InMacro, Sp, Mathbb, Grp(F.Id("Q")), Comma, SemiSpace, Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp,
            Neq, Sp, Open, D(0), Comma, Sp, D(0), Close, CloseBrace));

    private static Formula AxisGroupFormula() => Rows(
        Row(
            Mathcal, Grp(F.Id("A")), Eq, Langle, Sp, F.Id("T"), Underscore, Grp(F.Id("i")), Sp, Cup, Sp, F.Id("T"),
            Underscore, Grp(F.Id("j")), Sp, Cup, Sp, F.Id("T"), Underscore, Grp(F.Id("k")), Sp, Rangle));

    private static Formula AxisZFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("e"), Sp, InMacro, Sp, OpenBrace, F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp,
            F.Id("k"), CloseBrace, Close, Open, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("ax"), Underscore, Grp(F.Id("e")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Eq, F.Id("a"), Plus, F.Id("be"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Z")), Close));
}
