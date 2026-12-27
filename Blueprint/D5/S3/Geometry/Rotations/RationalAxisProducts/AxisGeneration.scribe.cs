using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class AxisGenerationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rotation given by a primitive integer quaternion is a product of rational rotations about the "
        + "coordinate axes exactly when no prime of the form 4n + 3 divides the norm.",
        H("Which quaternions are products of axis quaternions"),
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
                Text("The rotations about the axis "),
                M(
                    F.Id("e"), Sp, InMacro, Sp, OpenBrace, F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, F.Id("k"),
                    CloseBrace),
                Text(" are the classes "),
                M(OpenBracket, F.Id("a"), Plus, F.Id("be"), CloseBracket),
                Text(" with rational "),
                M(F.Id("a")),
                Text(" and "),
                M(F.Id("b")),
                Text(". They form a group "),
                M(F.Id("T"), Underscore, Grp(F.Id("e"))),
                Text(". The three groups together generate the subgroup "),
                M(Mathcal, Grp(F.Id("A"))),
                Text(" of "),
                M(Mathcal, Grp(F.Id("P"))),
                Text(".")),
            Paragraph(
                Text("An integer quaternion is called primitive if no integer larger than "),
                M(D(1)),
                Text(" divides all four coordinates.")),
            Paragraph(
                Text("A product of the quaternions "),
                M(
                    F.Id("a"), Underscore, Grp(D(1)), Plus, F.Id("b"), Underscore, Grp(D(1)), F.Id("e"), Underscore,
                    Grp(D(1))),
                Text(", "),
                M(
                    F.Id("a"), Underscore, Grp(D(2)), Plus, F.Id("b"), Underscore, Grp(D(2)), F.Id("e"), Underscore,
                    Grp(D(2))),
                Text(" and so on has a norm that is a product of sums of two squares. After removal of "
                    + "common factors no prime that leaves remainder "),
                M(D(3)),
                Text(" on division by "),
                M(D(4)),
                Text(" divides it. The theorem says that this is the only obstruction.")),
            Theorem("cls_mem_axisGroup_iff", "The norm criterion", ClsMemAxisGroupIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For example "),
                    M(
                        OpenBracket, D(1), Plus, D(2), F.Id("i"), Plus, D(2), F.Id("j"), Plus, D(2), F.Id("k"),
                        CloseBracket),
                    Text(" is a product of axis rotations, because the norm is "),
                    M(D(1, 3)),
                    Text(". In fact "),
                    M(
                        Open, D(1), Minus, D(2), F.Id("i"), Close, Open, D(3), Plus, D(2), F.Id("j"), Close, Open,
                        D(1), Minus, D(2), F.Id("k"), Close, Eq, Minus, D(5), Open, D(1), Plus, D(2), F.Id("i"), Plus,
                        D(2), F.Id("j"), Plus, D(2), F.Id("k"), Close),
                    Text(". The class "),
                    M(OpenBracket, D(1), Plus, F.Id("i"), Plus, F.Id("j"), CloseBracket),
                    Text(" is not such a product, because the norm is "),
                    M(D(3)),
                    Text(".")),
                Paragraph(
                    Text("The condition concerns a primitive representative. The quaternion "),
                    M(D(3), Plus, D(3), F.Id("i")),
                    Text(" has norm "),
                    M(D(1, 8)),
                    Text(", but its class is "),
                    M(OpenBracket, D(1), Plus, F.Id("i"), CloseBracket),
                    Text(".")),
                Paragraph(
                    Text("The proof that the condition suffices is by induction on the norm. The prime "),
                    M(D(2)),
                    Text(" is removed by the quaternions "),
                    M(D(1), Plus, F.Id("e")),
                    Text(". Let "),
                    M(F.Id("p")),
                    Text(" be a prime factor of "),
                    M(Op("N"), Open, F.Id("q"), Close),
                    Text(" that leaves remainder "),
                    M(D(1)),
                    Text(". Modulo "),
                    M(F.Id("p")),
                    Text(" the quaternions become the matrices with two rows and two columns, and "),
                    M(F.Id("q")),
                    Text(" becomes a singular matrix, whose image is a line. If "),
                    M(F.Id("g")),
                    Text(" is a quaternion "),
                    M(F.Id("A"), Plus, F.Id("Bi")),
                    Text(" that moves this line to an eigenvector of "),
                    M(F.Id("j")),
                    Text(", then a left factor "),
                    M(F.Id("a"), Plus, F.Id("bj")),
                    Text(" of norm "),
                    M(F.Id("p")),
                    Text(" splits off from "),
                    M(F.Id("gq")),
                    Text(".")),
                Paragraph(
                    Text("The rotation must not introduce primes that are at least "),
                    M(F.Id("p")),
                    Text(". This is the point where the quotients of small Gaussian integers from "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers.exists_small_gaussian_quotient"),
                    Text(" are used. They supply quaternions "),
                    M(F.Id("A"), Plus, F.Id("Bi")),
                    Text(" that move the line to any wanted place, apart from two fixed ones, and whose "
                        + "norms have only prime factors below "),
                    M(F.Id("p")),
                    Text(". The induction then runs over the primes."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "axis-generation-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula ClsMemAxisGroupIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close,
            Close, Comma, SemiSpace, Op("Primitive"), Open, F.Id("q"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, OpenBracket, F.Id("q"), CloseBracket, Sp, InMacro, Sp, Mathcal, Grp(F.Id("A")), Sp,
            Leftrightarrow, Sp, Open, Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Op("prime"), Open, F.Id("p"), Close, Sp, Land, Sp, F.Id("p"), Sp, Op("mod"), Sp, D(4),
            Eq, D(3), Sp, Rightarrow, Sp, Neg, Sp, Open, F.Id("p"), Sp, Mid, Sp, Op("N"), Open, F.Id("q"), Close,
            Close, Close, Close));
}
