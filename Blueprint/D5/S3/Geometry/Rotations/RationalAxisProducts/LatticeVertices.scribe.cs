using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class LatticeVerticesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeVertices.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The products of rational axis rotations are exactly the quaternion classes that preserve the "
        + "standard lattice up to scale at every prime of the form 4n + 3.",
        H("Quaternion lattices over the p-adic numbers"),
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
                Text("Fix a prime "),
                M(F.Id("p")),
                Text(". Two integers are close to each other in the "),
                M(F.Id("p")),
                Text("-adic sense when their difference is divisible by a high power of "),
                M(F.Id("p")),
                Text(". The field "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" is the completion of the rational numbers for this distance, and "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" is the ring of "),
                M(F.Id("p")),
                Text("-adic integers inside it. The quaternions with coordinates in "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" form the lattice "),
                M(
                    F.Id("L"), Eq, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")),
                    Close),
                Text(" in the four-dimensional space "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close),
                Text(".")),
            Paragraph(
                Text("For an invertible quaternion "),
                M(F.Id("g")),
                Text(" over "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" the set "),
                M(
                    F.Id("gL"), Eq, OpenBrace, F.Id("gz"), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp, F.Id("L"),
                    CloseBrace),
                Text(" is again a lattice. Two lattices are called homothetic when one is a multiple of the "
                    + "other by a nonzero number in "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(". The homothety class of "),
                M(F.Id("gL")),
                Text(" is written "),
                M(Langle, Sp, F.Id("gL"), Sp, Rangle),
                Text(", the set of these classes is "),
                M(F.Id("V"), Underscore, Grp(F.Id("p"))),
                Text(", and "),
                M(F.Id("v"), Underscore, Grp(F.Id("p")), Eq, Langle, Sp, F.Id("L"), Sp, Rangle),
                Text(" is the standard class.")),
            Paragraph(
                Text("A rational quaternion "),
                M(F.Id("q")),
                Text(" acts on these classes by "),
                M(Langle, Sp, F.Id("gL"), Sp, Rangle, Sp, Mapsto, Sp, Langle, Sp, F.Id("qgL"), Sp, Rangle),
                Text(". A rational factor of "),
                M(F.Id("q")),
                Text(" has no effect, so the action depends only on the class "),
                M(OpenBracket, F.Id("q"), CloseBracket),
                Text(".")),
            Definition("Vertex", "Classes of quaternion lattices", VertexFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("In the formal text "),
                    M(F.Id("V"), Underscore, Grp(F.Id("p"))),
                    Text(" is the set of cosets of the group of all "),
                    M(F.Id("g")),
                    Text(" with "),
                    M(Langle, Sp, F.Id("gL"), Sp, Rangle, Eq, F.Id("v"), Underscore, Grp(F.Id("p"))),
                    Text(". Two elements have the same coset exactly when they give the same class of "
                        + "lattices."))),
            Definition("actV", "The action of rational quaternions", ActVFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The rational quaternion "),
                    M(F.Id("q")),
                    Text(" is regarded as a quaternion over "),
                    M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                    Text(" in the product "),
                    M(F.Id("qg")),
                    Text("."))),
            Theorem("actV_cls_stdVertex_iff", "When the standard class is fixed", ActVClsStdVertexIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An integer quaternion is primitive if its four coordinates have no common factor. "
                        + "The statement holds for every prime, including "),
                    M(D(2)),
                    Text(". For example "),
                    M(D(1), Plus, F.Id("i")),
                    Text(" moves "),
                    M(F.Id("v"), Underscore, Grp(D(2))),
                    Text(" and fixes "),
                    M(F.Id("v"), Underscore, Grp(F.Id("p"))),
                    Text(" for every odd "),
                    M(F.Id("p")),
                    Text(".")),
                Paragraph(
                    Text("If "),
                    M(F.Id("p")),
                    Text(" does not divide the norm, then the inverse "),
                    M(Overline, Grp(F.Id("q")), Slash, Op("N"), Open, F.Id("q"), Close),
                    Text(" has coordinates in "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                    Text(", and "),
                    M(F.Id("qL"), Eq, F.Id("L")),
                    Text(". Conversely let "),
                    M(F.Id("qL"), Eq, F.Id("cL")),
                    Text(". Then "),
                    M(F.Id("q"), Slash, F.Id("c")),
                    Text(" has coordinates in "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                    Text(" and "),
                    M(F.Id("q")),
                    Text(" is primitive, so "),
                    M(D(1), Slash, F.Id("c")),
                    Text(" lies in "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                    Text(". Also "),
                    M(F.Id("c"), Eq, F.Id("qz")),
                    Text(" with "),
                    M(F.Id("z"), Sp, InMacro, Sp, F.Id("L")),
                    Text(". The equation "),
                    M(
                        F.Id("c"), Caret, Grp(D(2)), Eq, Op("N"), Open, F.Id("q"), Close, Op("N"), Open, F.Id("z"),
                        Close),
                    Text(" then shows that "),
                    M(Op("N"), Open, F.Id("q"), Close),
                    Text(" is not divisible by "),
                    M(F.Id("p")),
                    Text("."))),
            Paragraph(
                Text("Let "),
                M(Mathcal, Grp(F.Id("A"))),
                Text(" be the group of all finite products of rational rotations about the coordinate axes, "
                    + "that is, the subgroup of "),
                M(Mathcal, Grp(F.Id("P"))),
                Text(" generated by the classes "),
                M(OpenBracket, F.Id("a"), Plus, F.Id("bi"), CloseBracket),
                Text(", "),
                M(OpenBracket, F.Id("a"), Plus, F.Id("bj"), CloseBracket),
                Text(" and "),
                M(OpenBracket, F.Id("a"), Plus, F.Id("bk"), CloseBracket),
                Text(" with rational "),
                M(F.Id("a")),
                Text(" and "),
                M(F.Id("b")),
                Text(".")),
            Theorem("mem_axisGroup_iff_forall_fix", "The axis group as a common stabiliser", MemAxisGroupIffForallFixFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Membership in "),
                    M(Mathcal, Grp(F.Id("A"))),
                    Text(" is a condition at each prime "),
                    M(F.Id("p")),
                    Text(" that leaves remainder "),
                    M(D(3)),
                    Text(" on division by "),
                    M(D(4)),
                    Text(", and the conditions at different primes are independent of each other. No "
                        + "condition arises at "),
                    M(D(2)),
                    Text(" and at the primes that leave remainder "),
                    M(D(1)),
                    Text(".")),
                Paragraph(
                    Text("The result combines the previous theorem with "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff"),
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
        "lattice-vertices-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula VertexFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("prime"),
            Open, F.Id("p"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, F.Id("V"), Underscore, Grp(F.Id("p")), Eq, OpenBrace, Langle, Sp, F.Id("g"), Mathbb,
            Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close, Sp, Rangle, Sp, Mid, Sp,
            F.Id("g"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Underscore,
            Grp(F.Id("p")), Close, Caret, Grp(Times), CloseBrace, Sp, Land, Sp, F.Id("v"), Underscore, Grp(F.Id("p")),
            Eq, Langle, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close,
            Sp, Rangle));

    private static Formula ActVFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("q"), Sp, InMacro,
            Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Caret, Grp(Times), Close, Open,
            F.Id("g"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Underscore,
            Grp(F.Id("p")), Close, Caret, Grp(Times), Close, Comma, SemiSpace, Op("prime"), Open, F.Id("p"), Close,
            Sp, Rightarrow),
        Row(
            Quad, Sp, OpenBracket, F.Id("q"), CloseBracket, Sp, Cdot, Sp, Langle, Sp, F.Id("g"), Mathbb,
            Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close, Sp, Rangle, Eq, Langle,
            Sp, F.Id("qg"), Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close,
            Sp, Rangle));

    private static Formula ActVClsStdVertexIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("q"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close, Close, Comma, SemiSpace, Op("prime"), Open,
            F.Id("p"), Close, Sp, Land, Sp, Op("Primitive"), Open, F.Id("q"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, OpenBracket, F.Id("q"), CloseBracket, Sp, Cdot, Sp, F.Id("v"), Underscore, Grp(F.Id("p")),
            Eq, F.Id("v"), Underscore, Grp(F.Id("p")), Sp, Leftrightarrow, Sp, Neg, Sp, Open, F.Id("p"), Sp, Mid, Sp,
            Op("N"), Open, F.Id("q"), Close, Close, Close));

    private static Formula MemAxisGroupIffForallFixFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("P")), Close, Comma, SemiSpace, F.Id("x"),
            Sp, InMacro, Sp, Mathcal, Grp(F.Id("A")), Sp, Leftrightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Op("prime"), Open, F.Id("p"), Close, Sp, Land, Sp, F.Id("p"), Sp, Op("mod"), Sp, D(4), Eq,
            D(3), Sp, Rightarrow, Sp, F.Id("x"), Sp, Cdot, Sp, F.Id("v"), Underscore, Grp(F.Id("p")), Eq, F.Id("v"),
            Underscore, Grp(F.Id("p")), Close));
}
