using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class GateCosetsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/GateCosets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finest description of rational rotations that ignores turns about one axis and is respected by "
        + "sixty-four quaternion gates is given by the cosets of the axis group.",
        H("Quaternion gates and the cosets of the axis group"),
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
                Text("For signs "),
                M(
                    F.Id("a"), Underscore, Grp(D(1)), Comma, Sp, F.Id("a"), Underscore, Grp(D(2)), Comma, Sp,
                    F.Id("a"), Underscore, Grp(D(3)), Sp, InMacro, Sp, OpenBrace, D(1), Comma, Sp, Minus, D(1),
                    CloseBrace),
                Text(" let "),
                M(
                    F.Id("u"), Underscore, Grp(F.Id("a")), Eq, Open, D(1), Plus, F.Id("a"), Underscore, Grp(D(1)),
                    F.Id("i"), Plus, F.Id("a"), Underscore, Grp(D(2)), F.Id("j"), Plus, F.Id("a"), Underscore,
                    Grp(D(3)), F.Id("k"), Close, Slash, D(2)),
                Text(". This quaternion has norm "),
                M(D(1)),
                Text(", and its rotation is a rotation by "),
                M(D(1, 2, 0)),
                Text(" degrees about a diagonal of the cube. A pair "),
                M(F.Id("g"), Eq, Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" of sign triples defines the gate "),
                M(
                    F.Id("g"), Open, F.Id("q"), Close, Eq, F.Id("u"), Underscore, Grp(F.Id("a")), F.Id("q"), Overline,
                    Grp(F.Id("u"), Underscore, Grp(F.Id("b")))),
                Text(". There are "),
                M(D(6, 4)),
                Text(" gates.")),
            Paragraph(
                Text("Suppose that a rotation "),
                M(OpenBracket, F.Id("q"), CloseBracket),
                Text(" is to be recorded only up to a turn about the first axis that is performed before it. "
                    + "Then "),
                M(OpenBracket, F.Id("q"), CloseBracket),
                Text(" and "),
                M(OpenBracket, F.Id("q"), CloseBracket, F.Id("x")),
                Text(" are regarded as the same for every "),
                M(F.Id("x"), Sp, InMacro, Sp, F.Id("T"), Underscore, Grp(F.Id("i"))),
                Text(". The gates do not respect this identification, since the factor on the right moves "
                    + "the axis. The question is what remains visible if the identification is enlarged until "
                    + "every gate respects it.")),
            Theorem("action_coset", "A gate acts on cosets through its left factor", ActionCosetFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The cosets are the sets "),
                    M(F.Id("x"), Mathcal, Grp(F.Id("A"))),
                    Text(" for "),
                    M(F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("P"))),
                    Text(". The gate "),
                    M(Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" sends the coset "),
                    M(F.Id("x"), Mathcal, Grp(F.Id("A"))),
                    Text(" to "),
                    M(
                        OpenBracket, F.Id("u"), Underscore, Grp(F.Id("a")), CloseBracket, F.Id("x"), Mathcal,
                        Grp(F.Id("A"))),
                    Text(", whatever "),
                    M(F.Id("b")),
                    Text(" is.")),
                Paragraph(
                    Text("Twice "),
                    M(F.Id("u"), Underscore, Grp(F.Id("b"))),
                    Text(" is an integer quaternion of norm "),
                    M(D(4)),
                    Text(". Its class belongs to "),
                    M(Mathcal, Grp(F.Id("A"))),
                    Text(" by "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff"),
                    Text(", and so the right factor disappears in the coset."))),
            Theorem("isLeast_gate_invariant", "The finest relation respected by the gates", IsLeastGateInvariantFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The relation that calls "),
                    M(F.Id("x")),
                    Text(" and "),
                    M(F.Id("y")),
                    Text(" equivalent when "),
                    M(F.Id("x"), Mathcal, Grp(F.Id("A")), Eq, F.Id("y"), Mathcal, Grp(F.Id("A"))),
                    Text(" satisfies both hypotheses itself. The formal statement contains this as well: the "
                        + "relation given by the cosets is the least element of the set of all equivalence "
                        + "relations with the two properties.")),
                Paragraph(
                    Text("Fix a relation with the two properties and consider the classes "),
                    M(F.Id("u")),
                    Text(" with "),
                    M(F.Id("x"), Sp, Sim, Sp, F.Id("xu")),
                    Text(" for all "),
                    M(F.Id("x")),
                    Text(". They form a group that contains "),
                    M(F.Id("T"), Underscore, Grp(F.Id("i"))),
                    Text(". A gate changes "),
                    M(OpenBracket, F.Id("q"), CloseBracket),
                    Text(" and "),
                    M(OpenBracket, F.Id("q"), CloseBracket, F.Id("u")),
                    Text(" to classes that differ by the conjugate of "),
                    M(F.Id("u")),
                    Text(" under the right factor "),
                    M(F.Id("u"), Underscore, Grp(F.Id("b"))),
                    Text(". These rotations by "),
                    M(D(1, 2, 0)),
                    Text(" degrees permute the axes, so the group also contains "),
                    M(F.Id("T"), Underscore, Grp(F.Id("j"))),
                    Text(" and "),
                    M(F.Id("T"), Underscore, Grp(F.Id("k"))),
                    Text(". Hence it contains "),
                    M(Mathcal, Grp(F.Id("A"))),
                    Text(".")),
                Paragraph(
                    Text("Consequently the information about a rational rotation that survives consists of "
                        + "its behaviour at the primes that leave remainder "),
                    M(D(3)),
                    Text(" on division by "),
                    M(D(4)),
                    Text(". This is made precise in "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/VertexCosets.vertexMap_bijective_equivariant"),
                    Text("."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "gate-cosets-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula ActionCosetFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, OpenBrace, D(1), Comma, Sp, Minus,
            D(1), CloseBrace, Caret, Grp(D(3)), Close, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, F.Id("q"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, OpenBracket, F.Id("u"), Underscore, Grp(F.Id("a")), F.Id("q"), Overline, Grp(F.Id("u"),
            Underscore, Grp(F.Id("b"))), CloseBracket, Mathcal, Grp(F.Id("A")), Eq, OpenBracket, F.Id("u"),
            Underscore, Grp(F.Id("a")), CloseBracket, OpenBracket, F.Id("q"), CloseBracket, Mathcal, Grp(F.Id("A"))));

    private static Formula IsLeastGateInvariantFormula() => Rows(
        Row(
            Forall, Sp, Open, Sim, Sp, Colon, Sp, Op("EquivalenceRelation"), Open, Mathcal, Grp(F.Id("P")), Close,
            Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("P")), Close, Open,
            F.Id("u"), Sp, InMacro, Sp, F.Id("T"), Underscore, Grp(F.Id("i")), Close, Comma, SemiSpace, F.Id("x"), Sp,
            Sim, Sp, F.Id("xu"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, OpenBrace,
            D(1), Comma, Sp, Minus, D(1), CloseBrace, Caret, Grp(D(3)), Close, Open, F.Id("q"), Comma, Sp, F.Id("r"),
            Sp, InMacro, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace,
            F.Id("q"), Sp, Neq, Sp, D(0), Sp, Land, Sp, F.Id("r"), Sp, Neq, Sp, D(0), Sp, Land, Sp, OpenBracket,
            F.Id("q"), CloseBracket, Sp, Sim, Sp, OpenBracket, F.Id("r"), CloseBracket, Sp, Rightarrow, Sp,
            OpenBracket, F.Id("u"), Underscore, Grp(F.Id("a")), F.Id("q"), Overline, Grp(F.Id("u"), Underscore,
            Grp(F.Id("b"))), CloseBracket, Sp, Sim, Sp, OpenBracket, F.Id("u"), Underscore, Grp(F.Id("a")), F.Id("r"),
            Overline, Grp(F.Id("u"), Underscore, Grp(F.Id("b"))), CloseBracket, Close),
        Row(
            Quad, Sp, Rightarrow, Sp, Open, Forall, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp,
            Mathcal, Grp(F.Id("P")), Close, Comma, SemiSpace, F.Id("x"), Mathcal, Grp(F.Id("A")), Eq, F.Id("y"),
            Mathcal, Grp(F.Id("A")), Sp, Rightarrow, Sp, F.Id("x"), Sp, Sim, Sp, F.Id("y"), Close));
}
