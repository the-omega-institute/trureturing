using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices.PadicTree;

internal sealed class HurwitzMachineDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At an odd prime a state of the quaternion machine determines a vertex of a tree and an integer, and "
        + "these two determine which rules fire and when the machine halts; a rule moves the vertex by a tree "
        + "automorphism, and whether it applies depends on an overlap of two root paths.",
        H("The quaternion machine on a tree"),
        Blocks(
            Paragraph(
                Text("A rational quaternion is a sum "),
                M(F.Id("a"), Plus, F.Id("bi"), Plus, F.Id("cj"), Plus, F.Id("dk")),
                Text(" with rational coefficients, where "),
                M(
                    F.Id("i"), Caret, Grp(D(2)), Eq, F.Id("j"), Caret, Grp(D(2)), Eq, F.Id("k"), Caret, Grp(D(2)), Eq,
                    Minus, D(1)),
                Text(" and "),
                M(F.Id("ij"), Eq, F.Id("k"), Eq, Minus, F.Id("ji")),
                Text(". Its conjugate "),
                M(Overline, Grp(F.Id("x"))),
                Text(" has the opposite signs at "),
                M(F.Id("i")),
                Text(", "),
                M(F.Id("j")),
                Text(" and "),
                M(F.Id("k")),
                Text(", and its reduced norm "),
                M(
                    Op("N"), Open, F.Id("x"), Close, Eq, F.Id("x"), Overline, Grp(F.Id("x")), Eq, F.Id("a"), Caret,
                    Grp(D(2)), Plus, F.Id("b"), Caret, Grp(D(2)), Plus, F.Id("c"), Caret, Grp(D(2)), Plus, F.Id("d"),
                    Caret, Grp(D(2))),
                Text(" is multiplicative. The Hurwitz order "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(" is the ring of quaternions whose four coefficients are all integers or all halves of "
                    + "odd integers, and "),
                M(Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket),
                Text(" is the ring of quaternions that some power of "),
                M(F.Id("p")),
                Text(" carries into "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(".")),
            Paragraph(
                Text("A program "),
                M(F.Id("Q")),
                Text(" is a finite list of quaternions. One step of the machine multiplies the state on the "
                    + "right by the first entry of "),
                M(F.Id("Q")),
                Text(" for which the product lies in "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(", and the machine halts when no entry does. The number of steps from "),
                M(Psi),
                Text(" is written "),
                M(Op("time"), Open, Op("step"), Underscore, Grp(F.Id("Q")), Comma, Sp, Psi, Close),
                Text(", as in "),
                Ref("D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime"),
                Text(".")),
            Paragraph(
                Text("Let "),
                M(Varphi),
                Text(" be an integral splitting at a prime "),
                M(F.Id("p")),
                Text(", that is, a ring homomorphism to the two by two matrices over "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" that makes Hurwitz quaternions integral. Such maps exist exactly at the odd primes. The tree "),
                M(Op("T"), Underscore, Grp(F.Id("p"))),
                Text(" has as vertices the lattices in "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2))),
                Text(" up to scaling, and its root "),
                M(F.Id("o"), Underscore, Grp(F.Id("p"))),
                Text(" is the class of "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2))),
                Text(". The height "),
                M(Op("h"), Underscore, Grp(F.Id("p")), Open, F.Id("x"), Close),
                Text(" is the exponent of "),
                M(F.Id("p")),
                Text(" in the norm of "),
                M(F.Id("x")),
                Text(", and the content "),
                M(Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("x"), Close),
                Text(" is the largest "),
                M(F.Id("c")),
                Text(" for which "),
                M(F.Id("p"), Caret, Grp(Minus, F.Id("c")), F.Id("x")),
                Text(" lies in "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(".")),
            Definition("vertex", "The vertex of a quaternion", VertexFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For "),
                    M(F.Id("x"), Sp, Neq, Sp, D(0)),
                    Text(" this is the class of the lattice "),
                    M(
                        Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2)), Varphi, Open, F.Id("x"),
                        Close),
                    Text("."))),
            Definition("treeMul", "The automorphism of a quaternion", TreeMulFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every nonzero quaternion acts on the tree through its matrix."))),
            Definition("firedRule", "The rule that fires", FiredRuleFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The plus sign joins lists, and "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert),
                    Text(" is the length of "),
                    M(F.Id("A")),
                    Text(". So positions in the program are counted from zero."))),
            Theorem("dist_rootVertex_vertex", "Height, content and distance", DistRootVertexVertexFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("If all powers of "),
                    M(F.Id("p")),
                    Text(" are divided out of "),
                    M(F.Id("x")),
                    Text(", then the height that remains is the distance of its vertex from the root."))),
            Theorem("content_mul", "How the content changes under multiplication", ContentMulFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The number "),
                    M(
                        Op("common"), Underscore, Grp(Op("T"), Underscore, Grp(F.Id("p")), Comma, F.Id("o"),
                        Underscore, Grp(F.Id("p"))), Open, F.Id("v"), Comma, Sp, F.Id("a"), Close),
                    Text(" counts the edges shared by the paths from the root to "),
                    M(F.Id("v")),
                    Text(" and to "),
                    M(F.Id("a")),
                    Text(". Heights add up under multiplication, but contents do not. The product may be "
                        + "divisible by a higher power of "),
                    M(F.Id("p")),
                    Text(" than its factors suggest, and the overlap measures the surplus.")),
                Paragraph(
                    Text("By the previous theorem "),
                    M(D(2), Op("c"), Underscore, Grp(F.Id("p")), Open, Psi, Sp, F.Id("q"), Close),
                    Text(" is the height of "),
                    M(Psi, Sp, F.Id("q")),
                    Text(" minus the distance from the root to "),
                    M(
                        Op("g"), Underscore, Grp(F.Id("q")), Open, Op("v"), Underscore, Grp(Varphi), Open, Psi, Close,
                        Close),
                    Text(". Apply "),
                    M(Op("g"), Underscore, Grp(F.Id("q")), Caret, Grp(Minus, D(1))),
                    Text(" to this distance. It becomes the distance between "),
                    M(Op("v"), Underscore, Grp(Varphi), Open, Psi, Close),
                    Text(" and "),
                    M(
                        Op("g"), Underscore, Grp(F.Id("q")), Caret, Grp(Minus, D(1)), Open, F.Id("o"), Underscore,
                        Grp(F.Id("p")), Close),
                    Text(", which is the sum of the two distances from the root minus twice the overlap.")),
                Paragraph(
                    Text("The third line says when the rule "),
                    M(F.Id("q")),
                    Text(" applies. By the last line, the first rule of a program always applies at a state "
                        + "whose content is large enough."))),
            Theorem("firedRule_congr", "The choice of a rule needs finitely many edges", FiredRuleCongrFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The paths run in the tree "),
                    M(Op("T"), Underscore, Grp(F.Id("p"))),
                    Text(", and "),
                    M(F.Id("P"), Open, F.Id("k"), Close),
                    Text(" is the vertex that "),
                    M(F.Id("P")),
                    Text(" reaches after "),
                    M(F.Id("k")),
                    Text(" edges, or its last vertex if "),
                    M(F.Id("P")),
                    Text(" is shorter. The constants "),
                    M(F.Id("M")),
                    Text(" and "),
                    M(F.Id("R")),
                    Text(" depend only on the program. To choose the rule, the machine needs the content up "
                        + "to the bound "),
                    M(F.Id("M")),
                    Text(" and the first "),
                    M(F.Id("R")),
                    Text(" edges of the path from the root to the vertex of the state.")),
                Paragraph(
                    Text("One can picture the path as a stored word of which only a beginning of bounded "
                        + "length is read, next to one counter that is read only up to a bound."))),
            Theorem("run_congr", "Vertex and content determine the run", RunCongrFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("trace"), Underscore, Grp(F.Id("Q")), Open, F.Id("n"), Comma, Sp, F.Id("x"), Close),
                    Text(" is "),
                    M(Op("none")),
                    Text(" if the machine makes fewer than "),
                    M(F.Id("n")),
                    Text(" steps from "),
                    M(F.Id("x")),
                    Text(". Otherwise it is the triple of the vertex, the content and the fired rule of the "
                        + "state "),
                    M(F.Id("z")),
                    Text(" after "),
                    M(F.Id("n")),
                    Text(" steps, in symbols")),
                new DocumentBlock.DisplayFormula(Rows(
                    Row(
                        Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket,
                        Op("Fact"), Open, Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp,
                        Colon, Sp, Op("RingHom"), Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close,
                        Comma, Sp, Op("Mat"), Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore,
                        Grp(F.Id("p")), Close, Close, Close, Open, F.Id("Q"), Sp, Colon, Sp, Op("List"), Open, Mathbb,
                        Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Close, Open, F.Id("n"), Sp, Colon,
                        Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")),
                        Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma),
                    Row(
                        Quad, Sp, Open, Op("run"), Underscore, Grp(F.Id("Q")), Open, F.Id("n"), Comma, Sp, F.Id("x"),
                        Close, Eq, Op("none"), Sp, Rightarrow, Sp, Op("trace"), Underscore, Grp(F.Id("Q")), Open,
                        F.Id("n"), Comma, Sp, F.Id("x"), Close, Eq, Op("none"), Close),
                    Row(
                        Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("z"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open,
                        Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, Op("run"), Underscore, Grp(F.Id("Q")),
                        Open, F.Id("n"), Comma, Sp, F.Id("x"), Close, Eq, Op("some"), Open, F.Id("z"), Close, Sp,
                        Rightarrow, Sp, Op("trace"), Underscore, Grp(F.Id("Q")), Open, F.Id("n"), Comma, Sp,
                        F.Id("x"), Close, Eq, Op("some"), Open, Op("v"), Underscore, Grp(Varphi), Open, F.Id("z"),
                        Close, Comma, Sp, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("z"), Close, Comma, Sp,
                        Op("fired"), Underscore, Grp(F.Id("Q")), Open, F.Id("z"), Close, Close))),
                Paragraph(
                    Text("So the machine may be viewed as a machine whose states are pairs of a vertex and "
                        + "an integer. By the previous theorems one step moves the vertex by an automorphism "
                        + "and changes the integer by an explicit amount."))))));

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
        "hurwitz-machine-tree-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula VertexFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Open, F.Id("x"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace,
            Op("v"), Underscore, Grp(Varphi), Open, F.Id("x"), Close, Eq, Op("vert"), Open, Varphi, Open, F.Id("x"),
            Close, Close));

    private static Formula TreeMulFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Open, F.Id("q"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Caret, Grp(Times), Close,
            Open, Lambda, Sp, Colon, Sp, Op("Lat"), Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Op("g"),
            Underscore, Grp(F.Id("q")), Open, OpenBracket, Lambda, CloseBracket, Close, Eq, OpenBracket, Lambda,
            Varphi, Open, F.Id("q"), Close, CloseBracket));

    private static Formula FiredRuleFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("Q"), Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Close, Open, Psi, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Comma),
        Row(
            Quad, Sp, Open, Open, Forall, Sp, F.Id("q"), Sp, InMacro, Sp, F.Id("Q"), Comma, SemiSpace, Neg, Sp, Open,
            Psi, Sp, F.Id("q"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Close, Close, Sp, Rightarrow, Sp,
            Op("fired"), Underscore, Grp(F.Id("Q")), Open, Psi, Close, Eq, Op("none"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("List"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Close, Open, F.Id("q"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace,
            F.Id("Q"), Eq, F.Id("A"), Plus, OpenBracket, F.Id("q"), CloseBracket, Plus, F.Id("B"), Sp, Land, Sp, Open,
            Forall, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("A"), Comma, SemiSpace, Neg, Sp, Open, Psi, Sp, F.Id("r"),
            Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Close, Close, Sp, Land, Sp, Psi, Sp, F.Id("q"), Sp, InMacro, Sp,
            Mathcal, Grp(F.Id("H"))),
        Row(
            Quad, Sp, Quad, Sp, Rightarrow, Sp, Op("fired"), Underscore, Grp(F.Id("Q")), Open, Psi, Close, Eq,
            Op("some"), Open, Lvert, Sp, F.Id("A"), Sp, Rvert, Close, Close));

    private static Formula DistRootVertexVertexFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma,
            SemiSpace, Op("Integral"), Open, Varphi, Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("x"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace,
            F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket,
            Sp, Rightarrow, Sp, F.Id("x"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("dist"), Underscore, Grp(Op("T"), Underscore, Grp(F.Id("p"))), Open, F.Id("o"), Underscore,
            Grp(F.Id("p")), Comma, Sp, Op("v"), Underscore, Grp(Varphi), Open, F.Id("x"), Close, Close, Eq, Op("h"),
            Underscore, Grp(F.Id("p")), Open, F.Id("x"), Close, Minus, D(2), Op("c"), Underscore, Grp(F.Id("p")),
            Open, F.Id("x"), Close));

    private static Formula ContentMulFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma,
            SemiSpace, Op("Integral"), Open, Varphi, Close, Sp, Rightarrow, Sp, Forall, Sp, Open, Psi, Sp, Colon, Sp,
            Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, Psi, Sp, InMacro,
            Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket, Sp, Rightarrow, Sp, Psi,
            Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")),
            Open, Mathbb, Grp(F.Id("Q")), Close, Caret, Grp(Times), Close, Comma, SemiSpace, F.Id("q"), Sp, InMacro,
            Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket, Sp, Rightarrow),
        Row(
            Quad, Sp, Op("v"), Underscore, Grp(Varphi), Open, Psi, Sp, F.Id("q"), Close, Eq, Op("g"), Underscore,
            Grp(F.Id("q")), Open, Op("v"), Underscore, Grp(Varphi), Open, Psi, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Op("c"), Underscore, Grp(F.Id("p")), Open, Psi, Sp, F.Id("q"), Close, Eq, Op("c"),
            Underscore, Grp(F.Id("p")), Open, Psi, Close, Plus, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("q"),
            Close, Plus, Op("common"), Underscore, Grp(Op("T"), Underscore, Grp(F.Id("p")), Comma, F.Id("o"),
            Underscore, Grp(F.Id("p"))), Open, Op("v"), Underscore, Grp(Varphi), Open, Psi, Close, Comma, Sp, Op("g"),
            Underscore, Grp(F.Id("q")), Caret, Grp(Minus, D(1)), Open, F.Id("o"), Underscore, Grp(F.Id("p")), Close,
            Close),
        Row(
            Quad, Sp, Land, Sp, Open, Psi, Sp, F.Id("q"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp,
            Leftrightarrow, Sp, Minus, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("q"), Close, Minus,
            Op("common"), Underscore, Grp(Op("T"), Underscore, Grp(F.Id("p")), Comma, F.Id("o"), Underscore,
            Grp(F.Id("p"))), Open, Op("v"), Underscore, Grp(Varphi), Open, Psi, Close, Comma, Sp, Op("g"), Underscore,
            Grp(F.Id("q")), Caret, Grp(Minus, D(1)), Open, F.Id("o"), Underscore, Grp(F.Id("p")), Close, Close, Sp,
            Leq, Sp, Op("c"), Underscore, Grp(F.Id("p")), Open, Psi, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Minus, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("q"), Close, Sp, Leq, Sp,
            Op("c"), Underscore, Grp(F.Id("p")), Open, Psi, Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("Q"),
            Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close,
            Close, Comma, SemiSpace, Op("step"), Underscore, Grp(OpenBracket, F.Id("q"), CloseBracket, Plus,
            F.Id("Q")), Open, Psi, Close, Eq, Op("some"), Open, Psi, Sp, F.Id("q"), Close, Close));

    private static Formula FiredRuleCongrFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma,
            SemiSpace, Op("Integral"), Open, Varphi, Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("Q"), Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Q")), Close, Close, Close, Comma, SemiSpace, Open, Forall, Sp, F.Id("q"), Sp, InMacro,
            Sp, F.Id("Q"), Comma, SemiSpace, F.Id("q"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1),
            Slash, F.Id("p"), CloseBracket, Sp, Land, Sp, F.Id("q"), Sp, Neq, Sp, D(0), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("M"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Open, F.Id("R"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Open, Forall, Sp, F.Id("q"), Sp, InMacro, Sp,
            F.Id("Q"), Comma, SemiSpace, Minus, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("q"), Close, Sp, Leq,
            Sp, F.Id("M"), Close, Sp, Rightarrow, Sp, Open, Forall, Sp, F.Id("q"), Sp, InMacro, Sp, F.Id("Q"), Comma,
            SemiSpace, Op("h"), Underscore, Grp(F.Id("p")), Open, F.Id("q"), Close, Minus, D(2), Op("c"), Underscore,
            Grp(F.Id("p")), Open, F.Id("q"), Close, Sp, Leq, Sp, F.Id("R"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, F.Id("x"), Sp, InMacro, Sp, Mathcal,
            Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket, Sp, Rightarrow, Sp, F.Id("x"), Sp, Neq,
            Sp, D(0), Sp, Rightarrow, Sp, F.Id("y"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1),
            Slash, F.Id("p"), CloseBracket, Sp, Rightarrow, Sp, F.Id("y"), Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp,
            Op("min"), Open, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("x"), Close, Comma, Sp, F.Id("M"), Close,
            Eq, Op("min"), Open, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("y"), Close, Comma, Sp, F.Id("M"),
            Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("P"), Sp, Colon, Sp, Op("Path"), Open, F.Id("o"), Underscore,
            Grp(F.Id("p")), Comma, Sp, Op("v"), Underscore, Grp(Varphi), Open, F.Id("x"), Close, Close, Close, Open,
            F.Id("S"), Sp, Colon, Sp, Op("Path"), Open, F.Id("o"), Underscore, Grp(F.Id("p")), Comma, Sp, Op("v"),
            Underscore, Grp(Varphi), Open, F.Id("y"), Close, Close, Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Open, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, F.Id("k"), Sp, Leq, Sp, F.Id("R"), Sp, Rightarrow, Sp, F.Id("P"), Open, F.Id("k"),
            Close, Eq, F.Id("S"), Open, F.Id("k"), Close, Close, Sp, Rightarrow, Sp, Op("fired"), Underscore,
            Grp(F.Id("Q")), Open, F.Id("x"), Close, Eq, Op("fired"), Underscore, Grp(F.Id("Q")), Open, F.Id("y"),
            Close));

    private static Formula RunCongrFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Varphi, Sp, Colon, Sp, Op("RingHom"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Comma, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Close, Comma,
            SemiSpace, Op("Integral"), Open, Varphi, Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("Q"), Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Q")), Close, Close, Close, Comma, SemiSpace, Open, Forall, Sp, F.Id("q"), Sp, InMacro,
            Sp, F.Id("Q"), Comma, SemiSpace, F.Id("q"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1),
            Slash, F.Id("p"), CloseBracket, Sp, Land, Sp, F.Id("q"), Sp, Neq, Sp, D(0), Close, Sp, Rightarrow, Sp,
            Forall, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")),
            OpenBracket, D(1), Slash, F.Id("p"), CloseBracket, Sp, Rightarrow, Sp, F.Id("x"), Sp, Neq, Sp, D(0), Sp,
            Rightarrow, Sp, F.Id("y"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"),
            CloseBracket, Sp, Rightarrow, Sp, F.Id("y"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("v"), Underscore, Grp(Varphi), Open, F.Id("x"), Close, Eq, Op("v"), Underscore, Grp(Varphi),
            Open, F.Id("y"), Close, Sp, Rightarrow, Sp, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("x"), Close,
            Eq, Op("c"), Underscore, Grp(F.Id("p")), Open, F.Id("y"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Open, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Op("trace"), Underscore, Grp(F.Id("Q")), Open, F.Id("n"), Comma, Sp, F.Id("x"), Close,
            Eq, Op("trace"), Underscore, Grp(F.Id("Q")), Open, F.Id("n"), Comma, Sp, F.Id("y"), Close, Close, Sp,
            Land, Sp, Op("time"), Open, Op("step"), Underscore, Grp(F.Id("Q")), Comma, Sp, F.Id("x"), Close, Eq,
            Op("time"), Open, Op("step"), Underscore, Grp(F.Id("Q")), Comma, Sp, F.Id("y"), Close));
}
