using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.SinglePrimeQuaternion;

internal sealed class MachineDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Computability/SinglePrimeQuaternion/Machine.";
    private static readonly LibraryNoteRef QuaternionAlgebras =
        LibraryNoteRef.Create("D5/L/Algebra/voight2021quaternion");
    private static readonly LibraryNoteRef Conway =
        LibraryNoteRef.Create("D5/L/Computability/conway1987fractran");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A machine multiplies a Hurwitz quaternion by the first entry of a list that keeps the product "
        + "integral; its running time obeys a recursion and is preserved by every step-by-step matching of "
        + "two machines.",
        H("First-match machines on the Hurwitz order"),
        Blocks(
            Paragraph(
                Text("In the programming language FRACTRAN of John Conway a program is a list of fractions. "
                    + "A natural number is multiplied by the first fraction in the list for which the product "
                    + "is again a natural number, and this is repeated until no fraction applies. This page "
                    + "sets up the same rule for quaternions, which do not commute.")),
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
                Text(" is multiplicative.")),
            Paragraph(
                Text("The first part concerns arbitrary partial maps: a map "),
                M(F.Id("f")),
                Text(" sends a state either to a new state "),
                M(Op("some"), Open, F.Id("b"), Close),
                Text(" or to "),
                M(Op("none")),
                Text(", which means that the process stops.")),
            Definition("run", "The state after several steps", RunFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The value is the state after "),
                    M(F.Id("n")),
                    Text(" steps from "),
                    M(F.Id("a")),
                    Text(", and it is "),
                    M(Op("none")),
                    Text(" if the process has stopped before."))),
            Definition("haltingTime", "The number of steps", HaltingTimeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the exact number of steps that can be made from "),
                    M(F.Id("a")),
                    Text(". It is infinite when the process never stops."))),
            Theorem("haltingTime_eq", "The recursion for the number of steps", HaltingTimeEqFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A state without successor has time zero. Otherwise the time is one more than the "
                        + "time of the next state, also when both are infinite.")),
                Paragraph(
                    Text("Every nonempty initial piece of the run from "),
                    M(F.Id("a")),
                    Text(" is one step followed by an initial piece of the run from "),
                    M(F.Id("b")),
                    Text(", so the two suprema differ by one."))),
            Theorem("haltingTime_congr", "Matched machines run equally long", HaltingTimeCongrFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The statement "),
                    M(Op("Rel"), Underscore, Grp(F.Id("R")), Open, F.Id("u"), Comma, Sp, F.Id("v"), Close),
                    Text(" says that "),
                    M(F.Id("u")),
                    Text(" and "),
                    M(F.Id("v")),
                    Text(" are both "),
                    M(Op("none")),
                    Text(", or that "),
                    M(F.Id("u"), Eq, Op("some"), Open, F.Id("x"), Close),
                    Text(" and "),
                    M(F.Id("v"), Eq, Op("some"), Open, F.Id("y"), Close),
                    Text(" with "),
                    M(F.Id("R"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close),
                    Text(". The hypothesis is that related states either both stop or go to related states. "
                        + "Then this persists for the whole run, by induction on the number of steps, and in "
                        + "particular one process stops exactly when the other does.")),
                Paragraph(
                    Text("The two state spaces may be quite different. This is how a machine on quaternions "
                        + "is later compared with a machine on pairs of integers."))),
            Paragraph(
                Text("The second part introduces the ring in which the quaternion machine runs, and the "
                    + "machine itself.")),
            Definition("hurwitz", "The Hurwitz order", HurwitzFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("The coefficients are all integers, or they are all halves of odd integers. The set "
                        + "is a ring; for instance "),
                    M(
                        Frac, Grp(D(1)), Grp(D(2)), Open, D(1), Plus, F.Id("i"), Plus, F.Id("j"), Plus, F.Id("k"),
                        Close),
                    Text(" is a sixth root of unity."))),
            Definition("hurwitzAway", "Denominators that are powers of one prime", HurwitzAwayFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("These are the quaternions that a power of "),
                    M(F.Id("p")),
                    Text(" carries into the Hurwitz order. They also form a ring."))),
            Definition("step", "One step of the machine", StepFormula(), AssessedProvenance.FromRepo(Conway),
                Paragraph(
                    Text("The plus sign joins lists. The state is multiplied on the right by the first entry "
                        + "of the program that keeps it in the Hurwitz order."))),
            Definition("height", "The height of a quaternion", HeightFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("v"), Underscore, Grp(F.Id("p")), Open, F.Id("r"), Close),
                    Text(" is the exponent of the prime "),
                    M(F.Id("p")),
                    Text(" in the rational number "),
                    M(F.Id("r")),
                    Text(", and "),
                    M(Op("v"), Underscore, Grp(F.Id("p")), Open, D(0), Close, Eq, D(0)),
                    Text("."))),
            Definition("IsProgram", "Programs over one prime", IsProgramFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every entry has denominators and a norm that involve only the prime "),
                    M(F.Id("p")),
                    Text(". A rule of norm "),
                    M(F.Id("p"), Caret, Grp(F.Id("e"))),
                    Text(" changes the height of a nonzero state by "),
                    M(F.Id("e")),
                    Text("."))),
            Theorem("mem_hurwitz_iff", "A lattice basis of the Hurwitz order", MemHurwitzIffFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("In other words, "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text(" consists of the integer combinations of "),
                    M(
                        Frac, Grp(D(1)), Grp(D(2)), Open, D(1), Plus, F.Id("i"), Plus, F.Id("j"), Plus, F.Id("k"),
                        Close),
                    Text(", "),
                    M(F.Id("i")),
                    Text(", "),
                    M(F.Id("j")),
                    Text(" and "),
                    M(F.Id("k")),
                    Text(". An even "),
                    M(F.Id("n")),
                    Text(" gives integer coefficients and an odd "),
                    M(F.Id("n")),
                    Text(" gives halves of odd integers."))),
            Theorem("hurwitz_integral", "Conjugates, norms and traces", HurwitzIntegralFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("The order is closed under conjugation. The reduced norm of an element is a natural "
                        + "number and its reduced trace, which is twice the coefficient of "),
                    M(D(1)),
                    Text(", is an integer.")),
                Paragraph(
                    Text("In the coordinates of the previous theorem the norm is "),
                    M(
                        F.Id("n"), Caret, Grp(D(2)), Plus, F.Id("n"), Open, F.Id("a"), Plus, F.Id("b"), Plus,
                        F.Id("c"), Close, Plus, F.Id("a"), Caret, Grp(D(2)), Plus, F.Id("b"), Caret, Grp(D(2)), Plus,
                        F.Id("c"), Caret, Grp(D(2))),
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
        "quaternion-machine-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula RunFormula() => Rows(
        Row(
            Forall, Sp, Open, Alpha, Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("f"), Sp, Colon, Sp, Alpha, Sp, To,
            Sp, Op("Option"), Open, Alpha, Close, Close, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")),
            Close, Open, F.Id("a"), Sp, Colon, Sp, Alpha, Close, Comma),
        Row(
            Quad, Sp, Op("run"), Underscore, Grp(F.Id("f")), Open, D(0), Comma, Sp, F.Id("a"), Close, Eq, Op("some"),
            Open, F.Id("a"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, F.Id("f"), Open, F.Id("a"), Close, Eq, Op("none"), Sp, Rightarrow, Sp,
            Op("run"), Underscore, Grp(F.Id("f")), Open, F.Id("n"), Plus, D(1), Comma, Sp, F.Id("a"), Close, Eq,
            Op("none"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Alpha, Close, Comma, SemiSpace,
            F.Id("f"), Open, F.Id("a"), Close, Eq, Op("some"), Open, F.Id("b"), Close, Sp, Rightarrow, Sp, Op("run"),
            Underscore, Grp(F.Id("f")), Open, F.Id("n"), Plus, D(1), Comma, Sp, F.Id("a"), Close, Eq, Op("run"),
            Underscore, Grp(F.Id("f")), Open, F.Id("n"), Comma, Sp, F.Id("b"), Close, Close));

    private static Formula HaltingTimeFormula() => Rows(
        Row(
            Forall, Sp, Open, Alpha, Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("f"), Sp, Colon, Sp, Alpha, Sp, To,
            Sp, Op("Option"), Open, Alpha, Close, Close, Open, F.Id("a"), Sp, Colon, Sp, Alpha, Close, Comma),
        Row(
            Quad, Sp, Op("time"), Open, F.Id("f"), Comma, Sp, F.Id("a"), Close, Eq, Op("sup"), OpenBrace, F.Id("n"),
            Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Sp, Mid, Sp, Op("run"), Underscore, Grp(F.Id("f")), Open,
            F.Id("n"), Comma, Sp, F.Id("a"), Close, Sp, Neq, Sp, Op("none"), CloseBrace, Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Sp, Cup, Sp, OpenBrace, Infty, CloseBrace));

    private static Formula HaltingTimeEqFormula() => Rows(
        Row(
            Forall, Sp, Open, Alpha, Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("f"), Sp, Colon, Sp, Alpha, Sp, To,
            Sp, Op("Option"), Open, Alpha, Close, Close, Open, F.Id("a"), Sp, Colon, Sp, Alpha, Close, Comma),
        Row(
            Quad, Sp, Open, F.Id("f"), Open, F.Id("a"), Close, Eq, Op("none"), Sp, Rightarrow, Sp, Op("time"), Open,
            F.Id("f"), Comma, Sp, F.Id("a"), Close, Eq, D(0), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Alpha, Close, Comma, SemiSpace,
            F.Id("f"), Open, F.Id("a"), Close, Eq, Op("some"), Open, F.Id("b"), Close, Sp, Rightarrow, Sp, Op("time"),
            Open, F.Id("f"), Comma, Sp, F.Id("a"), Close, Eq, Op("time"), Open, F.Id("f"), Comma, Sp, F.Id("b"),
            Close, Plus, D(1), Close));

    private static Formula HaltingTimeCongrFormula() => Rows(
        Row(
            Forall, Sp, Open, Alpha, Comma, Sp, Beta, Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("f"), Sp, Colon,
            Sp, Alpha, Sp, To, Sp, Op("Option"), Open, Alpha, Close, Close, Open, F.Id("g"), Sp, Colon, Sp, Beta, Sp,
            To, Sp, Op("Option"), Open, Beta, Close, Close, Open, F.Id("R"), Sp, Colon, Sp, Alpha, Sp, To, Sp, Beta,
            Sp, To, Sp, Op("Prop"), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("a"), Sp, Colon, Sp, Alpha, Close, Open, F.Id("b"), Sp, Colon, Sp,
            Beta, Close, Comma, SemiSpace, F.Id("R"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Rightarrow,
            Sp, Op("Rel"), Underscore, Grp(F.Id("R")), Open, F.Id("f"), Open, F.Id("a"), Close, Comma, Sp, F.Id("g"),
            Open, F.Id("b"), Close, Close, Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("a"), Sp, Colon, Sp, Alpha, Close, Open, F.Id("b"), Sp, Colon, Sp, Beta,
            Close, Comma, SemiSpace, F.Id("R"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Open, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Op("Rel"), Underscore, Grp(F.Id("R")), Open, Op("run"), Underscore, Grp(F.Id("f")),
            Open, F.Id("n"), Comma, Sp, F.Id("a"), Close, Comma, Sp, Op("run"), Underscore, Grp(F.Id("g")), Open,
            F.Id("n"), Comma, Sp, F.Id("b"), Close, Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("time"), Open, F.Id("f"), Comma, Sp, F.Id("a"), Close, Eq, Op("time"),
            Open, F.Id("g"), Comma, Sp, F.Id("b"), Close));

    private static Formula HurwitzFormula() => Rows(
        Row(
            Mathcal, Grp(F.Id("H")), Eq, OpenBrace, F.Id("a"), Plus, F.Id("bi"), Plus, F.Id("cj"), Plus, F.Id("dk"),
            Sp, Mid, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("Z")), CloseBrace),
        Row(
            Quad, Sp, Cup, Sp, OpenBrace, Open, F.Id("a"), Plus, Frac, Grp(D(1)), Grp(D(2)), Close, Plus, Open,
            F.Id("b"), Plus, Frac, Grp(D(1)), Grp(D(2)), Close, F.Id("i"), Plus, Open, F.Id("c"), Plus, Frac,
            Grp(D(1)), Grp(D(2)), Close, F.Id("j"), Plus, Open, F.Id("d"), Plus, Frac, Grp(D(1)), Grp(D(2)), Close,
            F.Id("k"), Sp, Mid, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp,
            InMacro, Sp, Mathbb, Grp(F.Id("Z")), CloseBrace));

    private static Formula HurwitzAwayFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Mathcal,
            Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket, Eq, OpenBrace, F.Id("x"), Sp, InMacro,
            Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Sp, Mid, Sp, Exists, Sp, Open, F.Id("s"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("p"), Caret, Grp(F.Id("s")),
            F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), CloseBrace));

    private static Formula StepFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("Q"), Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Close, Open, Psi, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Comma),
        Row(
            Quad, Sp, Open, Open, Forall, Sp, F.Id("q"), Sp, InMacro, Sp, F.Id("Q"), Comma, SemiSpace, Neg, Sp, Open,
            Psi, Sp, F.Id("q"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Close, Close, Sp, Rightarrow, Sp,
            Op("step"), Underscore, Grp(F.Id("Q")), Open, Psi, Close, Eq, Op("none"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("List"),
            Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Close, Open, F.Id("q"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace,
            F.Id("Q"), Eq, F.Id("A"), Plus, OpenBracket, F.Id("q"), CloseBracket, Plus, F.Id("B"), Sp, Land, Sp, Open,
            Forall, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("A"), Comma, SemiSpace, Neg, Sp, Open, Psi, Sp, F.Id("r"),
            Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Close, Close, Sp, Land, Sp, Psi, Sp, F.Id("q"), Sp, InMacro, Sp,
            Mathcal, Grp(F.Id("H"))),
        Row(
            Quad, Sp, Quad, Sp, Rightarrow, Sp, Op("step"), Underscore, Grp(F.Id("Q")), Open, Psi, Close, Eq,
            Op("some"), Open, Psi, Sp, F.Id("q"), Close, Close));

    private static Formula HeightFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, Op("h"), Underscore,
            Grp(F.Id("p")), Open, F.Id("x"), Close, Eq, Op("v"), Underscore, Grp(F.Id("p")), Open, Op("N"), Open,
            F.Id("x"), Close, Close));

    private static Formula IsProgramFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("Q"), Sp, Colon, Sp,
            Op("List"), Open, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Close, Comma,
            SemiSpace, Op("Program"), Open, F.Id("p"), Comma, Sp, F.Id("Q"), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Forall, Sp, F.Id("q"), Sp, InMacro, Sp, F.Id("Q"), Comma, SemiSpace, F.Id("q"), Sp, InMacro, Sp,
            Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, F.Id("p"), CloseBracket, Sp, Land, Sp, Exists, Sp,
            Open, F.Id("e"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("N"), Open, F.Id("q"),
            Close, Eq, F.Id("p"), Caret, Grp(F.Id("e"))));

    private static Formula MemHurwitzIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close,
            Close, Comma, SemiSpace, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp, Leftrightarrow),
        Row(
            Quad, Sp, Exists, Sp, Open, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("x"), Eq, Frac, Grp(F.Id("n")),
            Grp(D(2)), Plus, Open, Frac, Grp(F.Id("n")), Grp(D(2)), Plus, F.Id("a"), Close, F.Id("i"), Plus, Open,
            Frac, Grp(F.Id("n")), Grp(D(2)), Plus, F.Id("b"), Close, F.Id("j"), Plus, Open, Frac, Grp(F.Id("n")),
            Grp(D(2)), Plus, F.Id("c"), Close, F.Id("k")));

    private static Formula HurwitzIntegralFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close,
            Close, Comma, SemiSpace, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp, Rightarrow),
        Row(
            Quad, Sp, Overline, Grp(F.Id("x")), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp, Land, Sp, Open, Exists,
            Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("N"), Open,
            F.Id("x"), Close, Eq, F.Id("n"), Close, Sp, Land, Sp, Exists, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma, SemiSpace, D(2), Op("Re"), Open, F.Id("x"), Close, Eq, F.Id("t")));
}
