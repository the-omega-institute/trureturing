using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.SinglePrimeQuaternion;

internal sealed class QuadraticTimesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Computability/SinglePrimeQuaternion/QuadraticTimes.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At every odd prime two rules, one of norm one and one that lowers the height, can run for a number "
        + "of steps that is quadratic in the height of the start.",
        H("Quadratic running times at odd primes"),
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
                    + "odd integers.")),
            Paragraph(
                Text("A program is a finite list of quaternions. One step multiplies the current state on "
                    + "the right by the first entry of the list for which the product lies in "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(", and the machine halts when no entry does. A program over a prime "),
                M(F.Id("p")),
                Text(" uses quaternions whose coefficients have only powers of "),
                M(F.Id("p")),
                Text(" in their denominators, up to the halves allowed in "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(", and whose norms are powers of "),
                M(F.Id("p")),
                Text(". The height "),
                M(Op("h"), Underscore, Grp(F.Id("p")), Open, F.Id("x"), Close),
                Text(" is the exponent of "),
                M(F.Id("p")),
                Text(" in "),
                M(Op("N"), Open, F.Id("x"), Close),
                Text(".")),
            Paragraph(
                Text("If every rule lowers the height, then a machine halts after at most as many steps as "
                    + "the height of its start. The programs on this page also use a rule of norm one, which "
                    + "leaves the height unchanged. From the starts considered here they halt, but no "
                    + "linear function of the height bounds the number of steps.")),
            Paragraph(
                Text("As in "),
                Ref("D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.SplitDatum"),
                Text(", the condition "),
                M(Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, Pi, Comma, Sp, Nu, Close),
                Text(" says that "),
                M(Pi),
                Text(" is an element of "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(" of norm "),
                M(F.Id("p"), Caret, Grp(F.Id("r"))),
                Text(" with "),
                M(F.Id("r"), Sp, Gt, Sp, D(0)),
                Text(" whose reduced trace is prime to "),
                M(F.Id("p")),
                Text(", and that the unit "),
                M(Nu),
                Text(" satisfies "),
                M(Pi, Nu, Eq, Nu, Overline, Grp(Pi)),
                Text(".")),
            Theorem("haltingTime_quadratic", "An exact quadratic running time", HaltingTimeQuadraticFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Read the state "),
                    M(Varepsilon, Pi, Caret, Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w"))),
                    Text(" as a pair of counters "),
                    M(Open, F.Id("u"), Comma, Sp, F.Id("w"), Close),
                    Text(". The first rule equals "),
                    M(Pi, Caret, Grp(Minus, D(1)), Overline, Grp(Pi)),
                    Text(" and moves one unit from the first counter to the second. The second rule equals "),
                    M(Nu, Pi, Caret, Grp(Minus, D(1))),
                    Text("; it applies only when the first counter is empty, and it exchanges the counters "
                        + "and removes one unit.")),
                Paragraph(
                    Text("Let "),
                    M(F.Id("n"), Eq, F.Id("u"), Plus, F.Id("w")),
                    Text(". After "),
                    M(F.Id("u")),
                    Text(" steps the counters are "),
                    M(Open, D(0), Comma, Sp, F.Id("n"), Close),
                    Text(". One exchange gives "),
                    M(Open, F.Id("n"), Minus, D(1), Comma, Sp, D(0), Close),
                    Text(", and then "),
                    M(F.Id("n"), Minus, D(1)),
                    Text(" transfers give "),
                    M(Open, D(0), Comma, Sp, F.Id("n"), Minus, D(1), Close),
                    Text(". So a round that starts with the total "),
                    M(F.Id("m")),
                    Text(" costs "),
                    M(F.Id("m")),
                    Text(" steps, and the rounds with "),
                    M(F.Id("m"), Eq, F.Id("n"), Comma, Sp, F.Id("n"), Minus, D(1)),
                    Text(" and so on down to "),
                    M(D(1)),
                    Text(" cost "),
                    M(Frac, Grp(D(1)), Grp(D(2)), F.Id("n"), Open, F.Id("n"), Plus, D(1), Close),
                    Text(" steps together.")),
                Paragraph(
                    Text("Example. For "),
                    M(F.Id("p"), Eq, D(5)),
                    Text(" and "),
                    M(Pi, Eq, D(1), Plus, D(2), F.Id("i")),
                    Text(" the first rule is "),
                    M(Frac, Grp(D(1)), Grp(D(5)), Open, Minus, D(3), Minus, D(4), F.Id("i"), Close),
                    Text(". The second rule is "),
                    M(Frac, Grp(D(1)), Grp(D(5)), Open, F.Id("j"), Plus, D(2), F.Id("k"), Close),
                    Text(" for "),
                    M(Nu, Eq, F.Id("j")),
                    Text(" and "),
                    M(Frac, Grp(D(1)), Grp(D(5)), Open, Minus, D(2), F.Id("j"), Plus, F.Id("k"), Close),
                    Text(" for "),
                    M(Nu, Eq, F.Id("k")),
                    Text(". From "),
                    M(Open, D(1), Plus, D(2), F.Id("i"), Close, Caret, Grp(F.Id("n"))),
                    Text(" both programs halt after "),
                    M(Frac, Grp(D(1)), Grp(D(2)), F.Id("n"), Open, F.Id("n"), Plus, D(3), Close),
                    Text(" steps. This is two steps from "),
                    M(D(1), Plus, D(2), F.Id("i")),
                    Text(" and five from "),
                    M(
                        Open, D(1), Plus, D(2), F.Id("i"), Close, Caret, Grp(D(2)), Eq, Minus, D(3), Plus, D(4),
                        F.Id("i")),
                    Text("."))),
            Theorem("exists_program_without_linear_bound", "No linear bound at any odd prime", ExistsProgramWithoutLinearBoundFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The starts are the powers "),
                    M(Pi, Caret, Grp(F.Id("n"))),
                    Text(". The last line says that for no constant "),
                    M(F.Id("C")),
                    Text(" is the halting time bounded by "),
                    M(F.Id("C"), Open, D(1), Plus, Op("h"), Underscore, Grp(F.Id("p")), Open, Psi, Close, Close),
                    Text(".")),
                Paragraph(
                    Text("Over the prime two the halting time is at most the height. There a program with a "
                        + "rule of norm one never halts."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "quaternion-quadratic-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula HaltingTimeQuadraticFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Comma, Sp, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Pi,
            Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma,
            SemiSpace, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, Pi, Comma, Sp, Nu, Close, Sp,
            Rightarrow, Sp, Op("Prime"), Open, F.Id("p"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, Varepsilon, Sp, Colon, Sp, Mathcal, Grp(F.Id("H")), Caret, Grp(Times), Close,
            Open, F.Id("u"), Comma, Sp, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Op("Program"), Open, F.Id("p"), Comma, Sp, OpenBracket, Frac, Grp(Overline, Grp(Pi),
            Caret, Grp(D(2))), Grp(F.Id("p"), Caret, Grp(F.Id("r"))), Comma, Sp, Frac, Grp(Nu, Overline, Grp(Pi)),
            Grp(F.Id("p"), Caret, Grp(F.Id("r"))), CloseBracket, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("N"), Open, Frac, Grp(Overline, Grp(Pi), Caret, Grp(D(2))),
            Grp(F.Id("p"), Caret, Grp(F.Id("r"))), Close, Eq, D(1), Sp, Land, Sp, Op("N"), Open, Frac, Grp(Nu,
            Overline, Grp(Pi)), Grp(F.Id("p"), Caret, Grp(F.Id("r"))), Close, Eq, F.Id("p"), Caret, Grp(Minus,
            F.Id("r"))),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("h"), Underscore, Grp(F.Id("p")), Open, Varepsilon, Pi, Caret,
            Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w")), Close, Eq, F.Id("r"), Open, F.Id("u"), Plus,
            F.Id("w"), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("time"), Open, Op("step"), Underscore, Grp(OpenBracket, Frac,
            Grp(Overline, Grp(Pi), Caret, Grp(D(2))), Grp(F.Id("p"), Caret, Grp(F.Id("r"))), Comma, Sp, Frac, Grp(Nu,
            Overline, Grp(Pi)), Grp(F.Id("p"), Caret, Grp(F.Id("r"))), CloseBracket), Comma, Sp, Varepsilon, Pi,
            Caret, Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w")), Close, Eq, F.Id("u"), Plus, Frac,
            Grp(Open, F.Id("u"), Plus, F.Id("w"), Close, Open, F.Id("u"), Plus, F.Id("w"), Plus, D(1), Close),
            Grp(D(2))));

    private static Formula ExistsProgramWithoutLinearBoundFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("Prime"),
            Open, F.Id("p"), Close, Sp, Rightarrow, Sp, F.Id("p"), Sp, Neq, Sp, D(2), Sp, Rightarrow, Sp, Exists, Sp,
            Open, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("q"), Comma, Sp, F.Id("s"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma),
        Row(
            Quad, Sp, Open, F.Id("r"), Eq, D(1), Sp, Lor, Sp, F.Id("r"), Eq, D(2), Close, Sp, Land, Sp, Op("Program"),
            Open, F.Id("p"), Comma, Sp, OpenBracket, F.Id("q"), Comma, Sp, F.Id("s"), CloseBracket, Close, Sp, Land,
            Sp, Op("N"), Open, F.Id("q"), Close, Eq, D(1), Sp, Land, Sp, Op("N"), Open, F.Id("s"), Close, Eq,
            F.Id("p"), Caret, Grp(Minus, F.Id("r"))),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Exists, Sp, Psi, Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Comma, SemiSpace, Psi, Sp,
            Neq, Sp, D(0), Sp, Land, Sp, Op("h"), Underscore, Grp(F.Id("p")), Open, Psi, Close, Eq, F.Id("rn"), Sp,
            Land, Sp, Op("time"), Open, Op("step"), Underscore, Grp(OpenBracket, F.Id("q"), Comma, Sp, F.Id("s"),
            CloseBracket), Comma, Sp, Psi, Close, Eq, Frac, Grp(F.Id("n"), Open, F.Id("n"), Plus, D(3), Close),
            Grp(D(2)), Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("C"), Sp, Colon, Sp, Mathbb, Grp(F.Id("R")), Close, Comma,
            SemiSpace, Exists, Sp, Psi, Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Comma, SemiSpace, Psi, Sp, Neq, Sp,
            D(0), Sp, Land, Sp, Exists, Sp, Open, F.Id("T"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Op("time"), Open, Op("step"), Underscore, Grp(OpenBracket, F.Id("q"), Comma, Sp, F.Id("s"),
            CloseBracket), Comma, Sp, Psi, Close, Eq, F.Id("T"), Sp, Land, Sp, F.Id("C"), Open, D(1), Plus, Op("h"),
            Underscore, Grp(F.Id("p")), Open, Psi, Close, Close, Sp, Lt, Sp, F.Id("T")));
}
