using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.SinglePrimeQuaternion;

internal sealed class CounterReductionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Computability/SinglePrimeQuaternion/CounterReduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At an odd prime the powers of one quaternion and of its conjugate act as two counters, and a unit "
        + "that exchanges the two exchanges the counters.",
        H("Two counters inside the quaternion machine"),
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
                Text("At an odd prime "),
                M(F.Id("p")),
                Text(" there is an element "),
                M(Pi),
                Text(" of "),
                M(Mathcal, Grp(F.Id("H"))),
                Text(" whose norm is a power "),
                M(F.Id("p"), Caret, Grp(F.Id("r"))),
                Text(" and for which no power of "),
                M(Pi),
                Text(" or of "),
                M(Overline, Grp(Pi)),
                Text(" is divisible by "),
                M(F.Id("p")),
                Text(". The state "),
                M(Pi, Caret, Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w"))),
                Text(" then stores two numbers "),
                M(F.Id("u")),
                Text(" and "),
                M(F.Id("w")),
                Text(" that cannot be traded for each other.")),
            Definition("SplitDatum", "A split element with an exchanging unit", SplitDatumFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The reduced trace "),
                    M(D(2), Op("Re"), Open, Pi, Close),
                    Text(" is not a multiple of "),
                    M(F.Id("p")),
                    Text(". The unit "),
                    M(Nu),
                    Text(" carries "),
                    M(Pi),
                    Text(" to its conjugate."))),
            Theorem("splitDatum_of_coords", "Split elements from three squares", SplitDatumOfCoordsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The unit "),
                    M(F.Id("k")),
                    Text(" anticommutes with "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(", so it exchanges "),
                    M(
                        F.Id("a"), Underscore, Grp(D(0)), Plus, F.Id("a"), Underscore, Grp(D(1)), F.Id("i"), Plus,
                        F.Id("a"), Underscore, Grp(D(2)), F.Id("j")),
                    Text(" and its conjugate. If "),
                    M(F.Id("a"), Underscore, Grp(D(1))),
                    Text(" or "),
                    M(F.Id("a"), Underscore, Grp(D(2))),
                    Text(" is zero, then "),
                    M(F.Id("i")),
                    Text(" or "),
                    M(F.Id("j")),
                    Text(" does the same.")),
                Paragraph(
                    Text("For "),
                    M(F.Id("p"), Eq, D(5)),
                    Text(" one may take "),
                    M(Pi, Eq, D(1), Plus, D(2), F.Id("i")),
                    Text(" with "),
                    M(Nu, Eq, F.Id("k")),
                    Text(" or with "),
                    M(Nu, Eq, F.Id("j")),
                    Text("."))),
            Theorem("exists_splitDatum", "Split elements exist at every odd prime", ExistsSplitDatumFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("If "),
                    M(F.Id("p")),
                    Text(" is a sum of two squares, "),
                    M(F.Id("r"), Eq, D(1)),
                    Text(" works. Otherwise write "),
                    M(F.Id("p")),
                    Text(" as a sum of four squares "),
                    M(
                        F.Id("x"), Caret, Grp(D(2)), Plus, F.Id("y"), Caret, Grp(D(2)), Plus, F.Id("z"), Caret,
                        Grp(D(2)), Plus, F.Id("t"), Caret, Grp(D(2))),
                    Text(". Then "),
                    M(F.Id("p"), Caret, Grp(D(2))),
                    Text(" is the sum of the three squares of "),
                    M(
                        F.Id("x"), Caret, Grp(D(2)), Plus, F.Id("y"), Caret, Grp(D(2)), Minus, F.Id("z"), Caret,
                        Grp(D(2)), Minus, F.Id("t"), Caret, Grp(D(2))),
                    Text(", "),
                    M(D(2), Open, F.Id("xz"), Plus, F.Id("yt"), Close),
                    Text(" and "),
                    M(D(2), Open, F.Id("yz"), Minus, F.Id("xt"), Close),
                    Text(". The first of these numbers equals "),
                    M(
                        D(2), Open, F.Id("x"), Caret, Grp(D(2)), Plus, F.Id("y"), Caret, Grp(D(2)), Close, Minus,
                        F.Id("p")),
                    Text(". It is prime to "),
                    M(F.Id("p")),
                    Text(", because "),
                    M(F.Id("x"), Caret, Grp(D(2)), Plus, F.Id("y"), Caret, Grp(D(2))),
                    Text(" lies strictly between zero and "),
                    M(F.Id("p")),
                    Text(" when "),
                    M(F.Id("p")),
                    Text(" is not a sum of two squares. For example "),
                    M(
                        D(7), Caret, Grp(D(2)), Eq, D(3), Caret, Grp(D(2)), Plus, D(6), Caret, Grp(D(2)), Plus, D(2),
                        Caret, Grp(D(2))),
                    Text(", although "),
                    M(D(7)),
                    Text(" itself is not a sum of three squares."))),
            Theorem("splitDatum_mem_hurwitz_iff", "Integral products of powers", SplitDatumMemHurwitzIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Since "),
                    M(Pi, Overline, Grp(Pi), Eq, F.Id("p"), Caret, Grp(F.Id("r"))),
                    Text(", a negative exponent of "),
                    M(Pi),
                    Text(" can be replaced by division by a power of "),
                    M(F.Id("p")),
                    Text(" and a positive exponent of "),
                    M(Overline, Grp(Pi)),
                    Text(". The theorem says that such a division never succeeds. Modulo "),
                    M(F.Id("p")),
                    Text(" one has "),
                    M(Pi, Caret, Grp(D(2)), Eq, F.Id("t"), Pi),
                    Text(", where "),
                    M(F.Id("t")),
                    Text(" is the reduced trace, so no power of "),
                    M(Pi),
                    Text(" is divisible by "),
                    M(F.Id("p")),
                    Text(".")),
                Paragraph(
                    Text("The norm does not see this: "),
                    M(Pi, Caret, Grp(Minus, D(1)), Overline, Grp(Pi)),
                    Text(" has norm one and is not integral. Here odd primes differ from the prime two."))),
            Definition("counterMove", "A rule on two counters", CounterMoveFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The flag says whether the counters are exchanged before the two integers are added."))),
            Definition("counterStep", "One step on two counters", CounterStepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The inequality "),
                    M(D(0), Sp, Leq, Sp, Open, F.Id("u"), Comma, Sp, F.Id("w"), Close),
                    Text(" means that both numbers are nonnegative, and the plus sign joins lists. The first "
                        + "rule that keeps both counters nonnegative is applied."))),
            Definition("ruleOf", "The quaternion of a counter rule", RuleOfFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Multiplying by "),
                    M(Nu),
                    Text(" exchanges the two counters, because "),
                    M(
                        Pi, Caret, Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w")), Nu, Eq, Nu, Pi, Caret,
                        Grp(F.Id("w")), Overline, Grp(Pi), Caret, Grp(F.Id("u"))),
                    Text("."))),
            Theorem("haltingTime_eq_counter", "The two machines run in step", HaltingTimeEqCounterFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Mathcal, Grp(F.Id("H")), Caret, Grp(Times)),
                    Text(" is the group of units of "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text(", and "),
                    M(Op("rule"), Underscore, Grp(Pi, Comma, Nu), Open, F.Id("L"), Close),
                    Text(" is the list of the quaternions of the rules in "),
                    M(F.Id("L")),
                    Text(". The quaternion machine started at "),
                    M(Varepsilon, Pi, Caret, Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w"))),
                    Text(" makes exactly as many steps as the counter machine started at "),
                    M(Open, F.Id("u"), Comma, Sp, F.Id("w"), Close),
                    Text(".")),
                Paragraph(
                    Text("A state is a unit times "),
                    M(Pi, Caret, Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w"))),
                    Text(". Multiplication by the quaternion of a rule gives a unit times the product of "
                        + "powers for the new pair, and by the previous theorem the product lies in "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text(" exactly when both new counters are nonnegative. So the two machines always choose "
                        + "the same rule."))))));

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
        "quaternion-counters-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula SplitDatumFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Comma, Sp, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Pi,
            Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma,
            SemiSpace, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, Pi, Comma, Sp, Nu, Close, Sp,
            Leftrightarrow),
        Row(
            Quad, Sp, D(0), Sp, Lt, Sp, F.Id("r"), Sp, Land, Sp, Pi, Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp,
            Land, Sp, Op("N"), Open, Pi, Close, Eq, F.Id("p"), Caret, Grp(F.Id("r")), Sp, Land, Sp, Open, Forall, Sp,
            Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, D(2), Op("Re"), Open, Pi,
            Close, Sp, Neq, Sp, F.Id("pn"), Close),
        Row(
            Quad, Sp, Land, Sp, Nu, Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp, Land, Sp, Op("N"), Open, Nu, Close,
            Eq, D(1), Sp, Land, Sp, Pi, Nu, Eq, Nu, Overline, Grp(Pi)));

    private static Formula SplitDatumOfCoordsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Comma, Sp, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Op("Prime"), Open, F.Id("p"), Close, Sp, Rightarrow, Sp, F.Id("p"), Sp, Neq, Sp, D(2), Sp,
            Rightarrow, Sp, D(0), Sp, Lt, Sp, F.Id("r"), Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("a"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("a"), Underscore, Grp(D(1)), Comma, Sp, F.Id("a"), Underscore, Grp(D(2)), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, F.Id("a"), Underscore, Grp(D(0)), Caret, Grp(D(2)), Plus, F.Id("a"), Underscore, Grp(D(1)),
            Caret, Grp(D(2)), Plus, F.Id("a"), Underscore, Grp(D(2)), Caret, Grp(D(2)), Eq, F.Id("p"), Caret,
            Grp(F.Id("r")), Sp, Rightarrow, Sp, Neg, Sp, Open, F.Id("p"), Sp, Mid, Sp, F.Id("a"), Underscore,
            Grp(D(0)), Close, Sp, Rightarrow, Sp, Forall, Sp, Open, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Q")), Close, Close, Comma),
        Row(
            Quad, Sp, Open, Open, Nu, Eq, F.Id("i"), Sp, Land, Sp, F.Id("a"), Underscore, Grp(D(1)), Eq, D(0), Close,
            Sp, Lor, Sp, Open, Nu, Eq, F.Id("j"), Sp, Land, Sp, F.Id("a"), Underscore, Grp(D(2)), Eq, D(0), Close, Sp,
            Lor, Sp, Nu, Eq, F.Id("k"), Close, Sp, Rightarrow, Sp, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"),
            Comma, Sp, F.Id("a"), Underscore, Grp(D(0)), Plus, F.Id("a"), Underscore, Grp(D(1)), F.Id("i"), Plus,
            F.Id("a"), Underscore, Grp(D(2)), F.Id("j"), Comma, Sp, Nu, Close));

    private static Formula ExistsSplitDatumFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("Prime"),
            Open, F.Id("p"), Close, Sp, Rightarrow, Sp, F.Id("p"), Sp, Neq, Sp, D(2), Sp, Rightarrow, Sp, Exists, Sp,
            Open, F.Id("a"), Underscore, Grp(D(0)), Comma, Sp, F.Id("a"), Underscore, Grp(D(1)), Comma, Sp, F.Id("a"),
            Underscore, Grp(D(2)), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Open, F.Id("r"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Open, F.Id("r"), Eq, D(1), Sp, Lor, Sp, F.Id("r"), Eq, D(2), Close, Sp, Land, Sp, F.Id("a"),
            Underscore, Grp(D(0)), Caret, Grp(D(2)), Plus, F.Id("a"), Underscore, Grp(D(1)), Caret, Grp(D(2)), Plus,
            F.Id("a"), Underscore, Grp(D(2)), Caret, Grp(D(2)), Eq, F.Id("p"), Caret, Grp(F.Id("r")), Sp, Land, Sp,
            Neg, Sp, Open, F.Id("p"), Sp, Mid, Sp, F.Id("a"), Underscore, Grp(D(0)), Close, Sp, Land, Sp, Neg, Sp,
            Open, F.Id("a"), Underscore, Grp(D(1)), Eq, D(0), Sp, Land, Sp, F.Id("a"), Underscore, Grp(D(2)), Eq,
            D(0), Close),
        Row(
            Quad, Sp, Land, Sp, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, F.Id("a"), Underscore,
            Grp(D(0)), Plus, F.Id("a"), Underscore, Grp(D(1)), F.Id("i"), Plus, F.Id("a"), Underscore, Grp(D(2)),
            F.Id("j"), Comma, Sp, F.Id("k"), Close));

    private static Formula SplitDatumMemHurwitzIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Comma, Sp, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Pi,
            Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma,
            SemiSpace, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, Pi, Comma, Sp, Nu, Close, Sp,
            Rightarrow, Sp, Op("Prime"), Open, F.Id("p"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("s"), Comma, Sp, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Pi, Caret, Grp(F.Id("s")), Overline, Grp(Pi), Caret, Grp(F.Id("t")), Sp, InMacro, Sp,
            Mathcal, Grp(F.Id("H")), Sp, Leftrightarrow, Sp, D(0), Sp, Leq, Sp, F.Id("s"), Sp, Land, Sp, D(0), Sp,
            Leq, Sp, F.Id("t")));

    private static Formula CounterMoveFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("u"), Comma, Sp, F.Id("w"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Colon,
            Sp, Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Op("move"), Open, Open, F.Id("u"), Comma, Sp, F.Id("w"), Close, Comma, Sp, Open, Op("false"),
            Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Close, Close, Eq, Open, F.Id("u"), Plus, F.Id("a"), Comma, Sp,
            F.Id("w"), Plus, F.Id("b"), Close),
        Row(
            Quad, Sp, Land, Sp, Op("move"), Open, Open, F.Id("u"), Comma, Sp, F.Id("w"), Close, Comma, Sp, Open,
            Op("true"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Close, Close, Eq, Open, F.Id("w"), Plus,
            F.Id("a"), Comma, Sp, F.Id("u"), Plus, F.Id("b"), Close));

    private static Formula CounterStepFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("L"), Sp, Colon, Sp, Op("List"), Open, OpenBrace, Op("true"), Comma, Sp,
            Op("false"), CloseBrace, Sp, Times, Sp, Mathbb, Grp(F.Id("Z")), Sp, Times, Sp, Mathbb, Grp(F.Id("Z")),
            Close, Close, Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, Times, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Open, Open, Forall, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("L"), Comma, SemiSpace, Neg, Sp, Open,
            D(0), Sp, Leq, Sp, Op("move"), Open, F.Id("x"), Comma, Sp, F.Id("c"), Close, Close, Close, Sp, Rightarrow,
            Sp, Op("counter"), Underscore, Grp(F.Id("L")), Open, F.Id("x"), Close, Eq, Op("none"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("List"),
            Open, OpenBrace, Op("true"), Comma, Sp, Op("false"), CloseBrace, Sp, Times, Sp, Mathbb, Grp(F.Id("Z")),
            Sp, Times, Sp, Mathbb, Grp(F.Id("Z")), Close, Close, Open, F.Id("c"), Sp, Colon, Sp, OpenBrace,
            Op("true"), Comma, Sp, Op("false"), CloseBrace, Sp, Times, Sp, Mathbb, Grp(F.Id("Z")), Sp, Times, Sp,
            Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, F.Id("L"), Eq, F.Id("A"), Plus, OpenBracket, F.Id("c"), CloseBracket, Plus, F.Id("B"),
            Sp, Land, Sp, Open, Forall, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("A"), Comma, SemiSpace, Neg, Sp, Open,
            D(0), Sp, Leq, Sp, Op("move"), Open, F.Id("x"), Comma, Sp, F.Id("r"), Close, Close, Close, Sp, Land, Sp,
            D(0), Sp, Leq, Sp, Op("move"), Open, F.Id("x"), Comma, Sp, F.Id("c"), Close),
        Row(
            Quad, Sp, Quad, Sp, Rightarrow, Sp, Op("counter"), Underscore, Grp(F.Id("L")), Open, F.Id("x"), Close, Eq,
            Op("some"), Open, Op("move"), Open, F.Id("x"), Comma, Sp, F.Id("c"), Close, Close, Close));

    private static Formula RuleOfFormula() => Rows(
        Row(
            Forall, Sp, Open, Pi, Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")),
            Close, Close, Open, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Op("rule"), Underscore, Grp(Pi, Comma, Nu), Open, Op("false"), Comma, Sp, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Eq, Pi, Caret, Grp(F.Id("a")), Overline, Grp(Pi), Caret, Grp(F.Id("b")), Sp, Land, Sp,
            Op("rule"), Underscore, Grp(Pi, Comma, Nu), Open, Op("true"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"),
            Close, Eq, Nu, Pi, Caret, Grp(F.Id("a")), Overline, Grp(Pi), Caret, Grp(F.Id("b"))));

    private static Formula HaltingTimeEqCounterFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Comma, Sp, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Pi,
            Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma,
            SemiSpace, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, Pi, Comma, Sp, Nu, Close, Sp,
            Rightarrow, Sp, Op("Prime"), Open, F.Id("p"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("L"), Sp, Colon, Sp, Op("List"), Open, OpenBrace, Op("true"), Comma, Sp,
            Op("false"), CloseBrace, Sp, Times, Sp, Mathbb, Grp(F.Id("Z")), Sp, Times, Sp, Mathbb, Grp(F.Id("Z")),
            Close, Close, Open, Varepsilon, Sp, Colon, Sp, Mathcal, Grp(F.Id("H")), Caret, Grp(Times), Close, Open,
            F.Id("u"), Comma, Sp, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Op("Program"), Open, F.Id("p"), Comma, Sp, Op("rule"), Underscore, Grp(Pi, Comma, Nu),
            Open, F.Id("L"), Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("c"), Sp, Colon, Sp, OpenBrace, Op("true"),
            Comma, Sp, Op("false"), CloseBrace, Close, Open, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("N"), Open, Op("rule"), Underscore, Grp(Pi, Comma, Nu), Open,
            F.Id("c"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Close, Close, Eq, F.Id("p"), Caret, Grp(F.Id("r"),
            Open, F.Id("a"), Plus, F.Id("b"), Close), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("h"), Underscore, Grp(F.Id("p")), Open, Varepsilon, Pi, Caret,
            Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w")), Close, Eq, F.Id("r"), Open, F.Id("u"), Plus,
            F.Id("w"), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("time"), Open, Op("step"), Underscore, Grp(Op("rule"), Underscore,
            Grp(Pi, Comma, Nu), Open, F.Id("L"), Close), Comma, Sp, Varepsilon, Pi, Caret, Grp(F.Id("u")), Overline,
            Grp(Pi), Caret, Grp(F.Id("w")), Close, Eq, Op("time"), Open, Op("counter"), Underscore, Grp(F.Id("L")),
            Comma, Sp, Open, F.Id("u"), Comma, Sp, F.Id("w"), Close, Close));
}
