using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.SinglePrimeQuaternion;

internal sealed class CollatzProgramsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Computability/SinglePrimeQuaternion/CollatzPrograms.";
    private static readonly LibraryNoteRef Conway =
        LibraryNoteRef.Create("D5/L/Computability/conway1987fractran");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Short quaternion programs at an odd prime carry out Collatz-type maps with a common slope, and two "
        + "rules reach halting times that grow faster than any prescribed power of the height.",
        H("Quaternion programs that run Collatz maps"),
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
                Text("A Collatz map writes "),
                M(F.Id("X"), Eq, F.Id("dm"), Plus, F.Id("c")),
                Text(" with a remainder "),
                M(F.Id("c"), Sp, Lt, Sp, F.Id("d")),
                Text(" and sends "),
                M(F.Id("X")),
                Text(" to a multiple of "),
                M(F.Id("m")),
                Text(" plus a number that depends on "),
                M(F.Id("c")),
                Text(". The classical one has "),
                M(F.Id("d"), Eq, D(2)),
                Text(" and sends "),
                M(D(2), F.Id("m")),
                Text(" to "),
                M(F.Id("m")),
                Text(" and "),
                M(D(2), F.Id("m"), Plus, D(1)),
                Text(" to "),
                M(D(3), F.Id("m"), Plus, D(2)),
                Text(". This page builds quaternion programs at every odd prime that carry out such maps, "
                    + "provided that the multiplier of "),
                M(F.Id("m")),
                Text(" is the same number "),
                M(F.Id("A")),
                Text(" for every remainder, and that stop at prescribed remainders.")),
            Paragraph(
                Text("Counting with exponents and first-match multiplication is the idea of John Conway's "
                    + "language FRACTRAN. There every counter is the exponent of its own prime. Here two "
                    + "counters are stored at one prime, as the exponents of a quaternion and of its "
                    + "conjugate.")),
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
                Text(". A state "),
                M(Varepsilon, Pi, Caret, Grp(F.Id("u")), Overline, Grp(Pi), Caret, Grp(F.Id("w"))),
                Text(" with a unit "),
                M(Varepsilon),
                Text(" is a pair of counters "),
                M(Open, F.Id("u"), Comma, Sp, F.Id("w"), Close),
                Text(".")),
            Definition("collatzMap", "Collatz maps with a common slope", CollatzMapFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The slope "),
                    M(F.Id("A"), Slash, F.Id("d")),
                    Text(" is the same for all remainders. The choice "),
                    M(F.Id("d"), Eq, D(2)),
                    Text(", "),
                    M(F.Id("A"), Eq, D(3)),
                    Text(", "),
                    M(F.Id("b"), Open, D(0), Close, Eq, D(0)),
                    Text(", "),
                    M(F.Id("b"), Open, D(1), Close, Eq, D(2)),
                    Text(" sends "),
                    M(D(2), F.Id("m")),
                    Text(" to "),
                    M(D(3), F.Id("m")),
                    Text(" and "),
                    M(D(2), F.Id("m"), Plus, D(1)),
                    Text(" to "),
                    M(D(3), F.Id("m"), Plus, D(2)),
                    Text("."))),
            Definition("collatzProgram", "The program of a Collatz map", CollatzProgramFormula(), AssessedProvenance.FromRepo(Conway),
                Paragraph(
                    Text("The plus sign joins two lists. The second list is written in the order "),
                    M(F.Id("t"), Eq, D(0)),
                    Text(", "),
                    M(F.Id("t"), Eq, D(1)),
                    Text(" and so on; it contains the rules "),
                    M(
                        Nu, Pi, Caret, Grp(F.Id("b"), Open, F.Id("m"), Close), Overline, Grp(Pi), Caret, Grp(Minus,
                        F.Id("m"))),
                    Text(" from "),
                    M(F.Id("m"), Eq, F.Id("d"), Minus, D(1)),
                    Text(" down to "),
                    M(F.Id("m"), Eq, Rho),
                    Text(", and it is empty when "),
                    M(Rho, Sp, Geq, Sp, F.Id("d")),
                    Text(".")),
                Paragraph(
                    Text("The first rule lowers the first counter by "),
                    M(F.Id("d")),
                    Text(" and raises the second by "),
                    M(F.Id("A")),
                    Text(". When fewer than "),
                    M(F.Id("d")),
                    Text(" units remain in the first counter, the rule for the remainder "),
                    M(F.Id("m")),
                    Text(" exchanges the counters, clears the remainder and adds "),
                    M(F.Id("b"), Open, F.Id("m"), Close),
                    Text(". Remainders below "),
                    M(Rho),
                    Text(" have no rule, and the machine stops there."))),
            Theorem("haltingTime_collatz", "The exact running time", HaltingTimeCollatzFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The upper index "),
                    M(F.Id("n")),
                    Text(" on the map means "),
                    M(F.Id("n")),
                    Text(" applications. The machine halts exactly when the orbit of "),
                    M(F.Id("X")),
                    Text(" reaches a remainder below "),
                    M(Rho),
                    Text(". If this happens first at the term with index "),
                    M(F.Id("n")),
                    Text(", the last line gives the number of steps.")),
                Paragraph(
                    Text("Start with the counters "),
                    M(Open, F.Id("X"), Comma, Sp, D(0), Close),
                    Text(" and write "),
                    M(F.Id("X"), Eq, F.Id("dm"), Plus, F.Id("c")),
                    Text(" with "),
                    M(F.Id("c"), Sp, Lt, Sp, F.Id("d")),
                    Text(". The first rule applies "),
                    M(F.Id("m")),
                    Text(" times and leaves "),
                    M(Open, F.Id("c"), Comma, Sp, F.Id("Am"), Close),
                    Text(". If "),
                    M(F.Id("c")),
                    Text(" is at least "),
                    M(Rho),
                    Text(", one exchange gives "),
                    M(Open, F.Id("Am"), Plus, F.Id("b"), Open, F.Id("c"), Close, Comma, Sp, D(0), Close),
                    Text(", which is the next term of the orbit. If "),
                    M(F.Id("c")),
                    Text(" is below "),
                    M(Rho),
                    Text(", no rule applies. Adding the steps of all rounds gives the sum.")),
                Paragraph(
                    Text("Questions about orbits of these maps thus become questions about the halting of "
                        + "quaternion programs over any odd prime. For the map that sends "),
                    M(D(2), F.Id("m")),
                    Text(" to "),
                    M(D(3), F.Id("m")),
                    Text(" and "),
                    M(D(2), F.Id("m"), Plus, D(1)),
                    Text(" to "),
                    M(D(3), F.Id("m"), Plus, D(2)),
                    Text(" and for "),
                    M(Rho, Eq, D(0)),
                    Text(" the machine never halts, because every remainder has a rule."))),
            Theorem("haltingTime_power", "Two rules with a running time of high degree", HaltingTimePowerFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the program of the map that sends "),
                    M(D(2), F.Id("m")),
                    Text(" to "),
                    M(F.Id("Am")),
                    Text(" and "),
                    M(D(2), F.Id("m"), Plus, D(1)),
                    Text(" to "),
                    M(F.Id("Am"), Plus, F.Id("A"), Minus, D(1)),
                    Text(", with a stop at even numbers. The number "),
                    M(D(2), Caret, Grp(F.Id("n")), Minus, D(1)),
                    Text(" is odd, and after "),
                    M(F.Id("j")),
                    Text(" applications of the map it has become "),
                    M(F.Id("A"), Caret, Grp(F.Id("j")), D(2), Caret, Grp(F.Id("n"), Minus, F.Id("j")), Minus, D(1)),
                    Text(", which is odd until "),
                    M(F.Id("j"), Eq, F.Id("n")),
                    Text(". So the machine halts only after "),
                    M(F.Id("n")),
                    Text(" rounds.")),
                Paragraph(
                    Text("The last line compares the number of steps with the height of the start. The "
                        + "exponent "),
                    M(Log, Underscore, Grp(D(2)), Open, F.Id("A"), Close),
                    Text(" can be made as large as one likes. For "),
                    M(F.Id("A"), Eq, D(3)),
                    Text(" and "),
                    M(F.Id("p"), Eq, D(5)),
                    Text(" the program is "),
                    M(
                        OpenBracket, Pi, Caret, Grp(Minus, D(2)), Overline, Grp(Pi), Caret, Grp(D(3)), Comma, Sp, Nu,
                        Pi, Caret, Grp(D(2)), Overline, Grp(Pi), Caret, Grp(Minus, D(1)), CloseBracket),
                    Text(" with "),
                    M(Pi, Eq, D(1), Plus, D(2), F.Id("i")),
                    Text("; from "),
                    M(Pi, Caret, Grp(D(3))),
                    Text(" it halts after nine steps."))),
            Theorem("exists_program_exceeding_degree", "No common degree at any odd prime", ExistsProgramExceedingDegreeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For every exponent there is a program of two rules whose finite halting times are "
                        + "not bounded by a constant times that power of the height. The program depends on "
                        + "the exponent. Whether the halting times of one fixed program can outgrow every "
                        + "polynomial in the height is not settled here.")),
                Paragraph(
                    Text("Both rules raise the height. Over the prime two such a program never halts."))))));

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
        "quaternion-collatz-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula CollatzMapFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Comma, Sp, F.Id("A"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
            F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open,
            F.Id("X"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("g"), Underscore,
            Grp(F.Id("d"), Comma, F.Id("A"), Comma, F.Id("b")), Open, F.Id("X"), Close, Eq, F.Id("A"), Lfloor, Sp,
            Frac, Grp(F.Id("X")), Grp(F.Id("d")), Sp, Rfloor, Plus, F.Id("b"), Open, F.Id("X"), Sp, Op("mod"), Sp,
            F.Id("d"), Close));

    private static Formula CollatzProgramFormula() => Rows(
        Row(
            Forall, Sp, Open, Pi, Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")),
            Close, Close, Open, F.Id("d"), Comma, Sp, F.Id("A"), Comma, Sp, Rho, Sp, Colon, Sp, Mathbb,
            Grp(F.Id("N")), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, Mathbb,
            Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Op("collatz"), Open, Pi, Comma, Sp, Nu, Comma, Sp, F.Id("d"), Comma, Sp, F.Id("A"), Comma, Sp,
            Rho, Comma, Sp, F.Id("b"), Close, Eq, OpenBracket, Pi, Caret, Grp(Minus, F.Id("d")), Overline, Grp(Pi),
            Caret, Grp(F.Id("A")), CloseBracket, Plus, OpenBracket, Nu, Pi, Caret, Grp(F.Id("b"), Open, F.Id("d"),
            Minus, D(1), Minus, F.Id("t"), Close), Overline, Grp(Pi), Caret, Grp(Minus, Open, F.Id("d"), Minus, D(1),
            Minus, F.Id("t"), Close), Sp, Mid, Sp, F.Id("t"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma,
            SemiSpace, F.Id("t"), Sp, Lt, Sp, F.Id("d"), Minus, Rho, CloseBracket));

    private static Formula HaltingTimeCollatzFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Comma, Sp, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Pi,
            Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma,
            SemiSpace, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, Pi, Comma, Sp, Nu, Close, Sp,
            Rightarrow, Sp, Op("Prime"), Open, F.Id("p"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace,
            D(0), Sp, Lt, Sp, F.Id("d"), Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("A"), Comma, Sp, Rho, Sp, Colon,
            Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp,
            Mathbb, Grp(F.Id("N")), Close, Open, Varepsilon, Sp, Colon, Sp, Mathcal, Grp(F.Id("H")), Caret,
            Grp(Times), Close, Open, F.Id("X"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Op("Program"), Open, F.Id("p"), Comma, Sp, Op("collatz"), Open, Pi, Comma, Sp, Nu,
            Comma, Sp, F.Id("d"), Comma, Sp, F.Id("A"), Comma, Sp, Rho, Comma, Sp, F.Id("b"), Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("N"), Open, Pi, Caret, Grp(Minus, F.Id("d")), Overline, Grp(Pi), Caret,
            Grp(F.Id("A")), Close, Eq, F.Id("p"), Caret, Grp(F.Id("r"), Open, F.Id("A"), Minus, F.Id("d"), Close), Sp,
            Land, Sp, Open, Forall, Sp, Open, F.Id("m"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Op("N"), Open, Nu, Pi, Caret, Grp(F.Id("b"), Open, F.Id("m"), Close), Overline, Grp(Pi), Caret,
            Grp(Minus, F.Id("m")), Close, Eq, F.Id("p"), Caret, Grp(F.Id("r"), Open, F.Id("b"), Open, F.Id("m"),
            Close, Minus, F.Id("m"), Close), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Op("time"), Open, Op("step"), Underscore, Grp(Op("collatz"), Open, Pi,
            Comma, Sp, Nu, Comma, Sp, F.Id("d"), Comma, Sp, F.Id("A"), Comma, Sp, Rho, Comma, Sp, F.Id("b"), Close),
            Comma, Sp, Varepsilon, Pi, Caret, Grp(F.Id("X")), Close, Sp, Neq, Sp, Infty, Sp, Leftrightarrow, Sp,
            Exists, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("g"),
            Underscore, Grp(F.Id("d"), Comma, F.Id("A"), Comma, F.Id("b")), Caret, Grp(F.Id("n")), Open, F.Id("X"),
            Close, Sp, Op("mod"), Sp, F.Id("d"), Sp, Lt, Sp, Rho, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Open, Forall, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, F.Id("t"), Sp, Lt, Sp, F.Id("n"), Sp, Rightarrow, Sp, Rho, Sp, Leq, Sp, Op("g"), Underscore,
            Grp(F.Id("d"), Comma, F.Id("A"), Comma, F.Id("b")), Caret, Grp(F.Id("t")), Open, F.Id("X"), Close, Sp,
            Op("mod"), Sp, F.Id("d"), Close, Sp, Rightarrow, Sp, Op("g"), Underscore, Grp(F.Id("d"), Comma, F.Id("A"),
            Comma, F.Id("b")), Caret, Grp(F.Id("n")), Open, F.Id("X"), Close, Sp, Op("mod"), Sp, F.Id("d"), Sp, Lt,
            Sp, Rho, Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Quad, Sp, Op("time"), Open, Op("step"), Underscore, Grp(Op("collatz"), Open, Pi,
            Comma, Sp, Nu, Comma, Sp, F.Id("d"), Comma, Sp, F.Id("A"), Comma, Sp, Rho, Comma, Sp, F.Id("b"), Close),
            Comma, Sp, Varepsilon, Pi, Caret, Grp(F.Id("X")), Close, Eq, Sum, Underscore, Grp(F.Id("t"), Eq, D(0)),
            Caret, Grp(F.Id("n"), Minus, D(1)), Open, Lfloor, Sp, Frac, Grp(Op("g"), Underscore, Grp(F.Id("d"), Comma,
            F.Id("A"), Comma, F.Id("b")), Caret, Grp(F.Id("t")), Open, F.Id("X"), Close), Grp(F.Id("d")), Sp, Rfloor,
            Plus, D(1), Close, Plus, Lfloor, Sp, Frac, Grp(Op("g"), Underscore, Grp(F.Id("d"), Comma, F.Id("A"),
            Comma, F.Id("b")), Caret, Grp(F.Id("n")), Open, F.Id("X"), Close), Grp(F.Id("d")), Sp, Rfloor));

    private static Formula HaltingTimePowerFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Comma, Sp, F.Id("r"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Pi,
            Comma, Sp, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Close, Comma,
            SemiSpace, Op("Split"), Open, F.Id("p"), Comma, Sp, F.Id("r"), Comma, Sp, Pi, Comma, Sp, Nu, Close, Sp,
            Rightarrow, Sp, Op("Prime"), Open, F.Id("p"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("A"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace,
            Op("Odd"), Open, F.Id("A"), Close, Sp, Rightarrow, Sp, Forall, Sp, Open, Varepsilon, Sp, Colon, Sp,
            Mathcal, Grp(F.Id("H")), Caret, Grp(Times), Close, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")),
            Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Op("Program"), Open, F.Id("p"), Comma, Sp, OpenBracket, Pi, Caret, Grp(Minus, D(2)),
            Overline, Grp(Pi), Caret, Grp(F.Id("A")), Comma, Sp, Nu, Pi, Caret, Grp(F.Id("A"), Minus, D(1)), Overline,
            Grp(Pi), Caret, Grp(Minus, D(1)), CloseBracket, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("N"), Open, Pi, Caret, Grp(Minus, D(2)), Overline, Grp(Pi), Caret,
            Grp(F.Id("A")), Close, Eq, F.Id("p"), Caret, Grp(F.Id("r"), Open, F.Id("A"), Minus, D(2), Close), Sp,
            Land, Sp, Op("N"), Open, Nu, Pi, Caret, Grp(F.Id("A"), Minus, D(1)), Overline, Grp(Pi), Caret, Grp(Minus,
            D(1)), Close, Eq, F.Id("p"), Caret, Grp(F.Id("r"), Open, F.Id("A"), Minus, D(2), Close)),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("h"), Underscore, Grp(F.Id("p")), Open, Varepsilon, Pi, Caret, Grp(D(2),
            Caret, Grp(F.Id("n")), Minus, D(1)), Close, Eq, F.Id("r"), Open, D(2), Caret, Grp(F.Id("n")), Minus, D(1),
            Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("time"), Open, Op("step"), Underscore, Grp(OpenBracket, Pi, Caret,
            Grp(Minus, D(2)), Overline, Grp(Pi), Caret, Grp(F.Id("A")), Comma, Sp, Nu, Pi, Caret, Grp(F.Id("A"),
            Minus, D(1)), Overline, Grp(Pi), Caret, Grp(Minus, D(1)), CloseBracket), Comma, Sp, Varepsilon, Pi, Caret,
            Grp(D(2), Caret, Grp(F.Id("n")), Minus, D(1)), Close, Eq, Sum, Underscore, Grp(F.Id("j"), Eq, D(0)),
            Caret, Grp(F.Id("n"), Minus, D(1)), Sp, F.Id("A"), Caret, Grp(F.Id("j")), D(2), Caret, Grp(F.Id("n"),
            Minus, D(1), Minus, F.Id("j")), Plus, Frac, Grp(F.Id("A"), Caret, Grp(F.Id("n")), Minus, D(1)), Grp(D(2))),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, D(3), Sp, Leq, Sp, F.Id("A"), Sp, Rightarrow, Sp, Sum, Underscore,
            Grp(F.Id("j"), Eq, D(0)), Caret, Grp(F.Id("n"), Minus, D(1)), Sp, F.Id("A"), Caret, Grp(F.Id("j")), D(2),
            Caret, Grp(F.Id("n"), Minus, D(1), Minus, F.Id("j")), Eq, Frac, Grp(F.Id("A"), Caret, Grp(F.Id("n")),
            Minus, D(2), Caret, Grp(F.Id("n"))), Grp(F.Id("A"), Minus, D(2)), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Frac, Grp(D(1)), Grp(D(2)), Open, Open, D(1), Plus, Frac, Grp(Op("h"),
            Underscore, Grp(F.Id("p")), Open, Varepsilon, Pi, Caret, Grp(D(2), Caret, Grp(F.Id("n")), Minus, D(1)),
            Close), Grp(F.Id("r")), Close, Caret, Grp(Log, Underscore, Grp(D(2)), Open, F.Id("A"), Close), Minus,
            D(1), Close, Sp, Leq, Sp, Sum, Underscore, Grp(F.Id("j"), Eq, D(0)), Caret, Grp(F.Id("n"), Minus, D(1)),
            Sp, F.Id("A"), Caret, Grp(F.Id("j")), D(2), Caret, Grp(F.Id("n"), Minus, D(1), Minus, F.Id("j")), Plus,
            Frac, Grp(F.Id("A"), Caret, Grp(F.Id("n")), Minus, D(1)), Grp(D(2))));

    private static Formula ExistsProgramExceedingDegreeFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("Prime"),
            Open, F.Id("p"), Close, Sp, Rightarrow, Sp, F.Id("p"), Sp, Neq, Sp, D(2), Sp, Rightarrow, Sp, Forall, Sp,
            Open, GammaLower, Sp, Colon, Sp, Mathbb, Grp(F.Id("R")), Close, Comma, SemiSpace, Exists, Sp, Open,
            F.Id("q"), Comma, Sp, F.Id("s"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")),
            Close, Close, Comma),
        Row(
            Quad, Sp, Op("Program"), Open, F.Id("p"), Comma, Sp, OpenBracket, F.Id("q"), Comma, Sp, F.Id("s"),
            CloseBracket, Close, Sp, Land, Sp, D(0), Sp, Lt, Sp, Op("h"), Underscore, Grp(F.Id("p")), Open, F.Id("q"),
            Close, Sp, Land, Sp, D(0), Sp, Lt, Sp, Op("h"), Underscore, Grp(F.Id("p")), Open, F.Id("s"), Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("C"), Sp, Colon, Sp, Mathbb, Grp(F.Id("R")), Close, Comma,
            SemiSpace, Exists, Sp, Psi, Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Comma, SemiSpace, Psi, Sp, Neq, Sp,
            D(0), Sp, Land, Sp, Exists, Sp, Open, F.Id("T"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Op("time"), Open, Op("step"), Underscore, Grp(OpenBracket, F.Id("q"), Comma, Sp, F.Id("s"),
            CloseBracket), Comma, Sp, Psi, Close, Eq, F.Id("T"), Sp, Land, Sp, F.Id("C"), Open, D(1), Plus, Op("h"),
            Underscore, Grp(F.Id("p")), Open, Psi, Close, Close, Caret, Grp(GammaLower), Sp, Lt, Sp, F.Id("T")));
}
