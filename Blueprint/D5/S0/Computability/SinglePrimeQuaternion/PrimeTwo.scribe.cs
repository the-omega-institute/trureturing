using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.SinglePrimeQuaternion;

internal sealed class PrimeTwoDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Computability/SinglePrimeQuaternion/PrimeTwo.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over the prime two a rule applies exactly when the heights add up to a nonnegative number, so "
        + "halting depends only on the norms of the rules and can be decided.",
        H("Quaternion programs over the prime two"),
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
                Text("At "),
                M(F.Id("p"), Eq, D(2)),
                Text(" the machine is simple. The reason is that a quaternion with powers of two in the "
                    + "denominators is recognized as integral by its norm alone.")),
            Theorem("mem_hurwitz_iff_normSq", "Integrality is visible in the norm", MemHurwitzIffNormSqFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Suppose that "),
                    M(D(2), F.Id("x")),
                    Text(" lies in "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text(" and that the norm of "),
                    M(F.Id("x")),
                    Text(" is an integer. Then the norm of "),
                    M(D(2), F.Id("x")),
                    Text(" is divisible by four, and a look at the coefficients modulo four shows that "),
                    M(F.Id("x")),
                    Text(" itself lies in "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text(". Repeating this removes every power of two from the denominator.")),
                Paragraph(
                    Text("The analogous statement fails at every odd prime. At "),
                    M(F.Id("p"), Eq, D(5)),
                    Text(" the quaternion "),
                    M(Frac, Grp(D(1)), Grp(D(5)), Open, D(3), Plus, D(4), F.Id("i"), Close),
                    Text(" has norm one but is not in "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text("."))),
            Theorem("haltingTime_two", "Halting over the prime two", HaltingTimeTwoFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A rule applies exactly when the height of the state is large enough to pay for it. "
                        + "If every rule lowers the height, then the machine halts after at most as many "
                        + "steps as the height of the start. If some rule does not lower the height, then "
                        + "that rule always applies, so the machine never halts.")),
                Paragraph(
                    Text("The height of a nonzero element of "),
                    M(Mathcal, Grp(F.Id("H"))),
                    Text(" is never negative, so the maximum in the last line is the height itself.")),
                Paragraph(
                    Text("Whether the machine halts therefore does not depend on the start, and a halting "
                        + "time is at most linear in the height. Both statements fail at odd primes."))),
            Definition("dyadic", "Integer data for dyadic quaternions", DyadicFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Four integers and an exponent describe a quaternion with powers of two in the "
                        + "denominators."))),
            Theorem("exists_computable_halting_two", "Halting can be decided over the prime two", ExistsComputableHaltingTwoFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("dyadic"), Open, F.Id("L"), Close),
                    Text(" is the list of the quaternions described by the entries of "),
                    M(F.Id("L")),
                    Text(". One computable function reads the integer data of a program and answers whether "
                        + "the machine halts, for every nonzero start at once.")),
                Paragraph(
                    Text("For one rule "),
                    M(
                        Open, Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"),
                        Close, Comma, Sp, F.Id("s"), Close),
                    Text(" the question is whether "),
                    M(
                        F.Id("a"), Caret, Grp(D(2)), Plus, F.Id("b"), Caret, Grp(D(2)), Plus, F.Id("c"), Caret,
                        Grp(D(2)), Plus, F.Id("d"), Caret, Grp(D(2)), Sp, Lt, Sp, D(4), Caret, Grp(F.Id("s"))),
                    Text(", because the norm is a power of two. The function checks this for every entry."))))));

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
        "quaternion-prime-two-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula MemHurwitzIffNormSqFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close,
            Close, Comma, SemiSpace, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash,
            D(2), CloseBracket, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp, Leftrightarrow, Sp, Exists, Sp,
            Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("N"), Open, F.Id("x"),
            Close, Eq, F.Id("n"), Close));

    private static Formula HaltingTimeTwoFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("Q"), Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Close, Comma, SemiSpace, Op("Program"), Open, D(2), Comma, Sp, F.Id("Q"),
            Close, Sp, Rightarrow, Sp, Forall, Sp, Open, Psi, Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Q")), Close, Close, Comma, SemiSpace, Psi, Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp,
            Rightarrow, Sp, Psi, Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, F.Id("q"), Sp, InMacro, Sp, F.Id("Q"), Comma, SemiSpace, Psi, Sp, F.Id("q"),
            Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), Sp, Leftrightarrow, Sp, D(0), Sp, Leq, Sp, Op("h"), Underscore,
            Grp(D(2)), Open, Psi, Close, Plus, Op("h"), Underscore, Grp(D(2)), Open, F.Id("q"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Op("time"), Open, Op("step"), Underscore, Grp(F.Id("Q")), Comma, Sp, Psi, Close,
            Sp, Neq, Sp, Infty, Sp, Leftrightarrow, Sp, Forall, Sp, F.Id("q"), Sp, InMacro, Sp, F.Id("Q"), Comma,
            SemiSpace, Op("h"), Underscore, Grp(D(2)), Open, F.Id("q"), Close, Sp, Lt, Sp, D(0), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Op("time"), Open, Op("step"), Underscore, Grp(F.Id("Q")), Comma, Sp, Psi, Close,
            Sp, Neq, Sp, Infty, Sp, Rightarrow, Sp, Op("time"), Open, Op("step"), Underscore, Grp(F.Id("Q")), Comma,
            Sp, Psi, Close, Sp, Leq, Sp, Op("max"), Open, Op("h"), Underscore, Grp(D(2)), Open, Psi, Close, Comma, Sp,
            D(0), Close, Close));

    private static Formula DyadicFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, Colon,
            Sp, Mathbb, Grp(F.Id("Z")), Close, Open, F.Id("s"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Op("dyadic"), Open, Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp,
            F.Id("d"), Close, Comma, Sp, F.Id("s"), Close, Eq, Frac, Grp(F.Id("a"), Plus, F.Id("bi"), Plus,
            F.Id("cj"), Plus, F.Id("dk")), Grp(D(2), Caret, Grp(F.Id("s")))));

    private static Formula ExistsComputableHaltingTwoFormula() => Rows(
        Row(
            Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("H")), OpenBracket, D(1), Slash, D(2),
            CloseBracket, Comma, SemiSpace, Exists, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Caret,
            Grp(D(4)), Sp, Times, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("dyadic"), Open, F.Id("d"),
            Close, Eq, F.Id("x"), Close),
        Row(
            Land, Sp, Exists, Sp, Open, F.Id("f"), Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("Z")), Caret,
            Grp(D(4)), Sp, Times, Sp, Mathbb, Grp(F.Id("N")), Close, Sp, To, Sp, OpenBrace, Op("true"), Comma, Sp,
            Op("false"), CloseBrace, Close, Comma, SemiSpace, Op("Computable"), Open, F.Id("f"), Close, Sp, Land),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("L"), Sp, Colon, Sp, Op("List"), Open, Mathbb, Grp(F.Id("Z")), Caret,
            Grp(D(4)), Sp, Times, Sp, Mathbb, Grp(F.Id("N")), Close, Close, Comma, SemiSpace, Op("Program"), Open,
            D(2), Comma, Sp, Op("dyadic"), Open, F.Id("L"), Close, Close, Sp, Rightarrow, Sp, Forall, Sp, Psi, Sp,
            InMacro, Sp, Mathcal, Grp(F.Id("H")), Comma, SemiSpace, Psi, Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Open, F.Id("f"), Open, F.Id("L"), Close, Eq, Op("true"), Sp, Leftrightarrow, Sp,
            Op("time"), Open, Op("step"), Underscore, Grp(Op("dyadic"), Open, F.Id("L"), Close), Comma, Sp, Psi,
            Close, Sp, Neq, Sp, Infty, Close));
}
