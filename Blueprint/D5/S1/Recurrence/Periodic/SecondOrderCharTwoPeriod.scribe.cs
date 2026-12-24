using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Periodic;

internal sealed class SecondOrderCharTwoPeriodDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A second-order recurrence over a ring of characteristic two has finite order exactly when "
        + "the iterated squares of its coefficient are eventually periodic, with an explicit period bound.",
        H("Periods of Second-Order Recurrences in Characteristic Two"),
        Blocks(
            Paragraph(Text(
                "Let R be an associative ring with identity and characteristic two. R need not be "
                + "commutative or finite. For a coefficient A in R, the matrix with rows (0, 1) and (1, A) sends "
                + "the pair (x(t-1), x(t)) to (x(t), x(t+1)), where x(t+1) = x(t-1) + A x(t). A power of this "
                + "matrix equal to the identity is a common period of all orbits of the recurrence.")),
            Paragraph(Text(
                "The ingredients are known. Over the field with two elements this recurrence defines the "
                + "Fibonacci and Dickson polynomials, and with x = z + 1/z the n-th Dickson polynomial takes "
                + "the value z^n + z^(-n) (Lidl and Niederreiter, Finite Fields; Zaidenberg, Periodic binary "
                + "harmonic functions on lattices, arXiv:math-ph/0608027, Propositions 5.2 and 5.4). Martin, "
                + "Odlyzko and Wolfram (Algebraic properties of cellular automata, 1984, Section 4E) treat "
                + "second-order additive cellular automata of this kind and tabulate maximal periods for one of "
                + "them. Chen and Peng (arXiv:2508.08621, Theorem 1.1 and Proposition 3.1) prove that the "
                + "Dickson polynomials modulo x^q - x are periodic in the degree with period q^2 - 1 for even "
                + "q; the two period bounds below can be deduced from this by a short argument. The searched "
                + "sources do not state the bounds for the matrix over a general ring, or the criterion for "
                + "finite order. No novelty is claimed.")),
            Node("second-order-char-two-period-bound", "transition_pow_eq_one",
                "A period from eventually periodic squaring", PeriodBound(),
                "Write M for the matrix. It is invertible, with inverse having rows (A, 1) and (1, 0), and the "
                + "scalar matrix with entry A is the sum of M and its inverse. These two commute, so in characteristic "
                + "two the power of A with exponent 2^j is the sum of the corresponding powers of M and its inverse. "
                + "Put N = M^(2^s) and q = 2^k. The hypothesis becomes N^q + N^(-q) = N + N^(-1), and multiplication "
                + "by N^q turns it into (N^(q-1) - 1)(N^(q+1) - 1) = 0.",
                "Both factors divide N^(q^2-1) - 1 with commuting quotients, so the square of N^(q^2-1) - 1 is zero. "
                + "In characteristic two that square is N^(2(q^2-1)) - 1, and q^2 = 4^k. The factor two cannot be "
                + "dropped for general A: over the field with two elements, A = 0 satisfies the hypothesis with s = 0 "
                + "and k = 1, and M is the swap, of order two, while 4 - 1 = 3 is odd. For k = 0 the exponent is zero."),
            Node("second-order-char-two-unit-period-bound", "transition_pow_eq_one_of_isUnit",
                "The sharper period for an invertible coefficient", UnitPeriodBound(),
                "Keep N and q. The element E = N^(q^2-1) - 1 is annihilated by both N^(q-1) - 1 and N^(q+1) - 1, "
                + "because E is a multiple of each and their product is zero. Hence it is annihilated by "
                + "N^2 - 1 = (N^(q+1) - 1) - N^2 (N^(q-1) - 1).",
                "The scalar matrix with entry A^(2^s) equals N + N^(-1), and multiplying it by N gives N^2 - 1. "
                + "If A is a unit, N^2 - 1 is therefore a unit, and E = 0."),
            Node("second-order-char-two-finite-order", "exists_transition_pow_eq_one_iff",
                "Finite order and eventually periodic squaring", FiniteOrder(),
                "A repetition among the iterated squares gives a positive exponent by the first theorem; here k must "
                + "be positive, since k = 0 imposes no condition on A.",
                "Conversely, write a positive exponent n with M^n = 1 as 2^s b with b odd, and take k to be Euler's "
                + "totient of b, so that b divides 2^k - 1. Then M^(2^(s+k)) = M^(2^s), and the same holds for the "
                + "inverse. Adding the two identities gives the repetition for A. In a finite ring such a repetition "
                + "always exists."))));

    private static DocumentBlock Node(string id, string declaration, string title, Formula statement,
        string first, string second) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.FromAuthor(statement),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(first)), Paragraph(Text(second))),
            DescribeRole.Theorem);

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Transition() => Seq(
        Begin, Grp(F.Id("pmatrix")),
        D(0), Amp, D(1), RowBreak, D(1), Amp, F.Id("A"),
        End, Grp(F.Id("pmatrix")));

    private static Formula TwoPow(Formula exponent) => Seq(D(2), Caret, Grp(exponent));

    private static Formula FourPowSubOne() =>
        Par(Seq(D(4), Caret, Grp(F.Id("k")), Sp, Minus, Sp, D(1)));

    private static Formula Repetition() => Seq(
        F.Id("A"), Caret, Grp(TwoPow(Seq(F.Id("s"), Plus, F.Id("k")))), Eq,
        F.Id("A"), Caret, Grp(TwoPow(F.Id("s"))));

    private static Formula Ambient() => Seq(
        Forall, Sp, F.Id("R"), Comma, Sp, Apply("Ring", F.Id("R")), Sp, Land, Sp,
        Apply("CharP", F.Id("R"), D(2)), Sp, Rightarrow, Sp,
        Forall, Sp, F.Id("A"), Sp, InMacro, Sp, F.Id("R"), Comma);

    private static Formula Exponents() => Seq(
        Forall, Sp, F.Id("s"), Comma, Sp, F.Id("k"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp);

    private static Formula PeriodBound() => Disp(new Formula.Aligned([
        Ambient(),
        Seq(Exponents(), Repetition(), Sp, Rightarrow),
        Seq(Transition(), Caret, Grp(Seq(TwoPow(Seq(F.Id("s"), Plus, D(1))), Sp, FourPowSubOne())), Eq, D(1)),
    ]));

    private static Formula UnitPeriodBound() => Disp(new Formula.Aligned([
        Seq(Ambient(), Sp, Apply("IsUnit", F.Id("A")), Sp, Rightarrow),
        Seq(Exponents(), Repetition(), Sp, Rightarrow),
        Seq(Transition(), Caret, Grp(Seq(TwoPow(F.Id("s")), Sp, FourPowSubOne())), Eq, D(1)),
    ]));

    private static Formula FiniteOrder() => Disp(new Formula.Aligned([
        Ambient(),
        Seq(Par(Seq(Exists, Sp, F.Id("n"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
            D(0), Sp, Lt, Sp, F.Id("n"), Sp, Land, Sp, Transition(), Caret, Grp(F.Id("n")), Eq, D(1))),
            Sp, Iff),
        Par(Seq(Exists, Sp, F.Id("s"), Comma, Sp, F.Id("k"), Sp, InMacro, Sp,
            Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, D(1), Sp, Le, Sp, F.Id("k"), Sp, Land, Sp, Repetition())),
    ]));
}
