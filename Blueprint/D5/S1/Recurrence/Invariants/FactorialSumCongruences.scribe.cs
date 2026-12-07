using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Invariants;

internal sealed class FactorialSumCongruencesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Invariants/FactorialSumCongruences.";
    private static readonly Formula B = F.Id("B");
    private static readonly Formula M = F.Id("m");
    private static readonly Formula Dv = F.Id("d");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula LeftFactor = F.Id("a");
    private static readonly Formula RightFactor = F.Id("b");
    private static readonly Formula Product = Multiply(LeftFactor, RightFactor);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Congruences and divisibility closure for the A000522 factorial sums.",
        H("Congruences and Divisibility for A000522"),
        Blocks(
            Paragraph(Text("The factorial-sum sequence T is OEIS A000522. All indices and moduli "
                + "below are natural numbers, and the alternating sum is in the integers.")),
            Node("t_periodic", "Periodic residues", Congruent(Term(Add(M, Dv)), Term(M), Dv),
                "A positive shift by d preserves the residue modulo d, as in Sondow and Schalm, "
                + "arXiv:0709.0671v3, Proposition A.5. The recurrence gives residue 1 at each "
                + "multiple of d, and induction carries this equality to every index after it. "
                + "At d=0 the identity is reflexive."),
            Node("t_divisor_closure", "Closure under positive divisors", Seq(
                Positive(N), Sp, Land, Sp, Divides(Dv, N), Sp, Land, Sp, PrecedingDivisibility(N),
                Sp, Rightarrow, Sp, PrecedingDivisibility(Dv)),
                "If d divides a positive n, then d is positive and n−1 differs from d−1 by a "
                + "multiple of d. Periodicity transports divisibility from the former index to "
                + "the latter. This is the first closure property in the comments to OEIS A064383."),
            Node("t_coprime_product_closure", "Closure under coprime products", Seq(
                Positive(LeftFactor), Sp, Land, Sp, Positive(RightFactor), Sp, Land, Sp,
                Equal(Seq(Gcd, Open, LeftFactor, Comma, RightFactor, Close), D(1)), Sp, Land, Sp,
                PrecedingDivisibility(LeftFactor), Sp, Land, Sp, PrecedingDivisibility(RightFactor),
                Sp, Rightarrow, Sp, PrecedingDivisibility(Product)),
                "Periodicity transports each factor's divisibility condition to the index ab−1. "
                + "Coprimality then gives divisibility by ab, as stated in OEIS A064383."),
            Node("alternatingFactorialSum", "The alternating factorial sum", SumDefinition(),
                "The terms start at 0!, and consecutive terms alternate in sign.",
                DescribeRole.Definition),
            Node("t_modEq_alternating_factorial", "Alternating factorial residue", Seq(
                Positive(N), Sp, Rightarrow, Sp, Congruent(Term(Subtract(N, D(1))), Call("A", N), N)),
                "Unrolling the recurrence gives a sum of falling factorials. Modulo n, the "
                + "factors n−1 through n−k have residues −1 through −k, giving the alternating "
                + "factorial sum. This is Sondow and Schalm, arXiv:0709.0671v3, Lemma 5.2."),
            Node("a064384", "The prime set A064384", Seq(
                P, Sp, InMacro, Sp, B, Sp, Leftrightarrow, Sp,
                Prime(P), Sp, Land, Sp, Divides(P, Call("A", P))),
                "The defining condition in OEIS A064384 uses integer divisibility of the "
                + "alternating factorial sum at a prime index.", DescribeRole.Definition),
            Node("mem_a064384_iff", "The A064384 prime criterion", Seq(
                Prime(P), Sp, Rightarrow, Sp, Open, P, Sp, InMacro, Sp, B, Sp, Leftrightarrow, Sp,
                PrecedingDivisibility(P), Close),
                "For a prime p, the factorial congruence identifies the alternating sum and "
                + "T(p−1) modulo p, so their vanishing residues are equivalent."))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem) => Describe.Lean(
        DescribeId.Create("a000522-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
        AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula SumDefinition()
    {
        var k = F.Id("k");
        var bounds = Seq(D(0), Sp, Le, Sp, k, Sp, Lt, Sp, N);
        var sign = new Formula.Power(Seq(Open, Minus, D(1), Close), k);
        return Equal(Call("A", N), Seq(new Formula.Subscript(F.Sum, bounds), Sp, sign, Sp, k, Bang));
    }

    private static Formula Term(Formula index) => Call("T", index);
    private static Formula Positive(Formula value) => Seq(D(0), Sp, Lt, Sp, value);
    private static Formula Divides(Formula divisor, Formula value) => Seq(divisor, Sp, Mid, Sp, value);
    private static Formula PrecedingDivisibility(Formula value) =>
        Divides(value, Term(Subtract(value, D(1))));
    private static Formula Prime(Formula value) =>
        Seq(Operatorname, Grp(F.Id("Prime")), Open, value, Close);
    private static Formula Congruent(Formula left, Formula right, Formula modulus) =>
        Seq(left, Sp, Equiv, Sp, right, Sp, Pmod, Grp(modulus));
}
