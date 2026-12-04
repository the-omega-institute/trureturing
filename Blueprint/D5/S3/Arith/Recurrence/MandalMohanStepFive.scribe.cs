using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Recurrence;

internal sealed class MandalMohanStepFiveDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Recurrence/MandalMohanStepFive";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create(
        "D5/L/RecurrenceAlgebraic/mandalmohan2026integralmeans");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd lengths dividing the Fibonacci sum at step five.",
        H("The Step-Five Case of Remark 1.6"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-family"),
                DeclarationHandle.Create(Owner + ".prime_family"),
                H("Primes yielding odd divisibility lengths"),
                StatementSource.FromAuthor(Disp(PrimeFamily())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The Fibonacci matrix has order 4p modulo the Fibonacci "
                        + "number at index 2p. Its 2p-th power is scalar modulo that number, "
                        + "and the determinant gives a scalar square of one. Fibonacci strong "
                        + "divisibility and the scalar value exclude smaller orders.")),
                    Paragraph(Text("The [proof of Theorem 1.27(4)(b)]"
                        + "(https://arxiv.org/html/2611.32519v1#S3.p60.1) gives the Fibonacci number at "
                        + "index 2p congruent to minus one modulo 4p for primes in the classes "
                        + "17 and 23 modulo 30. The fifth power of the Fibonacci matrix minus "
                        + "the identity has determinant minus eleven. The Fibonacci number at "
                        + "index 2p is 3 or 8 modulo eleven, so this determinant is a unit. "
                        + "Canceling the matrix factor in the geometric sum gives a zero "
                        + "off-diagonal entry."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unbounded-step-five-solutions"),
                DeclarationHandle.Create(Owner + ".result"),
                H("Unbounded odd divisibility lengths at offset zero and step five"),
                StatementSource.FromAuthor(Disp(Result())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Dirichlet's theorem supplies arbitrarily large primes "
                    + "in the class 17 modulo 30. Their Fibonacci values at twice the prime "
                    + "index are unbounded. The summation index starts at zero, so the first "
                    + "term is the fifth Fibonacci number and the last is at index 5n. "
                    + "An odd divisibility length exists above every bound, so there are "
                    + "infinitely many such lengths for offset zero and step five in [Remark 1.6]"
                    + "(https://arxiv.org/html/2611.32519v1#S1.Thmtheorem6)."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mandal-mohan-step-five-remark-1-6"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Owner + ".prime_family")])))));

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Fib(Formula k) =>
        Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot, F.Id("fib"))), Open, k, Close);

    private static Formula OddsAndDivisibility(Formula n)
    {
        var i = F.Id("i");
        var range = Seq(Operatorname, Grp(Seq(F.Id("Finset"), Dot, F.Id("range"))), Open, n, Close);
        var sum = Seq(Sum, Underscore, Grp(Seq(i, Sp, InMacro, Sp, range)), Sp,
            Fib(Seq(D(5), Cdot, Open, i, Plus, D(1), Close)));
        return Seq(Operatorname, Grp(F.Id("Odd")), Open, n, Close, Sp, Land, Sp,
            n, Sp, Mid, Sp, sum);
    }

    private static Formula PrimeFamily()
    {
        var p = F.Id("p");
        var residue = new Formula.Modulo(p, D(3, 0));
        return Seq(Forall, Sp, p, InMacro, Naturals(), Comma, Sp,
            Operatorname, Grp(Seq(F.Id("Nat"), Dot, F.Id("Prime"))), Open, p, Close, Sp,
            Land, Sp, Open, residue, F.Eq, D(1, 7), Sp, Lor, Sp,
            residue, F.Eq, D(2, 3), Close, Sp, F.Implies, Sp,
            Open, OddsAndDivisibility(Fib(Seq(D(2), Cdot, Sp, p))), Close);
    }

    private static Formula Result()
    {
        var b = F.Id("B");
        var n = F.Id("n");
        return Seq(Forall, Sp, b, InMacro, Naturals(), Comma, Sp, Exists, Sp, n, InMacro,
            Naturals(), Comma, Sp, Operatorname, Grp(F.Id("max")), Open, b, Comma, D(1), Close,
            Lt, n, Sp, Land, Sp, OddsAndDivisibility(n));
    }
}
