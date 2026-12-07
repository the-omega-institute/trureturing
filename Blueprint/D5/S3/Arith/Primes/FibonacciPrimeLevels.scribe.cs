using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes;

internal sealed class FibonacciPrimeLevelsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/Primes/FibonacciPrimeLevels";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/fitzgibbonsjavaherimillerverga2025dynamics");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every positive Fibonacci fixed-point order has infinitely many prime witnesses.",
        H("Prime witnesses for Fibonacci fixed-point orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("fibonacci-fixed-order-level"),
                DeclarationHandle.Create(Gid + ".fixedOrderLevel"),
                H("First attainment of a fixed point"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, F.Id("k"), Comma, F.Id("n"),
                    Sp, InMacro, Sp, Naturals(), Comma, Sp,
                    F.Id("n"), Sp, InMacro, Sp, Level(), Sp, Iff, Sp,
                    Operatorname, Grp(F.Id("IsLeast")), Open, FixedSteps(), Comma, Sp, F.Id("k"), Close))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The Lean rank z(n) is the infimum of the set of positive "
                    + "Fibonacci zero indices for n. For a positive modulus n, it is the least "
                    + "positive index d for which n divides F_d. The recurrence step on pairs "
                    + "of residues modulo n is a permutation, so the pair (0, 1) returns and "
                    + "a positive zero index exists. The order α(n) is the first step j at "
                    + "which the j-th iterate of z at n is fixed. It is zero when n starts "
                    + "at a fixed point."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fibonacci-prime-level-infinite"),
                DeclarationHandle.Create(Gid + ".prime_level_infinite"),
                H("Infinitely many primes at each positive order"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, F.Id("k"), Sp, Ge, Sp, D(1),
                    Comma, Sp, Bar, PrimeLevel(), Bar, Sp, Eq, Sp, Infty))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The set inside the cardinality consists of primes p with "
                        + "α(p) = k.")),
                    Paragraph(Text("For odd n, put x = F_n. The Fibonacci addition and Cassini "
                        + "identities give F_(5n) = 5x(5x²(x² − 1) + 1). The last factor is "
                        + "coprime to 5x. Iteration gives exact 5-adic valuation d at F_(5^d), "
                        + "and the least-zero divisibility law gives z(5^d) = 5^d. For each "
                        + "d ≥ 1, a prime divisor of the last factor at n = 5^d has rank "
                        + "5^(d+1). These primes have order one and are distinct by rank.")),
                    Paragraph(Text("For a prime r > 5, F_r > 1 and each prime divisor q of F_r "
                        + "has rank r, since its rank is a divisor of r and cannot be one. "
                        + "The small-prime ranks give q > 5. If r has positive order, then "
                        + "q differs from r and its order is one greater. Taking the least "
                        + "prime factor defines an injective lift because its rank recovers r. "
                        + "Iterating the lift gives an infinite set at each positive order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fibonacci-pairwise-coprime-order"),
                DeclarationHandle.Create(Gid + ".exists_infinite_pairwise_coprime_fixed_order"),
                H("The relatively prime order-level question"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, F.Id("k"), Sp, Ge, Sp, D(1),
                    Comma, Sp, Exists, Sp, F.Id("S"), Sp, Subseteq, Sp, Level(),
                    Comma, Sp, Bar, F.Id("S"), Bar, Sp, Eq, Sp, Infty, Comma, Sp,
                    Open, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, F.Id("S"), Comma, Sp,
                    D(0), Sp, Lt, Sp, F.Id("n"), Close, Comma, Sp,
                    Operatorname, Grp(F.Id("PairwiseCoprime")), Open, F.Id("S"), Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fitzgibbons, Javaheri, Miller and Verga ask whether every "
                        + "positive order k admits infinitely many relatively prime integers. "
                        + "For each k, the infinite set of primes of exact order k consists "
                        + "of positive integers, and its distinct elements are coprime.")),
                    Paragraph(Text("A separate deduction uses the paper’s Theorem 2.4 for "
                        + "infinite predecessor levels and Carmichael’s primitive-divisor "
                        + "theorem at indices above 12. The proof here starts with the "
                        + "quintuple-index identity and uses the least-zero divisibility law "
                        + "for each prime lift."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fitzgibbons-javaheri-miller-verga-fibonacci-order-levels"),
                    ResolutionKind.Proved)))));

    private static Formula Level() => Seq(Lambda, Underscore, Grp(F.Id("k")));

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula IteratedRank() =>
        Seq(F.Id("z"), Caret, Grp(F.Id("j")), Open, F.Id("n"), Close);

    private static Formula FixedSteps() =>
        Seq(OpenBrace, F.Id("j"), Sp, InMacro, Sp, Naturals(), Sp, Mid, Sp,
            F.Id("z"), Open, IteratedRank(), Close, Sp, Eq, Sp, IteratedRank(), CloseBrace);

    private static Formula PrimeLevel() =>
        Seq(OpenBrace, F.Id("p"), Sp, Mid, Sp, Operatorname, Grp(F.Id("Prime")),
            Open, F.Id("p"), Close, Comma, Sp,
            F.Id("p"), Sp, InMacro, Sp, Level(), CloseBrace);
}
