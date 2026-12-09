using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class CapitelliSommaParityLimitsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/CapitelliSommaParityLimits";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/RecurrenceComposition/capitellisomma2024subtraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite nonempty all-odd subtraction set with gcd one has exact parity limits.",
        H("Parity limits for all-odd randomized subtraction games"),
        Blocks(
            Node("signedPrefixMean", "Signed prefix mean",
                PrefixMeanBody("signedPrefixMean", "b", Real),
                "For each subtraction s, sum the signed transformed probabilities over the prefix r < s, "
                + "then divide the total by the sum of the move sizes. The transformed value is "
                + "(-1)^r (1 - 2 winProb S r). This is the real-valued limit parameter.",
                AssessedProvenance.FromRepo(Source)),
            Node("signedPrefixMeanRat", "Rational signed prefix mean",
                PrefixMeanBody("signedPrefixMeanRat", "signedWinProbRat", Rat),
                "The rational sequence signedWinProbRat S n equals (-1)^n at a terminal position. "
                + "Elsewhere it is the uniform average of its values at the legal predecessors. "
                + "For all-odd S, casting the rational mean to the reals gives the real prefix mean.",
                AssessedProvenance.FromRepo(Source)),
            Node("parityLimits_and_rational_prefix", "Exact even and odd limits", ResultBody(),
                "Section 3, p. 7, leaves the exact even and odd limits open for the all-odd case. "
                + "Section 4.1, p. 9, suggests finding those limits for particular sets and all three-move sets. "
                + "For the signed values b_n = (-1)^n (1 - 2 a_n), uniform averaging over legal predecessors "
                + "conserves the window that sums f(max(N-s, 0) + r) with f = b, for s in S and 0 <= r < s. "
                + "The window for b squared drops by a sum of squares, so b_(n+s) - b_n tends to zero for each s in S. "
                + "Vanishing lags are closed under addition, and gcd one supplies consecutive lengths in the additive closure of S. "
                + "Subtracting the shorter lag evaluated at n + 1 from the longer lag evaluated at n gives lag one. Repeated addition gives every fixed lag. "
                + "Conservation identifies the signed limit with the initial window divided by the sum of move sizes. "
                + "At even indices the sign gives (1 - L)/2 and at odd indices it gives (1 + L)/2, "
                + "where L is the real signed prefix mean. The singleton gcd-one set is {1}, with parity limits 0 and 1.",
                AssessedProvenance.FromRepo(Source), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("capitelli-somma-2024-parity-limits"), ResolutionKind.Proved))
        )));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role = DescribeRole.Definition,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("capitelli-somma-parity-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Rat => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula SetType => Call("Finset", Nat);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Qualified(string owner, string name) => Seq(Named(owner), Dot, Named(name));
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Named(name), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Member(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Cast(Formula value, Formula type) => Parenthesized(Seq(value, Colon, type));
    private static Formula Lambda(string name, Formula type, Formula body) =>
        Parenthesized(Seq(LambdaLower, Sp, Parenthesized(Seq(F.Id(name), Colon, type)), Mapsto, body));
    private static Formula SumOver(string name, Formula set, Formula body) =>
        Seq(new Formula.Subscript(Sum, Member(F.Id(name), set)), Sp, Parenthesized(body));
    private static Formula Range(Formula n) => App(Qualified("Finset", "range"), n);
    private static Formula Tendsto(Formula sequence, Formula limit) =>
        App(Qualified("Filter", "Tendsto"), sequence, Qualified("Filter", "atTop"), Call("nhds", limit));

    private static Formula PrefixMeanBody(string mean, string signedValue, Formula scalarType)
    {
        var set = F.Id("S");
        var move = F.Id("s");
        var index = F.Id("r");
        var numerator = SumOver("s", set, SumOver("r", Range(move), Call(signedValue, set, index)));
        var denominator = SumOver("s", set, Cast(move, scalarType));
        return All("S", SetType, Equal(Call(mean, set), new Formula.Fraction(numerator, denominator)));
    }

    private static Formula Positives(Formula s) =>
        All("s", Nat, Imp(Member(F.Id("s"), s), Less(D(0), F.Id("s"))));

    private static Formula Odds(Formula s) =>
        All("s", Nat, Imp(Member(F.Id("s"), s), Call("Odd", F.Id("s"))));

    private static Formula GcdOne(Formula s) =>
        Equal(App(Qualified("Finset", "gcd"), s, Named("id")), D(1));

    private static Formula Nonempty(Formula s) => App(Qualified("Finset", "Nonempty"), s);

    private static Formula WinProb(Formula s, Formula n) => Call("winProb", s, n);

    private static Formula ResultBody()
    {
        var s = F.Id("S");
        var n = F.Id("n");
        var even = Multiply(D(2), n);
        var odd = Add(Multiply(D(2), n), D(1));
        var mean = Call("signedPrefixMean", s);
        var evenLimit = new Formula.Fraction(Subtract(D(1), mean), D(2));
        var oddLimit = new Formula.Fraction(Add(D(1), mean), D(2));
        var limits = And(
            Tendsto(Lambda("n", Nat, WinProb(s, even)), evenLimit),
            Tendsto(Lambda("n", Nat, WinProb(s, odd)), oddLimit));
        var rationalCast = Equal(Cast(Call("signedPrefixMeanRat", s), Real), mean);
        return All("S", SetType,
            Imp(Positives(s), Imp(Odds(s), Imp(GcdOne(s), Imp(Nonempty(s), And(limits, rationalCast))))));
    }
}
