using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class DesaiOscillationThresholdDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutations/DesaiOscillationThreshold.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/desai2026separation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The critical limit and supercritical decay of the scaled two-cycle oscillation in the near-full range.",
        H("The near-full two-cycle oscillation threshold"),
        Blocks(
            Describe.Lean(DescribeId.Create("desai-oscillation"),
                DeclarationHandle.Create(Owner + "oscillation"), H("The oscillation in Proposition 17.2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For n ≥ 2 and 2 ≤ k ≤ n, let M be the intersection size of two independent uniform size-k subsets of an n-element set. Its mass at m is the product of the binomial coefficients choosing m from k and k − m from n − k, divided by the binomial coefficient choosing k from n.")),
                    Paragraph(Text("The oscillation is the weighted mean of (−1) to the power M divided by n(n − 1). The weight is zero at m = 0 and m = 1. For m ≥ 2 it is C(k,m)/((m − 1)(m + 2)), with C the coefficient of P in Proposition 17.2 and a = k − m. The proposition subtracts this oscillation from the smooth term.")),
                    Paragraph(Text("Write T(n,k) = n(n − 1)Oscillation(n,k). At k = n the exact value of T is (−1) to the power n times n/(n + 2). The two limits use this scale and take the near-full range from Remark 1.11. The range in Question 17.4 is implicit."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("desai-critical-limit"),
                DeclarationHandle.Create(Owner + "critical_limit"), H("The critical-window profile"),
                StatementSource.FromAuthor(Disp(Limit(critical: true))), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The eventual range is 2 ≤ k(n) ≤ n and n ≤ 2k(n), and c(n) = n − k(n). A finite limit λ ≥ 0 of c(n)²/n gives the limit exp(−2λ) for (−1) to the power n times T(n,k(n)). In particular the limit is 1 when c(n) is of smaller order than the square root of n.")),
                    Paragraph(Text("A uniform estimate replaces the random weight by its value at the integer part of k²/n. The variance controls typical overlaps and an exponential probability bound controls small overlaps. When c/n tends to zero the reference weight tends to one. The signed kernel then converges by domination of the binomial-moment series for the complementary overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("desai-supercritical-limit"),
                DeclarationHandle.Create(Owner + "supercritical_limit"), H("Decay above the critical window"),
                StatementSource.FromAuthor(Disp(Limit(critical: false))), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In the same eventual range, c(n)²/n tending to positive infinity gives T(n,k(n)) tending to zero. This includes the midpoint n = 2k. Pair each element of a fixed complement with a distinct element outside it. Swapping the first split pair reverses overlap parity. The split count's second moment bounds the remaining mass, and the reference weight stays bounded.")),
                    Paragraph(Text("The unrestricted decay assertion for all 2 ≤ k ≤ n is a separate result. Along n = j³ and k = j, the scaled oscillation tends to 5/24 while the original overlap parity kernel tends to 1. A separate Lean development checks this subsequence. The stronger sparse example with kernel tending to zero and scaled oscillation diverging has a written derivation."))),
                DescribeRole.Theorem))));

    private static Formula Limit(bool critical)
    {
        var n = F.Id("n");
        var k = F.Id("K");
        var lambda = F.Id("l");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kn = new Formula.Apply(k, [n]);
        var realN = Seq(Open, n, Colon, Sp, reals, Close);
        var range = Seq(D(2), Sp, Le, Sp, kn, Sp, Land, Sp, kn, Sp, Le, Sp, n,
            Sp, Land, Sp, n, Sp, Le, Sp, D(2), Cdot, Sp, kn);
        var deficit = Seq(Open, n, Minus, kn, Colon, Sp, reals, Close);
        var scale = new Formula.Fraction(new Formula.Power(deficit, D(2)), realN);
        var scaled = Seq(realN, Cdot, Open, realN, Minus, D(1), Close, Cdot, Sp, Call("Oscillation", n, kn));
        var signed = Seq(new Formula.Power(Seq(Open, Minus, D(1), Close), n), Cdot, scaled);
        var top = F.Id("atTop");
        var premise = Call("Tendsto", Sequence(n, naturals, scale), top, critical ? Call("nhds", lambda) : top);
        var target = critical ? Call("exp", Seq(Minus, D(2), Cdot, Sp, lambda)) : D(0);
        var conclusion = Call("Tendsto", Sequence(n, naturals, critical ? signed : scaled), top, Call("nhds", target));
        var implication = Seq(premise, Sp, Implies, Sp, conclusion);
        if (critical)
            implication = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("l"), reals,
                Seq(D(0), Sp, Le, Sp, lambda, Sp, Implies, Sp, implication));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("K"), Seq(naturals, Sp, To, Sp, naturals),
            Seq(Call("Eventually", Sequence(n, naturals, range), top), Sp, Implies, Sp, implication));
    }

    private static Formula Sequence(Formula variable, Formula type, Formula body) =>
        Seq(Open, F.Id("fun"), Sp, variable, Colon, Sp, type, Sp, Mapsto, Sp, body, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
