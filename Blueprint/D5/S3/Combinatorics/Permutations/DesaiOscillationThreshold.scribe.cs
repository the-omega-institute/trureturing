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
                    Paragraph(Text("Write T(n,k) = n(n − 1)Oscillation(n,k). At k = n the exact value of T is (−1) to the power n times n/(n + 2). Question 17.4 leaves its range implicit. Both limits imply the near-full statements registered in #40604 for the scale of Remark 1.11."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("desai-critical-limit"),
                DeclarationHandle.Create(Owner + "critical_limit"), H("The critical-window profile"),
                StatementSource.FromAuthor(Disp(Limit(critical: true))), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Assume eventually k(n) ≤ n and let c(n) be the natural-number deficit n − k(n). If c(n)²/n has a finite real limit λ, then (−1) to the power n times T(n,k(n)) tends to exp(−2λ). The scale is nonnegative, so its finite limit is nonnegative. Finiteness also gives c(n)/n → 0, which forces 2 ≤ k(n) and n ≤ 2k(n) eventually. The signed limit is 1 when c(n) is of smaller order than the square root of n.")),
                    Paragraph(Text("The support bound keeps the two uniform size-k(n) samples defined. For k(n) = n + 1, the natural deficit is zero and the Lean overlap sum is zero because the binomial denominator vanishes.")),
                    Paragraph(Text("A uniform estimate replaces the random weight by its value at the integer part of k²/n. The variance controls typical overlaps and an exponential probability bound controls small overlaps. When c/n tends to zero the reference weight tends to one. The signed kernel then converges by domination of the binomial-moment series for the complementary overlap."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("desai-q17-4-near-full-oscillation"), ResolutionKind.Proved,
                    [DeclarationHandle.Create(Owner + "supercritical_limit")])),
            Describe.Lean(DescribeId.Create("desai-supercritical-limit"),
                DeclarationHandle.Create(Owner + "supercritical_limit"), H("Decay above the critical window"),
                StatementSource.FromAuthor(Disp(Limit(critical: false))), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Assume eventually n ≤ 2k(n). If c(n)²/n tends to positive infinity, then T(n,k(n)) tends to zero. Divergence makes the natural deficit eventually positive and hence k(n) < n. The midpoint bound gives 2 ≤ k(n) eventually and includes n = 2k. Pair each element of a fixed complement with a distinct element outside it. Swapping the first split pair reverses overlap parity. The split count's second moment bounds the remaining mass, and the reference weight stays bounded.")),
                    Paragraph(Text("A separate Lean development checks the cubic subsequence n = j³ and k = j, where the deficit scale diverges, the scaled oscillation tends to 5/24, and the parity kernel tends to 1. This refutes dropping the near-full restriction from the deficit-based decay criterion. The sparse example with parity kernel tending to zero and scaled oscillation diverging has a written derivation."))),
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
        var range = critical ? Seq(kn, Sp, Le, Sp, n) : Seq(n, Sp, Le, Sp, D(2), Cdot, Sp, kn);
        var natDeficit = Seq(Open, n, Minus, kn, Colon, Sp, naturals, Close);
        var deficit = Seq(Open, natDeficit, Colon, Sp, reals, Close);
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
                implication);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("K"), Seq(naturals, Sp, To, Sp, naturals),
            Seq(Call("Eventually", Sequence(n, naturals, range), top), Sp, Implies, Sp, implication));
    }

    private static Formula Sequence(Formula variable, Formula type, Formula body) =>
        Seq(Open, F.Id("fun"), Sp, variable, Colon, Sp, type, Sp, Mapsto, Sp, body, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
