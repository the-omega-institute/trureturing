using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli;

internal sealed class ThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Threshold";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/hetyei2010stronglybernoulli");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp eventual rank cutoff for Hetyei’s flat Bernoulli game.",
        H("The flat Bernoulli cutoff"),
        Blocks(Describe.Lean(
            DescribeId.Create("hetyei-flat-bernoulli-sharp-threshold"),
            DeclarationHandle.Create(Module + ".flatBernoulli_sharp_threshold"),
            H("The least cutoff is twelve"),
            StatementSource.FromAuthor(F.Disp(Claim())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Hetyei, arXiv:0912.0573v1, Conjecture 6.10 asks for κ(n) < n κ(n−1) "
                    + "at every rank n ≥ 12. The second conjunct gives the strict reversal at rank eleven. "
                    + "The recurrence gives κ(10) = 813840 and κ(11) = 9057312, so the latter exceeds "
                    + "eleven times the former by 105072.")),
                Paragraph(Text("The first differences c of the factorial-normalized counts satisfy a finite "
                    + "inverse convolution with the sequence 1, 1, 1/2, 1/3, …. For the operator "
                    + "Tf(x) = x f(x) − ∫₀¹ f, the same convolution gives c(n+1) = −∫₀¹ Tⁿ1. "
                    + "The pairing integrates the product over [0, 1]. Scaling T by ρ = exp(1)−1 "
                    + "gives eigenvalue −1 on the function 1/(1+ρx) restricted to that interval. "
                    + "On its orthogonal complement the scaled operator has a nonnegative quadratic form.")),
                Paragraph(Text("The projection of 1 onto the eigenfunction gives odd coefficients strictly "
                    + "negative. On the remaining component, the quadratic form on differences of powers "
                    + "gives convexity of the odd moments, hence concavity of the scaled even coefficients. "
                    + "The kernel computes 10! c(10) = 9552 and 12! c(12) = −519312. The negative slope "
                    + "between these even indices forces every later even coefficient to be negative. "
                    + "The sign of c(n−1) is the sign of κ(n) − n κ(n−1) for n ≥ 2."))),
            DescribeRole.Theorem))));

    private static Formula Count(Formula rank) => F.Seq(F.Kappa, F.Open, rank, F.Close);

    private static Formula Claim()
    {
        var n = F.Id("n");
        var tail = F.Seq(F.Open, F.Forall, F.Sp, n, F.InMacro, F.Mathbb, F.Grp(F.Id("N")),
            F.Comma, F.Sp, F.D(1, 2), F.Leq, F.Sp, n, F.Implies,
            Count(n), F.Lt, n, F.Thin, Count(Subtract(n, F.D(1))), F.Close);
        var reversal = F.Seq(F.Open, F.D(1, 1), F.Thin, Count(F.D(1, 0)),
            F.Lt, Count(F.D(1, 1)), F.Close);
        return F.Seq(tail, F.Land, reversal);
    }
}
