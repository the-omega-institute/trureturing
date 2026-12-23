using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit;

internal sealed class MontgomeryForwardPrimeEnergyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The forward prime series has a uniform mean-square upper bound.",
        H("Mean square of the positive log-prime term"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-prime-mean-square"),
                DeclarationHandle.Create(Owner + ".positive_prime_mean_square"),
                H("Uniform bound for the forward prime term"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("Let x ≥ 1 and T ≥ 2. The integral from 0 to T of the squared "
                        + "modulus of the positive log-prime series is at most "
                        + "288π(log 4 + 4)(T + x)log(2x). The coefficient of exp(−it log n) "
                        + "is Λ(n) min(n/x, x/n)/√n for n ≥ 1.")),
                    Paragraph(Text("The finite Dirichlet estimate weights each squared coefficient "
                        + "by T + n. Chebyshev's cumulative bound for the von Mangoldt weight and "
                        + "its pointwise logarithmic bound control those coefficients. The part "
                        + "n ≤ x contributes at most (log 4 + 4)x log(2x) to the enlarged squared "
                        + "coefficient mass. The dyadic shell with lower edge 2^k x has the same "
                        + "bound times 2(k + 1)2^(−k). Their sum bounds the two coefficient moments "
                        + "used in the length weight.")),
                    Paragraph(Text("The exact Montgomery formula supplies absolute convergence of "
                        + "the coefficient series. The sum of their norms dominates all partial "
                        + "Dirichlet polynomials on the finite integration interval. Dominated "
                        + "convergence passes the uniform estimate to the forward prime series.")),
                    Paragraph(Text("The other prime term, the pole evaluations and the Gamma "
                        + "integral enter the full energy. The uniform upper bound here covers the "
                        + "forward term. Equation (2.19) in Baluyot, Goldston, Suriajaya and "
                        + "Turnage-Butterbaugh estimates the complete energy asymptotically."))),
                DescribeRole.Theorem))));
}
