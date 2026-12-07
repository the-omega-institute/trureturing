using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PrimeProducts;

internal sealed class MarquesTrojovskyBonseThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold";
    private const string Abel = "D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Weil/marquestrojovsky2025bonse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Bonse positivity threshold has next coefficient minus one and an unattained eventual tail supremum.",
        H("The next Bonse positivity threshold term"),
        Blocks(
            Paragraph(Text("For real t, π(t) counts primes at most t. The primes are indexed from p₁ = 2. For an integer n ≥ 8 and real x, let k(n,x) = n − π(n) + π(n)/π(log n) − x π(π(n)), and let Eₙ(x) = θ(pₙ) − k(n,x) log pₙ₊₁. The positive slope π(π(n)) log pₙ₊₁ gives the threshold αₙ = −Eₙ(0)/(π(π(n)) log pₙ₊₁) in equation (6.2). Equation (6.4) takes Aₘ to be the supremum of these thresholds over every natural n ≥ m.")),
            Describe.Lean(DescribeId.Create("bonse-threshold-next-coefficient"),
                DeclarationHandle.Create(Module + ".tendsto_log_log_mul_alpha_add_one"), H("Next coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("As n tends to infinity through the natural numbers, log log n times (αₙ + 1) tends to −1.")),
                    Paragraph(Text("Write y = log n, z = log y, B = n/y², p = pₙ₊₁, u = π(n), q = u/π(y), and r = π(u). The exact identities π(p) = n + 1 and θ(p) − θ(pₙ) = log p give αₙ = (q − (u − T(p)))/r.")),
                    Paragraph(Text("The expansion "), Ref(Abel + ".primeCount_three_terms"),
                        Text(" at y gives z(q/B − z + 1) tending to −1. The Abel estimate "),
                        Ref(Abel + ".T_two_terms_bigO"),
                        Text(" and the exact next-prime count give z((u − T(p))/B − z) tending to zero. Also z(r/B − 1) tends to zero and r/B tends to one. Substituting these four limits into the exact quotient gives the coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bonse-threshold-unattained-supremum"),
                DeclarationHandle.Create(Module + ".exists_cutoff_strict_and_supremum"), H("Unattained tail supremum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("There exists a natural m₀ ≥ 8 such that for every natural m ≥ m₀, αₘ < −1, Aₘ = −1, and αₙ < Aₘ for every natural n ≥ m. The cutoff is existential.")),
                    Paragraph(Text("The coefficient limit and eventual positivity of log log n give eventual strictness. Dividing by log log n also gives αₙ tending to −1. Each sufficiently late tail is nonempty and bounded above by −1. Its values converge to −1, so every upper bound is at least −1. The strict inequality at every index excludes attainment."))),
                DescribeRole.Theorem))));
}
