using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.PrimeNumberTheorem;

internal sealed class DyadicProgressionPrimesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each fixed reduced residue class contains two primes in every sufficiently large open dyadic interval.",
        H("Primes in dyadic progression intervals"),
        Blocks(Describe.Lean(
            DescribeId.Create("two-primes-in-a-reduced-class"),
            DeclarationHandle.Create("D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes.eventually_two_primes_modEq"),
            H("Two primes in a fixed reduced class"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a positive modulus M and a residue a coprime to M. For every sufficiently large natural cutoff L, there are distinct primes p and q strictly between L and twice L, both congruent to a modulo M.")),
                Paragraph(Text(
                    "The pole-subtracted residue-class Dirichlet series is continuous on the boundary. A compact-frequency Fourier minorant localizes the weighted Mangoldt sum to the open dyadic interval on the logarithmic scale. Its positive integral gives a positive limiting pole contribution, and Riemann–Lebesgue removes the boundary error. The nonprime prime-power tail tends to zero, and the maximum weight of one prime tends to zero."))),
            DescribeRole.Theorem)),
        []));
}
