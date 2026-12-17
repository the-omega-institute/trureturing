using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor.Rather;

internal sealed class PrimePowerGraphDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/ArithUnits/rather2026zerodivisor");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The independence polynomial of the native zero-divisor graph on ℤ/(pʰq)ℤ has the sparse valuation-layer formula for distinct primes p and q and h ≥ 1.",
        H("Counting independent sets by the greatest selected valuation layer"),
        Blocks(Describe.Lean(
            DescribeId.Create("primepowergraph"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/PrimePowerGraph.independencePolynomial_primePower_mul_prime"),
            H("Counting independent sets by the greatest selected valuation layer"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("The independence polynomial of the native zero-divisor graph on ℤ/(pʰq)ℤ has the sparse valuation-layer formula for distinct primes p and q and h ≥ 1.")),
                Paragraph(Text("Bilal Ahmad Rather gives the formula for p < q in Theorem 3.4 of arXiv:2606.04789v2 (printed p. 12). The Lean declaration extends it to distinct primes, including q < p, with p still the prime raised to h. [Theorem 3.4](https://arxiv.org/pdf/2606.04789v2#page=12)")),
                Paragraph(Text("The independent sets split into those avoiding the q-divisible layers and those with greatest selected q-divisible layer j. The layer is independent when 2j < h and a clique when h ≤ 2j. The compatible choices are counted by the valuation fibers."))),
            DescribeRole.Theorem))));
}
