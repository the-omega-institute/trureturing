using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PetojevicTamura;

internal sealed class ComparisonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/PetojevicTamura/Comparison.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/petojevictamura2026collatzprimes");

    private const string Discrepancy =
        "For a real x and a set G of positive integers, the discrepancy is the absolute difference " +
        "between the fraction of primes at most the natural floor of x that belong to G and " +
        "the number of positive members of G at most that floor divided by the real input x.";

    private const string Eligibility =
        "A set of positive integers is eligible at cutoff K if its symmetric difference with " +
        "its inverse image under the shortcut map T is finite and has maximum at most K. " +
        "The empty difference has maximum zero.";

    private const string Limit =
        "For each fixed natural cutoff K, the supremum of the discrepancies over the eligible " +
        "sets tends to zero as the real input tends to positive infinity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite-defect comparison from the discrete Selberg bound.",
        H("The finite-defect comparison from the discrete Selberg bound"), Blocks(
            Describe.Lean(DescribeId.Create("petojevic-tamura-discrepancy"),
                DeclarationHandle.Create(Prefix + "discrepancy"), H("Prime and integer fractions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(Discrepancy))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("petojevic-tamura-supremum-from-uniform-bound"),
                DeclarationHandle.Create(Prefix + "problem144Supremum"), H("Uniform estimates imply convergence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(Eligibility)),
                    Paragraph(Text("Suppose that for each natural K and each positive real ε there is one " +
                        "real X at least 2 such that for all real x at least X and all sets eligible at K " +
                        "the discrepancy is less than ε. " + Limit)),
                    Paragraph(Text("The empty set supplies a nonnegative lower bound. A common bound at " +
                        "half the target tolerance supplies the eventual upper bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("petojevic-tamura-supremum-from-selberg"),
                DeclarationHandle.Create(Prefix + "problem144SupremumOfSelberg"), H("The limit in Problem 14.4"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume SelbergSumBound, the discrete short-interval mean-square " +
                    "estimate for the von Mangoldt weight. " + Eligibility + " " + Limit)),
                    Paragraph(Text("The signed-state survival estimate and the residue correspondence " +
                        "control the exceptional fraction. The dyadic sieve bounds its prime log weight. " +
                        "The Selberg estimate supplies the window variance, and the prime normalization " +
                        "removes the log weights."))), DescribeRole.Theorem))));
}
