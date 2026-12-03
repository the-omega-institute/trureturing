using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PetojevicTamura.Sieve;

internal sealed class DyadicProgressionBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/petojevictamura2026collatzprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime log weight in dyadic progressions.",
        H("Prime log weight in dyadic progressions"), Blocks(
            Describe.Lean(DescribeId.Create("petojevic-tamura-dyadic-weight"),
                DeclarationHandle.Create(Prefix + "oddPrimeClassWeight_le_dyadic"), H("Explicit odd-prime log-weight bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every real x at least 2 and all natural n and r with 2 to the power n at most x to the power 1/3 and r less than 2 to the power n, the log weight of the odd primes at most the natural floor of x in residue r modulo 2 to the power n is at most 222 times x divided by 2 to the power n.")),
                    Paragraph(Text("The Selberg weights bound the unweighted odd-prime count. The remainder and the small-prime term fit the same x divided by the modulus scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("petojevic-tamura-dyadic-eventual-weight"),
                DeclarationHandle.Create(Prefix + "dyadicProgressionPrimeWeightBound"), H("One progression constant for all dyadic classes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("One nonnegative real C works eventually as real x tends to positive infinity. For every natural n at least 1 with 2 to the power n at most x to the power 1/3 and every residue r less than 2 to the power n, the odd-prime log weight is at most C times x divided by 2 to the power n. Take C = 222."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("petojevic-tamura-selberg-to-comparison"),
                DeclarationHandle.Create(Prefix + "uniformComparison_of_selberg"), H("Comparison from a short-interval variance bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Given SelbergSumBound, UniformComparison holds. Fix a natural cutoff K and a positive real tolerance ε. There exists a real X at least 2 such that, for every real x at least X and every set G of positive integers, if the symmetric difference of G and the inverse image of G under T is finite and its maximum is at most K, then discrepancy G x is strictly less than ε. The empty defect has maximum zero. For real x and a set G of positive integers, discrepancy G x is the absolute difference between the number of primes in G at most the natural floor of x divided by the total number of primes at most that floor, and the number of positive members of G at most that floor divided by the real x.")),
                    Paragraph(Text("The available unconditional dyadic progression bound supplies the other analytic input."))), DescribeRole.Theorem))));
}
