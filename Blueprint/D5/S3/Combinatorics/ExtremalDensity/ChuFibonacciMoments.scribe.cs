using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ExtremalDensity;

internal sealed class ChuFibonacciMomentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Estimation/chu2026mstd");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting estimates for positive Fibonacci differences",
        H("Counting estimates for positive Fibonacci differences"),
        Blocks(
            Entry("PositiveFib", "Positive Fibonacci values",
                "Use the values of Nat.fib at indices at least two. This counts the value one once and excludes zero.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Entry("freshDiff", "New differences at a point",
                "For a finite set B and an integer x, take Tₓ = (x − B) ∖ (B − B).",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Entry("first_moment", "Singleton total",
                "If B consists of m positive Fibonacci values and W consists of r other integers, "
                + "the sum of |Tₓ| over W is at least rm − 56r − 25m. A lost difference yields a triple "
                + "a + b − c in W. The estimate counts triples by the size of their largest Fibonacci value.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Entry("increasing_overlap_le", "Unordered overlap total",
                "For a positive Fibonacci set B and any set W of r integers, the sum of |Tₓ ∩ Tᵧ| "
                + "over x < y in W is at most r(r−1)/2 + √(8r³)/2. The graph of positive Fibonacci distances "
                + "controls the pairs with more than one representation. Reversal pairs the two ordered terms.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Entry("pure_difference_lower", "Differences within the positive Fibonacci set",
                "For a set B of m positive Fibonacci values, B − B has at least m² − 3m elements. "
                + "Gaps between nonconsecutive Fibonacci indices identify the larger summand, and sign reversal supplies negative differences. "
                + "Chu’s proof of Proposition 3.2 gives m² − 3m + 3 for m ≥ 1. The weaker bound also holds for the empty set.",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(Source)))));

    private static DocumentBlock.Describe Entry(string name, string heading, string explanation,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
        DescribeId.Create("chu-moments-" + name.Replace('_', '-').ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
        H(heading), StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(explanation))), role);
}
